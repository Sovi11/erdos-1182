"""Parallel, checkpointed driver for K_m-goodness tables (Erdős #1182 and its K_m analogue).

Same oracle and same independent checks as goodfast.py. The expensive part is one SAT/CEGAR run per
graph that neither a known good graph nor a stored witness decides. Inside one edge layer those runs
are independent (two different graphs with the same number of edges cannot contain one another), so
they are farmed out to worker processes. Before a graph is handed to a worker it is re-tested against
every witness found so far. State is checkpointed after each layer, and every finished solver run is
appended to a journal (fsynced) so that a kill in the middle of a long layer loses only the runs that were
in flight. Rerunning the same command resumes. (Added after a laptop sleep killed a run 8 minutes into a layer.)

    python goodpar.py 3 8 --workers 8
    python goodpar.py 3 9 --workers 10
    python goodpar.py 4 7 --workers 10
"""
import argparse, json, os, sys, time
from concurrent.futures import ProcessPoolExecutor, wait, FIRST_COMPLETED
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import networkx as nx
from fastemb import Pattern, complement_masks, graph_masks

HERE = os.path.dirname(os.path.abspath(__file__))
_ORC = None


def _init(N, m, maximal):
    global _ORC
    from goodfast import FastOracle
    _ORC = FastOracle(N, m, maximal=maximal)
    # Workers must not outlive a killed parent (they would sit on cores and hold its stdout open).
    import multiprocessing, threading
    parent = multiprocessing.parent_process()

    def watchdog():
        while parent.is_alive():
            time.sleep(5)
        os._exit(0)

    if parent is not None:
        threading.Thread(target=watchdog, daemon=True).start()


def _decide(g6):
    H = nx.from_graph6_bytes(g6)
    t = time.perf_counter()
    ok, F, st = _ORC.decide_fast(Pattern(H))
    return g6, ok, F, st, time.perf_counter() - t


def _certify(args):
    g6, F, N, m = args
    from rmgood import check_witness_m
    return check_witness_m(nx.from_graph6_bytes(g6), F, N, m)


def circulant_seeds(N, m, keep=60):
    """K_m-free circulant graphs on N vertices, smallest independence number first: free witnesses."""
    import itertools
    out = []
    half = N // 2
    for r in range(1, half + 1):
        for S in itertools.combinations(range(1, half + 1), r):
            G = nx.circulant_graph(N, list(S))
            if max(len(c) for c in nx.find_cliques(G)) >= m:
                continue
            alpha = max(len(c) for c in nx.find_cliques(nx.complement(G)))
            out.append((alpha, -G.number_of_edges(), [tuple(sorted(e)) for e in G.edges()]))
    out.sort(key=lambda t: t[:2])
    return [F for _, _, F in out[:keep]]


def layers(n):
    """{edges: [graph6 bytes]} for all connected graphs on n vertices."""
    out = {}
    if n <= 7:
        from r3good import connected_graphs
        for G in connected_graphs(n):
            out.setdefault(G.number_of_edges(), []).append(nx.to_graph6_bytes(G, header=False).strip())
        return out
    with open(os.path.join(HERE, f"graph{n}c.g6"), "rb") as fh:
        for line in fh:
            line = line.strip()
            if line:
                skip = 1 if n <= 62 else 4
                e = sum(bin(c - 63).count("1") for c in line[skip:])
                out.setdefault(e, []).append(line)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("m", type=int)
    ap.add_argument("n", type=int)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--plain", action="store_true")
    ap.add_argument("--seed", action="store_true", help="start the witness pool with K_m-free circulants")
    a = ap.parse_args()
    m, n, maximal = a.m, a.n, not a.plain
    N = (m - 1) * (n - 1) + 1
    tag = f"par_K{m}_n{n}{'_plain' if a.plain else ''}"
    ckpt_path = os.path.join(HERE, tag + ".ckpt.json")
    L = layers(n)
    total = sum(len(v) for v in L.values())
    print(f"K{m}: {total} connected graphs on {n} vertices, N={N}, {a.workers} workers")

    good = []            # maximal good graphs: [edges, masks, sorted degrees, g6 str]
    pool = []            # witnesses: [F, complement masks]
    bad = []             # (g6 str, F) for every bad graph
    table = {}           # edges -> [good, total]
    stats = dict(unsat_runs=0, sat_runs=0, by_containment=0, by_pool=0, unsat_seconds=0.0, sat_seconds=0.0)
    done_layers = set()
    t_prev = 0.0
    if os.path.exists(ckpt_path):
        ck = json.load(open(ckpt_path))
        for e, g6 in ck["good"]:
            H = nx.from_graph6_bytes(g6.encode())
            good.append([e, graph_masks(H), sorted((d for _, d in H.degree()), reverse=True), g6])
        all_witnesses = [[tuple(p) for p in F] for F in ck["pool_all"]]
        pool = [[all_witnesses[k], complement_masks(all_witnesses[k], N)] for k in ck["pool_order"]]
        bad = [(g, all_witnesses[k]) for g, k in ck["bad"]]
        table = {int(k): v for k, v in ck["table"].items()}
        stats, done_layers, t_prev = ck["stats"], set(ck["done_layers"]), ck["seconds"]
        print(f"   resumed from checkpoint: layers done {sorted(done_layers, reverse=True)}, {len(good)} maximal good, {len(pool)} witnesses")
    else:
        all_witnesses = []                        # every witness ever found, in discovery order
    seeded = os.path.exists(ckpt_path) and json.load(open(ckpt_path)).get("seeded", False)
    if a.seed and not seeded:
        seeds = circulant_seeds(N, m)
        for F in seeds:
            all_witnesses.append(F)
            pool.append([F, complement_masks(F, N)])
        seeded = True
        print(f"   seeded the witness pool with {len(seeds)} K{m}-free circulants on {N} vertices")
    journal_path = os.path.join(HERE, tag + ".journal.jsonl")
    journal = {}                                  # edges -> {g6: entry} for layers not yet checkpointed
    if os.path.exists(journal_path):
        for line in open(journal_path, encoding="utf-8"):
            line = line.strip()
            if line:
                try:
                    ent = json.loads(line)
                except ValueError:                # torn last line from a hard kill
                    continue
                if ent["e"] not in done_layers:
                    journal.setdefault(ent["e"], {})[ent["g6"]] = ent
        if journal:
            print(f"   journal: {sum(len(v) for v in journal.values())} finished runs to replay in layer(s) {sorted(journal, reverse=True)}")
    jfh = open(journal_path, "a", encoding="utf-8")
    die_after = int(os.environ.get("GOODPAR_DIE_AFTER", "0"))     # test hook: simulate an external kill
    appended = 0
    t0 = time.perf_counter()

    def killed_by(P, witnesses):
        for k, (F, cm) in enumerate(witnesses):
            if not P.find(cm, N, 1):
                return k
        return None

    with ProcessPoolExecutor(max_workers=a.workers, initializer=_init, initargs=(N, m, maximal)) as ex:
        for e in sorted(L, reverse=True):
            if e in done_layers:
                continue
            tl = time.perf_counter()
            ngood = 0
            undecided = []
            for g6 in L[e]:
                H = nx.from_graph6_bytes(g6)
                P = Pattern(H)
                ds = sorted(P.deg, reverse=True)
                hit = False
                for k, (ge, gm, gds, _) in enumerate(good):
                    if ge > e and all(x <= y for x, y in zip(ds, gds)) and P.find(gm, n, 1):
                        if k:
                            good.insert(0, good.pop(k))
                        hit = True
                        break
                if hit:
                    ngood += 1
                    stats["by_containment"] += 1
                    continue
                k = killed_by(P, pool)
                if k is not None:
                    if k:
                        pool.insert(0, pool.pop(k))
                    bad.append((g6.decode(), pool[0][0]))
                    stats["by_pool"] += 1
                    continue
                undecided.append((g6, P))
            # farm out the undecided graphs; re-test against fresh witnesses before each submission
            fresh, running, new_good = [], {}, []
            replay = journal.pop(e, {})
            queue = []

            def record(g6, ok, F, st, dt):
                nonlocal ngood
                if ok:
                    H = nx.from_graph6_bytes(g6)
                    new_good.append([e, graph_masks(H), sorted((d for _, d in H.degree()), reverse=True), g6.decode()])
                    ngood += 1
                    stats["unsat_runs"] += 1
                    stats["unsat_seconds"] += dt
                    print(f"      e={e:>2} GOOD  UNSAT {st['rounds']:>5} rounds {st['lazy']:>8} lazy  {dt:7.1f}s")
                else:
                    F = [tuple(p) for p in F]
                    fresh.append([F, complement_masks(F, N)])
                    all_witnesses.append(F)
                    bad.append((g6.decode(), F))
                    stats["sat_runs"] += 1
                    stats["sat_seconds"] += dt

            for g6, P in undecided:                       # results that survived an earlier kill
                ent = replay.get(g6.decode())
                if ent is None:
                    queue.append((g6, P))
                else:
                    record(g6, ent["ok"], ent["F"], ent["st"], ent["dt"])
            if replay:
                print(f"      e={e:>2} replayed {len(undecided) - len(queue)} finished runs from the journal, {len(queue)} still to decide")
            while queue or running:
                while queue and len(running) < a.workers:
                    g6, P = queue.pop()
                    k = killed_by(P, fresh)
                    if k is not None:
                        bad.append((g6.decode(), fresh[k][0]))
                        stats["by_pool"] += 1
                        continue
                    running[ex.submit(_decide, g6)] = g6
                if not running:
                    break
                finished, _ = wait(list(running), return_when=FIRST_COMPLETED)
                for fut in finished:
                    running.pop(fut)
                    g6, ok, F, st, dt = fut.result()
                    jfh.write(json.dumps(dict(e=e, g6=g6.decode(), ok=ok, F=F, st=st, dt=dt)) + "\n")
                    jfh.flush()
                    os.fsync(jfh.fileno())
                    record(g6, ok, F, st, dt)
                    appended += 1
                    if die_after and appended >= die_after:
                        print(f"   TEST HOOK: simulating an external kill after {appended} journalled runs")
                        os._exit(4)
            good[0:0] = new_good
            pool[0:0] = fresh
            table[e] = [ngood, len(L[e])]
            done_layers.add(e)
            print(f"   layer e={e}: {ngood}/{len(L[e])} good   ({len(undecided)} undecided -> {len(new_good)} UNSAT, {len(fresh)} new witnesses)"
                  f"   {time.perf_counter() - tl:.0f}s, total {t_prev + time.perf_counter() - t0:.0f}s")
            idx = {id(F): k for k, F in enumerate(all_witnesses)}
            json.dump(dict(good=[[g[0], g[3]] for g in good], pool_order=[idx[id(w[0])] for w in pool],
                           pool_all=all_witnesses, bad=[[g, idx[id(F)]] for g, F in bad],
                           table=table, stats=stats, done_layers=sorted(done_layers), seeded=seeded,
                           seconds=t_prev + time.perf_counter() - t0), open(ckpt_path, "w"))

        # ---- summary
        f_val = max(e for e, (g, t) in table.items() if g)
        F_val = n - 2
        for e in sorted(table):
            if table[e][0] == table[e][1]:
                F_val = e
            else:
                break
        h_val = min(g[0] for g in good)
        ngood = sum(g for g, t in table.values())
        secs = t_prev + time.perf_counter() - t0
        print(f"m={m} n={n} N={N} connected={total} good={ngood}  F={F_val}  f={f_val}  h={h_val}  {stats}  {secs:.0f}s wall")
        print("   good/total by edges: " + "  ".join(f"{e}:{g}/{t}" for e, (g, t) in sorted(table.items())))
        # ---- independent certification of every bad verdict, in parallel
        tc = time.perf_counter()
        jobs = [(g.encode(), F, N, m) for g, F in bad]
        okc = 0
        for i, r in enumerate(ex.map(_certify, jobs, chunksize=50)):
            assert r, f"independent check FAILED for bad graph {jobs[i][0]}"
            okc += 1
        print(f"   all {okc} bad verdicts certified independently in {time.perf_counter() - tc:.0f}s")
    out = dict(m=m, n=n, N=N, F=F_val, f=f_val, h=h_val, good=ngood, total=total,
               table={e: table[e] for e in sorted(table)}, stats=stats, workers=a.workers,
               oracle="maximal K_m-free" if maximal else "all K_m-free",
               maximal_good_g6=[g[3] for g in good], witnesses=all_witnesses,
               bad_graphs_g6=[g for g, _ in bad], bad_certified=okc, wall_seconds=round(secs, 1))
    json.dump(out, open(os.path.join(HERE, tag + ".json"), "w"), indent=1)


if __name__ == "__main__":
    main()
