"""F_m(n) from the sparse side, with a time cap per graph.

The top-down classification (goodpar.py) stalls for K4 at n = 7: most dense graphs of order 7 contain K5 - e, and
R(K4, K5 - e) = 19 = 3n - 2 exactly, so they sit on the boundary and each one is as hard as that Ramsey number.
F_m(n) only needs the sparse side:

    F_m(n) = e* - 1, where e* is the smallest number of edges of a bad connected graph,
    provided every connected graph with fewer than e* edges is PROVEN good.

Layers are processed sparse to dense. Sound shortcuts: a connected graph that contains a bad connected spanning
subgraph is bad (R(K_m, .) is monotone); a connected spanning subgraph of a good graph is good. Everything else goes
to the SAT/CEGAR oracle with a wall-clock cap; "undecided" is reported as such and blocks any claim that needs it.

    python k4bottom.py 4 7 --workers 8 --cap 600 --upto 12
"""
import argparse, json, os, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import networkx as nx
from pysat.solvers import Glucose4
from fastemb import Pattern, complement_masks, graph_masks, find_diverse
from goodpar import layers, circulant_seeds

HERE = os.path.dirname(os.path.abspath(__file__))
_ORC = None


def _init(N, m):
    global _ORC
    from goodfast import FastOracle
    _ORC = FastOracle(N, m, maximal=True)
    import multiprocessing, threading
    parent = multiprocessing.parent_process()

    def watchdog():
        while parent.is_alive():
            time.sleep(5)
        os._exit(0)

    if parent is not None:
        threading.Thread(target=watchdog, daemon=True).start()


def _decide(args):
    g6, cap = args
    P = Pattern(nx.from_graph6_bytes(g6))
    orc, N = _ORC, _ORC.N
    s = Glucose4(bootstrap_with=orc.base)
    rounds = lazy = 0
    t0 = time.perf_counter()
    try:
        while True:
            s.conf_budget(100000)
            res = s.solve_limited(expect_interrupt=False)
            if res is None:
                if time.perf_counter() - t0 > cap:
                    return g6, None, None, rounds, time.perf_counter() - t0
                continue
            rounds += 1
            if res is False:
                return g6, True, None, rounds, time.perf_counter() - t0
            model = s.get_model()
            F = [pair for pair, v in orc.var.items() if model[v - 1] > 0]
            embs = find_diverse(P, complement_masks(F, N), N, 1, 2, 60)
            if not embs:
                return g6, False, F, rounds, time.perf_counter() - t0
            for img in embs:
                s.add_clause(sorted({orc.x(img[a], img[b]) for a, b in P.edges}))
            lazy += len(embs)
            if time.perf_counter() - t0 > cap:
                return g6, None, None, rounds, time.perf_counter() - t0
    finally:
        s.delete()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("m", type=int)
    ap.add_argument("n", type=int)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--cap", type=float, default=600)
    ap.add_argument("--upto", type=int, default=12, help="densest layer to look at")
    a = ap.parse_args()
    m, n = a.m, a.n
    N = (m - 1) * (n - 1) + 1
    L = layers(n)
    out_path = os.path.join(HERE, f"bottom_K{m}_n{n}.json")
    state = json.load(open(out_path)) if os.path.exists(out_path) else dict(verdicts={}, witnesses={})
    verdicts, witnesses = state["verdicts"], state["witnesses"]          # g6 -> "good" | "bad" | "undecided"
    seeds = [[F, complement_masks(F, N)] for F in circulant_seeds(N, m)]
    print(f"K{m}, n={n}, N={N}: layers {n - 1}..{a.upto}, cap {a.cap:.0f}s per graph, {a.workers} workers, {len(seeds)} circulant seeds")
    bad_patterns = []                                                   # (edges, Pattern) of bad graphs found so far
    good_hosts = []                                                     # (edges, masks) of good graphs found so far
    with ProcessPoolExecutor(max_workers=a.workers, initializer=_init, initargs=(N, m)) as ex:
        for e in range(n - 1, a.upto + 1):
            t0 = time.perf_counter()
            todo = []
            counts = dict(good=0, bad=0, undecided=0)
            for g6 in L.get(e, []):
                key = g6.decode()
                H = nx.from_graph6_bytes(g6)
                if key in verdicts and verdicts[key] != "undecided":
                    v = verdicts[key]
                elif e == n - 1:
                    v = "good"                                           # trees: Chvatal 1977
                else:
                    hm = graph_masks(H)
                    P = Pattern(H)
                    if any(bp.find(hm, n, 1) for be, bp in bad_patterns if be < e):
                        v = "bad"                                        # contains a bad connected spanning subgraph
                    else:
                        hit = next((F for F, cm in seeds if not P.find(cm, N, 1)), None)
                        if hit is not None:
                            v = "bad"
                            witnesses[key] = hit
                        else:
                            v = None
                if v is None:
                    todo.append(g6)
                    continue
                verdicts[key] = v
                counts[v] += 1
                if v == "bad":
                    bad_patterns.append((e, Pattern(H)))
            futs = [ex.submit(_decide, (g6, a.cap)) for g6 in todo]
            for fut in as_completed(futs):
                g6, ok, F, rounds, dt = fut.result()
                key = g6.decode()
                H = nx.from_graph6_bytes(g6)
                if ok is None:
                    verdicts[key] = "undecided"
                elif ok:
                    verdicts[key] = "good"
                else:
                    verdicts[key] = "bad"
                    witnesses[key] = [list(p) for p in F]
                    bad_patterns.append((e, Pattern(H)))
                    seeds.append([[tuple(p) for p in F], complement_masks(F, N)])
                counts[verdicts[key]] += 1
                tag = {"good": "GOOD (UNSAT)", "bad": "bad (witness)", "undecided": "UNDECIDED"}[verdicts[key]]
                print(f"      e={e:>2} {key:<8} deg={sorted(dict(H.degree()).values(), reverse=True)}  {tag}  {rounds} rounds {dt:6.1f}s")
                json.dump(dict(verdicts=verdicts, witnesses=witnesses), open(out_path, "w"))
            print(f"   layer e={e}: {counts['good']} good, {counts['bad']} bad, {counts['undecided']} undecided of {len(L.get(e, []))}"
                  f"   ({len(todo)} solver runs, {time.perf_counter() - t0:.0f}s)")
            json.dump(dict(verdicts=verdicts, witnesses=witnesses), open(out_path, "w"))
    # ---- what can be concluded
    by_e = {}
    for e in range(n - 1, a.upto + 1):
        for g6 in L.get(e, []):
            by_e.setdefault(e, []).append(verdicts[g6.decode()])
    first_bad = next((e for e in sorted(by_e) if "bad" in by_e[e]), None)
    clean = n - 2                                           # densest layer below which everything is proven good
    for e in sorted(by_e):
        if all(v == "good" for v in by_e[e]):
            clean = e
        else:
            break
    und = {e: by_e[e].count("undecided") for e in sorted(by_e) if "undecided" in by_e[e]}
    if first_bad is not None and clean == first_bad - 1:
        print(f"RESULT: F_{m}({n}) = {clean}  (every connected graph with at most {clean} edges proven good; a bad graph with {first_bad} edges exhibited)")
    else:
        upper = f"; a bad graph with {first_bad} edges exhibited, so F_{m}({n}) <= {first_bad - 1}" if first_bad is not None else ""
        print(f"RESULT: F_{m}({n}) >= {clean}  (every connected graph with at most {clean} edges proven good){upper}; undecided by layer: {und}")
