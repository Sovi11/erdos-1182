"""Erdős #1182, larger n: reads McKay's graph6 lists (graph8c.g6, graph9c.g6) and determines
F(n), f(n), h(n) with the SAT/CEGAR oracle (r3good.py / rmgood.py).

    python r3good2.py 8            # full classification of all 11,117 connected graphs on 8 vertices
    python r3good2.py 9 --target   # targeted: certify f(9) and F(9) without classifying all 261,080 graphs
    python r3good2.py 8 --plain    # plain oracle (all triangle-free F); default restricts F to maximal ones

Every "bad" verdict is certified afterwards by rmgood.check_witness_m (brute-force triangle test +
a separate embedding CSP refuted by CaDiCaL), and the witnesses are written to the results file, so
the "bad" half of the classification can be re-checked without trusting the oracle at all.
"""
import argparse, json, os, sys, time
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)   # reconfigure, never re-wrap
import networkx as nx
from r3good import witness_works, is_spanning_subgraph
from rmgood import OracleM, check_witness_m

HERE = os.path.dirname(os.path.abspath(__file__))


def read_g6(path):
    out = []
    with open(path, "rb") as fh:
        for line in fh:
            line = line.strip()
            if line:
                out.append(nx.from_graph6_bytes(line))
    return out


def classify(H, N, oracle, good, pool, stats, badlog):
    """Return True (good) / False (bad); updates good, pool, stats, badlog [(H, index into pool)]."""
    m = H.number_of_edges()
    for G in good:
        if G.number_of_edges() >= m and is_spanning_subgraph(H, G):
            stats["by_containment"] += 1
            return True
    for k, F in enumerate(pool):
        if witness_works(H, F, N):
            stats["by_pool"] += 1
            badlog.append((H, k))
            return False
    t1 = time.perf_counter()
    isgood, F, st = oracle.decide(H)
    dt = time.perf_counter() - t1
    if isgood:
        good.append(H)
        good.sort(key=lambda G: -G.number_of_edges())
        stats["unsat_runs"] += 1
        stats["unsat_seconds"] += dt
        print(f"      m={m:>2} GOOD  UNSAT {st['rounds']:>5} rounds {st['lazy']:>8} lazy  {dt:7.1f}s")
        return True
    pool.append(F)
    badlog.append((H, len(pool) - 1))
    stats["sat_runs"] += 1
    stats["sat_seconds"] += dt
    return False


def certify_bad(badlog, pool, N):
    """Independent re-check of every bad verdict against the witness that produced it."""
    t0 = time.perf_counter()
    for i, (H, k) in enumerate(badlog):
        assert check_witness_m(H, pool[k], N, 3), f"independent check FAILED for bad graph #{i}"
        if (i + 1) % 500 == 0:
            print(f"   ... certified {i + 1}/{len(badlog)} bad verdicts, {time.perf_counter() - t0:.0f}s")
    print(f"   all {len(badlog)} bad verdicts certified independently in {time.perf_counter() - t0:.0f}s")


def new_stats():
    return dict(unsat_runs=0, sat_runs=0, by_containment=0, by_pool=0, unsat_seconds=0.0, sat_seconds=0.0)


def full(n, graphs, maximal=True):
    N = 2 * n - 1
    t0 = time.perf_counter()
    graphs = sorted(graphs, key=lambda G: -G.number_of_edges())
    oracle = OracleM(N, 3, maximal=maximal)
    good, pool, badlog, stats = [], [], [], new_stats()
    by_m = {}
    for i, H in enumerate(graphs):
        v = classify(H, N, oracle, good, pool, stats, badlog)
        by_m.setdefault(H.number_of_edges(), []).append(v)
        if (i + 1) % 1000 == 0:
            print(f"   ... {i + 1}/{len(graphs)} graphs, {len(good)} maximal good, {len(pool)} witnesses, {time.perf_counter() - t0:.0f}s")
    f_val = max(m for m, vs in by_m.items() if any(vs))
    F_val = n - 2
    for m in sorted(by_m):
        if all(by_m[m]):
            F_val = m
        else:
            break
    h_val = min(G.number_of_edges() for G in good)
    table = {m: (sum(vs), len(vs)) for m, vs in sorted(by_m.items())}
    ngood = sum(g for g, t in table.values())
    print(f"n={n} N={N} graphs={len(graphs)} good={ngood}  F(n)={F_val}  f(n)={f_val}  h(n)={h_val}  {stats}  {time.perf_counter() - t0:.0f}s")
    print("   good/total by edges: " + "  ".join(f"{m}:{g}/{t}" for m, (g, t) in table.items()))
    certify_bad(badlog, pool, N)
    return dict(n=n, N=N, F=F_val, f=f_val, h=h_val, good=ngood, total=len(graphs), table=table, stats=stats,
                oracle="maximal triangle-free" if maximal else "all triangle-free",
                maximal_good=[sorted(G.edges()) for G in good], witnesses=[sorted(F) for F in pool],
                bad_certified=len(badlog), seconds=round(time.perf_counter() - t0, 1))


def target(n, graphs, maximal=True):
    """Certify f(n) and F(n) touching as few graphs as possible."""
    N = 2 * n - 1
    t0 = time.perf_counter()
    by_m = {}
    for G in graphs:
        by_m.setdefault(G.number_of_edges(), []).append(G)
    oracle = OracleM(N, 3, maximal=maximal)
    good, pool, badlog, stats = [], [], [], new_stats()
    # ---- f(n): scan from the densest graphs down until some graph is good
    f_val = None
    for m in sorted(by_m, reverse=True):
        res = [classify(H, N, oracle, good, pool, stats, badlog) for H in by_m[m]]
        print(f"   [f-scan] m={m}: {sum(res)}/{len(res)} good   ({time.perf_counter() - t0:.0f}s, pool={len(pool)})")
        if any(res):
            f_val = m
            break
    # ---- F(n): smallest m that has a bad connected graph, found cheaply through the witness pool
    first_bad = None
    for m in sorted(by_m):
        if m > f_val:
            break
        hit = next(((H, k) for H in by_m[m] for k, F in enumerate(pool) if witness_works(H, F, N)), None)
        if hit is not None:
            first_bad = m
            badlog.append(hit)
            break
    print(f"   [F-scan] pool finds a bad graph first at m={first_bad}   ({time.perf_counter() - t0:.0f}s)")
    m = first_bad - 1
    while True:
        res = []
        for i, H in enumerate(by_m[m]):
            res.append(classify(H, N, oracle, good, pool, stats, badlog))
            if not res[-1]:
                break
            if (i + 1) % 5000 == 0:
                print(f"   [F-cert] m={m}: {i + 1}/{len(by_m[m])} good so far, {len(good)} good graphs in use, {time.perf_counter() - t0:.0f}s")
        if all(res) and len(res) == len(by_m[m]):
            break
        print(f"   [F-cert] a graph with m={m} edges is bad; lowering")
        m -= 1
    F_val = m
    assert any(H.number_of_edges() == F_val + 1 for H, _ in badlog), "no bad graph with F+1 edges exhibited"
    print(f"n={n} N={N}  F(n)={F_val}  f(n)={f_val}   graphs with F(n) edges certified good: {len(by_m[F_val])}  {stats}  {time.perf_counter() - t0:.0f}s")
    certify_bad(badlog, pool, N)
    return dict(n=n, N=N, F=F_val, f=f_val, stats=stats, seconds=round(time.perf_counter() - t0, 1),
                oracle="maximal triangle-free" if maximal else "all triangle-free",
                good_found=[sorted(G.edges()) for G in good], witnesses=[sorted(F) for F in pool],
                bad_certified=len(badlog))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("--target", action="store_true")
    ap.add_argument("--plain", action="store_true")
    a = ap.parse_args()
    graphs = read_g6(os.path.join(HERE, f"graph{a.n}c.g6"))
    print(f"read {len(graphs)} connected graphs on {a.n} vertices")
    out = (target if a.target else full)(a.n, graphs, maximal=not a.plain)
    name = f"results_n{a.n}{'_target' if a.target else ''}{'_plain' if a.plain else ''}.json"
    json.dump(out, open(os.path.join(HERE, name), "w"), indent=1)
