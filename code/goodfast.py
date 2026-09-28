"""Fast driver for K_m-goodness tables (Erdős #1182 and its K_m analogue).

Same mathematics as r3good.py / rmgood.py (those stay as the slow reference implementation); the only
change is the embedding search, which uses bitsets (fastemb.py, ~50x faster, cross-checked for equality).

    python goodfast.py 3 8             # K3, all 11,117 connected graphs of order 8  (needs graph8c.g6)
    python goodfast.py 3 9             # K3, all 261,080 connected graphs of order 9 (needs graph9c.g6)
    python goodfast.py 3 9 --target    # only what is needed to certify F(9) and f(9)
    python goodfast.py 4 7             # K4, order 7
    python goodfast.py 3 7 --plain     # do not restrict F to maximal K_m-free graphs

Every "bad" verdict is re-checked by rmgood.check_witness_m (brute-force K_m test + a separate embedding
CSP refuted by CaDiCaL; plus networkx VF2 when N <= 13). Witnesses and per-graph verdicts are saved.
"""
import argparse, json, os, sys, time
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import networkx as nx
from pysat.solvers import Glucose4
from r3good import connected_graphs
from rmgood import OracleM, check_witness_m
from fastemb import Pattern, complement_masks, graph_masks, find_diverse

HERE = os.path.dirname(os.path.abspath(__file__))


def load_graphs(n):
    if n <= 7:
        return connected_graphs(n)
    out = []
    with open(os.path.join(HERE, f"graph{n}c.g6"), "rb") as fh:
        for line in fh:
            line = line.strip()
            if line:
                out.append(nx.from_graph6_bytes(line))
    return out


class FastOracle(OracleM):
    def decide_fast(self, P, batch=None, diverse=None):
        """(True, None, stats) if the pattern's graph is K_m-good, else (False, witness edges, stats).
        diverse=True adds at most one embedding per choice of the first two images (capped at `batch`) each
        round. Plain DFS order returns maps that differ only in their last images, i.e. near-duplicate clauses;
        spreading them cut the 18 UNSAT proofs at n = 8 from 47 s to 10 s and the lazy clauses from 1.32M to 134k."""
        N = self.N
        if diverse is None:                     # measured: a clear win for K3, a loss for K4 (solver-bound there)
            diverse = self.m == 3
        if batch is None:
            batch = 60 if diverse else 300
        s = Glucose4(bootstrap_with=self.base)
        lazy = rounds = 0
        try:
            while True:
                rounds += 1
                if not s.solve():
                    return True, None, dict(rounds=rounds, lazy=lazy)
                model = s.get_model()
                F = [pair for pair, v in self.var.items() if model[v - 1] > 0]
                cm = complement_masks(F, N)
                embs = find_diverse(P, cm, N, per_branch=1, depth=2, limit=batch) if diverse else P.find(cm, N, batch)
                if not embs:
                    return False, F, dict(rounds=rounds, lazy=lazy)
                for img in embs:
                    s.add_clause(sorted({self.x(img[a], img[b]) for a, b in P.edges}))
                lazy += len(embs)
        finally:
            s.delete()


class Classifier:
    def __init__(self, n, m, maximal=True):
        self.n, self.m, self.N = n, m, (m - 1) * (n - 1) + 1
        self.oracle = FastOracle(self.N, m, maximal=maximal)
        self.good = []        # maximal good graphs: [edges, masks, sorted degrees, graph]
        self.pool = []        # witnesses: [F, complement masks]
        self.badlog = []      # (graph, witness F)
        self.stats = dict(unsat_runs=0, sat_runs=0, by_containment=0, by_pool=0, unsat_seconds=0.0, sat_seconds=0.0)

    def classify(self, H):
        e = H.number_of_edges()
        P = Pattern(H)
        ds = sorted(P.deg, reverse=True)
        for k, (ge, gm, gds, _) in enumerate(self.good):
            if ge >= e and all(a <= b for a, b in zip(ds, gds)) and P.find(gm, self.n, 1):
                if k:
                    self.good.insert(0, self.good.pop(k))         # move to front
                self.stats["by_containment"] += 1
                return True
        for k, (F, cm) in enumerate(self.pool):
            if not P.find(cm, self.N, 1):
                if k:
                    self.pool.insert(0, self.pool.pop(k))
                self.stats["by_pool"] += 1
                self.badlog.append((H, F))
                return False
        t1 = time.perf_counter()
        isgood, F, st = self.oracle.decide_fast(P)
        dt = time.perf_counter() - t1
        if isgood:
            self.good.insert(0, [e, graph_masks(H), ds, H])
            self.stats["unsat_runs"] += 1
            self.stats["unsat_seconds"] += dt
            print(f"      e={e:>2} GOOD  UNSAT {st['rounds']:>5} rounds {st['lazy']:>8} lazy  {dt:7.1f}s")
            return True
        self.pool.insert(0, [F, complement_masks(F, self.N)])
        self.badlog.append((H, F))
        self.stats["sat_runs"] += 1
        self.stats["sat_seconds"] += dt
        if dt > 20:
            print(f"      e={e:>2} bad   witness after {st['rounds']:>5} rounds  {dt:7.1f}s")
        return False

    def certify_bad(self):
        t0 = time.perf_counter()
        for i, (H, F) in enumerate(self.badlog):
            assert check_witness_m(H, F, self.N, self.m), f"independent check FAILED for bad graph #{i}"
            if (i + 1) % 2000 == 0:
                print(f"   ... certified {i + 1}/{len(self.badlog)} bad verdicts, {time.perf_counter() - t0:.0f}s")
        print(f"   all {len(self.badlog)} bad verdicts certified independently in {time.perf_counter() - t0:.0f}s")


def g6(H):
    return nx.to_graph6_bytes(H, header=False).decode().strip()


def full(n, m, graphs, maximal=True):
    t0 = time.perf_counter()
    graphs = sorted(graphs, key=lambda G: -G.number_of_edges())
    C = Classifier(n, m, maximal)
    by_e, verdicts = {}, []
    for i, H in enumerate(graphs):
        v = C.classify(H)
        by_e.setdefault(H.number_of_edges(), []).append(v)
        verdicts.append((g6(H), H.number_of_edges(), v))
        if (i + 1) % 20000 == 0:
            print(f"   ... {i + 1}/{len(graphs)} graphs, {len(C.good)} maximal good, {len(C.pool)} witnesses, {time.perf_counter() - t0:.0f}s")
    f_val = max(e for e, vs in by_e.items() if any(vs))
    F_val = n - 2
    for e in sorted(by_e):
        if all(by_e[e]):
            F_val = e
        else:
            break
    h_val = min(g[0] for g in C.good)
    table = {e: (sum(vs), len(vs)) for e, vs in sorted(by_e.items())}
    ngood = sum(g for g, t in table.values())
    print(f"m={m} n={n} N={C.N} connected={len(graphs)} good={ngood}  F={F_val}  f={f_val}  h={h_val}  {C.stats}  {time.perf_counter() - t0:.0f}s")
    print("   good/total by edges: " + "  ".join(f"{e}:{g}/{t}" for e, (g, t) in table.items()))
    C.certify_bad()
    return dict(m=m, n=n, N=C.N, F=F_val, f=f_val, h=h_val, good=ngood, total=len(graphs), table=table, stats=C.stats,
                oracle="maximal K_m-free" if maximal else "all K_m-free",
                maximal_good=[sorted(g[3].edges()) for g in C.good], witnesses=[sorted(w[0]) for w in C.pool],
                bad_certified=len(C.badlog), verdicts=verdicts if len(verdicts) <= 20000 else None,
                bad_graphs_g6=[g for g, e, v in verdicts if not v] if len(verdicts) > 20000 else None,
                seconds=round(time.perf_counter() - t0, 1))


def target(n, m, graphs, maximal=True):
    """Certify f and F touching as few graphs as possible."""
    t0 = time.perf_counter()
    by_e = {}
    for G in graphs:
        by_e.setdefault(G.number_of_edges(), []).append(G)
    C = Classifier(n, m, maximal)
    f_val = None
    for e in sorted(by_e, reverse=True):                       # f: densest layer containing a good graph
        res = [C.classify(H) for H in by_e[e]]
        print(f"   [f-scan] e={e}: {sum(res)}/{len(res)} good   ({time.perf_counter() - t0:.0f}s, pool={len(C.pool)})")
        if any(res):
            f_val = e
            break
    first_bad = None
    for e in sorted(by_e):                                     # F: sparsest layer with a bad graph, via the pool
        if e > f_val:
            break
        hit = next(((H, F) for H in by_e[e] for F, cm in C.pool if not Pattern(H).find(cm, C.N, 1)), None)
        if hit is not None:
            first_bad = e
            C.badlog.append(hit)
            break
    print(f"   [F-scan] pool finds a bad graph first at e={first_bad}   ({time.perf_counter() - t0:.0f}s)")
    e = first_bad - 1
    while True:
        res = []
        for i, H in enumerate(by_e[e]):
            res.append(C.classify(H))
            if not res[-1]:
                break
            if (i + 1) % 5000 == 0:
                print(f"   [F-cert] e={e}: {i + 1}/{len(by_e[e])} good so far, {len(C.good)} good graphs in use, {time.perf_counter() - t0:.0f}s")
        if all(res) and len(res) == len(by_e[e]):
            break
        print(f"   [F-cert] a graph with e={e} edges is bad; lowering")
        e -= 1
    F_val = e
    assert any(H.number_of_edges() == F_val + 1 for H, _ in C.badlog), "no bad graph with F+1 edges exhibited"
    print(f"m={m} n={n} N={C.N}  F={F_val}  f={f_val}   graphs with F edges certified good: {len(by_e[F_val])}  {C.stats}  {time.perf_counter() - t0:.0f}s")
    C.certify_bad()
    return dict(m=m, n=n, N=C.N, F=F_val, f=f_val, stats=C.stats, seconds=round(time.perf_counter() - t0, 1),
                oracle="maximal K_m-free" if maximal else "all K_m-free",
                good_found=[sorted(g[3].edges()) for g in C.good], witnesses=[sorted(w[0]) for w in C.pool],
                bad_certified=len(C.badlog))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("m", type=int)
    ap.add_argument("n", type=int)
    ap.add_argument("--target", action="store_true")
    ap.add_argument("--plain", action="store_true")
    a = ap.parse_args()
    graphs = load_graphs(a.n)
    print(f"K{a.m}: {len(graphs)} connected graphs on {a.n} vertices")
    out = (target if a.target else full)(a.n, a.m, graphs, maximal=not a.plain)
    name = f"fast_K{a.m}_n{a.n}{'_target' if a.target else ''}{'_plain' if a.plain else ''}.json"
    json.dump(out, open(os.path.join(HERE, name), "w"), indent=1)
