"""Erdős #1182, K_m generalisation. A connected H on n vertices is K_m-good if
R(K_m, H) = (m-1)(n-1) + 1  (the Chvátal-Harary lower bound, attained by trees: Chvátal 1977).

    F_m(n) = largest e such that EVERY connected graph on n vertices with <= e edges is K_m-good
    f_m(n) = largest e such that SOME  connected graph on n vertices with  e edges is K_m-good

Same CEGAR oracle as r3good.py with "triangle-free" replaced by "K_m-free" and N = (m-1)(n-1)+1.
m = 3 must reproduce r3good.py exactly (regression test).

    python rmgood.py 3 3 4 5 6      # m=3: regression against BEFRS80 / BBH98
    python rmgood.py 4 3 4 5 6      # m=4
    python rmgood.py 4 6 --max      # same, F restricted to maximal K_m-free graphs (much faster UNSAT)
"""
import itertools, json, os, sys, time
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import networkx as nx
from networkx.algorithms import isomorphism as iso
from r3good import Oracle, connected_graphs, is_spanning_subgraph, witness_works

HERE = os.path.dirname(os.path.abspath(__file__))


class OracleM(Oracle):
    def __init__(self, N, m, maximal=False):
        self.N, self.m = N, m
        self.var = {}
        for a, b in itertools.combinations(range(N), 2):
            self.var[(a, b)] = len(self.var) + 1
        self.top = len(self.var)
        self.base = []
        for S in itertools.combinations(range(N), m):                 # F is K_m-free
            self.base.append([-self.x(a, b) for a, b in itertools.combinations(S, 2)])
        self._lex()
        if maximal:
            self._maximal()

    def _maximal(self):
        """Restrict to MAXIMAL K_m-free F: every non-edge uv has a K_{m-2} inside N(u) & N(v).
        Sound: a Ramsey graph F extends to a maximal K_m-free F' on the same vertex set, and the
        complement only shrinks, so F' is still a Ramsey graph (for m=3 this is the mtf reduction of
        Brandt-Brinkmann-Harmuth). Auxiliaries are one-directional (aux -> conjunction)."""
        N, m = self.N, self.m
        for u, v in itertools.combinations(range(N), 2):
            rest = [w for w in range(N) if w not in (u, v)]
            common = {}
            for w in rest:                                   # c_w -> x_uw and x_vw
                c = self._new()
                common[w] = c
                self.base.append([-c, self.x(u, w)])
                self.base.append([-c, self.x(v, w)])
            if m == 3:
                self.base.append([self.x(u, v)] + [common[w] for w in rest])
                continue
            big = [self.x(u, v)]
            for S in itertools.combinations(rest, m - 2):    # p_S -> all of S common, S a clique
                p_ = self._new()
                for w in S:
                    self.base.append([-p_, common[w]])
                for a, b in itertools.combinations(S, 2):
                    self.base.append([-p_, self.x(a, b)])
                big.append(p_)
            self.base.append(big)


def check_witness_m(H, F, N, m, vf2_upto=13):
    """Independent of the oracle: F is K_m-free (brute force) and H is not a subgraph of its complement.
    The embedding test is a separate CSP (injective map, no H-edge lands on an F-edge or collapses)
    refuted by CaDiCaL, i.e. different code and a different solver from the oracle (Glucose + backtracking).
    For N <= vf2_upto networkx VF2 must agree as well (VF2 non-existence proofs get slow beyond that)."""
    from pysat.solvers import Cadical153
    G = nx.Graph()
    G.add_nodes_from(range(N))
    G.add_edges_from(F)
    for S in itertools.combinations(range(N), m):
        if all(G.has_edge(a, b) for a, b in itertools.combinations(S, 2)):
            return False
    hv = list(H.nodes())
    idx = {h: i for i, h in enumerate(hv)}
    var = lambda i, v: i * N + v + 1
    cl = []
    for i in range(len(hv)):
        cl.append([var(i, v) for v in range(N)])
        for v, w in itertools.combinations(range(N), 2):
            cl.append([-var(i, v), -var(i, w)])
    for v in range(N):
        for i, j in itertools.combinations(range(len(hv)), 2):
            cl.append([-var(i, v), -var(j, v)])
    for a, b in H.edges():
        i, j = idx[a], idx[b]
        for v, w in G.edges():
            cl.append([-var(i, v), -var(j, w)])
            cl.append([-var(i, w), -var(j, v)])
    with Cadical153(bootstrap_with=cl) as s:
        embeds = s.solve()
    if N <= vf2_upto:
        vf2 = iso.GraphMatcher(nx.complement(G), H).subgraph_is_monomorphic()
        assert vf2 == embeds, "CSP check and VF2 disagree"
    return not embeds


def run(n, m, graphs=None, slow=5.0, maximal=False):
    N = (m - 1) * (n - 1) + 1
    t0 = time.perf_counter()
    graphs = sorted(graphs or connected_graphs(n), key=lambda G: -G.number_of_edges())
    oracle = OracleM(N, m, maximal=maximal)
    good, pool = [], []
    stats = dict(unsat_runs=0, sat_runs=0, by_containment=0, by_pool=0)
    by_e, verdicts = {}, []
    for H in graphs:
        e = H.number_of_edges()
        g6 = nx.to_graph6_bytes(H, header=False).decode().strip()
        if any(is_spanning_subgraph(H, G) for G in good if G.number_of_edges() > e):
            by_e.setdefault(e, []).append(True)
            verdicts.append((g6, e, True))
            stats["by_containment"] += 1
            continue
        hit = next((F for F in pool if witness_works(H, F, N)), None)
        if hit is not None:
            assert check_witness_m(H, hit, N, m), "pool witness failed independent check"
            by_e.setdefault(e, []).append(False)
            verdicts.append((g6, e, False))
            stats["by_pool"] += 1
            continue
        t1 = time.perf_counter()
        isgood, F, st = oracle.decide(H)
        dt = time.perf_counter() - t1
        if isgood:
            good.append(H)
            stats["unsat_runs"] += 1
            print(f"   m={m} n={n} e={e:>2} GOOD   UNSAT after {st['rounds']:>5} rounds, {st['lazy']:>8} lazy clauses, {dt:7.1f}s")
        else:
            assert check_witness_m(H, F, N, m), "SAT witness failed independent check"
            pool.append(F)
            stats["sat_runs"] += 1
            if dt > slow:
                print(f"   m={m} n={n} e={e:>2} bad    witness after {st['rounds']:>5} rounds, {dt:7.1f}s")
        by_e.setdefault(e, []).append(isgood)
        verdicts.append((g6, e, isgood))
    f_val = max(e for e, vs in by_e.items() if any(vs))
    F_val = n - 2
    for e in sorted(by_e):
        if all(by_e[e]):
            F_val = e
        else:
            break
    h_val = min(G.number_of_edges() for G in good)
    table = {e: (sum(vs), len(vs)) for e, vs in sorted(by_e.items())}
    ngood = sum(g for g, t in table.values())
    print(f"m={m} n={n} N={N} connected={len(graphs)} good={ngood}  F_m(n)={F_val}  f_m(n)={f_val}  h_m(n)={h_val}"
          f"  {stats}  {time.perf_counter() - t0:.1f}s")
    print("   good/total by edges: " + "  ".join(f"{e}:{g}/{t}" for e, (g, t) in table.items()))
    return dict(m=m, n=n, N=N, F=F_val, f=f_val, h=h_val, good=ngood, total=len(graphs), table=table, stats=stats,
                maximal_good=[sorted(G.edges()) for G in good], witnesses=[sorted(F) for F in pool],
                verdicts=verdicts, seconds=round(time.perf_counter() - t0, 1))


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    maximal = "--max" in sys.argv                       # restrict F to maximal K_m-free graphs
    m = int(args[0])
    ns = [int(a) for a in args[1:]] or [3, 4, 5]
    out = []
    for n in ns:
        out.append(run(n, m, maximal=maximal))
        tag = f"results_K{m}_{'_'.join(map(str, ns))}{'_max' if maximal else ''}.json"
        json.dump(out, open(os.path.join(HERE, tag), "w"), indent=1)
