"""Erdős Problem #1182 — independent SAT verification of K3-goodness.

A connected graph H on n vertices is K3-good if R(K3, H) = 2n - 1, i.e. every triangle-free
graph F on N = 2n-1 vertices has H as a subgraph of its complement.

    F(n) = largest m such that EVERY connected graph on n vertices with <= m edges is good
    f(n) = largest m such that SOME  connected graph on n vertices with  m edges is good
(erdosproblems.com notation; Brandt-Brinkmann-Harmuth 1998 call these f(K3,n) and g(K3,n).)

Method, per graph H:  CEGAR over a SAT formula on the edges of F.
    variables   x_e  for each pair e of [N]            (e is an edge of F)
    base        no triangle in F
    symmetry    rows of the adjacency matrix lexicographically sorted (Codish et al., sound)
    lazy        for every embedding phi of H found in the complement of a model F:
                    OR_{uv in E(H)} x_{phi(u)phi(v)}     (some image edge must lie in F)
    UNSAT  => H is good.      SAT with no embedding left => H is not good, F is a witness.
Every "not good" verdict is re-checked by independent code (networkx monomorphism + brute-force
triangle test). Monotonicity is used only in the sound direction: a connected spanning subgraph
of a good graph is good.

    python r3good.py 3 4 5 6        # must reproduce BEFRS 1980: F = 2,5,7,8   f = 2,5,8,12
    python r3good.py 7              # claims of BBH 1998: F(7) = 11, f(7) = 16
"""
import io, itertools, json, os, sys, time
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)   # reconfigure, never re-wrap: a second wrapper closes the shared buffer when collected
import networkx as nx
from networkx.algorithms import isomorphism as iso
from pysat.solvers import Glucose4

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- graph enumeration
def connected_graphs(n):
    """All connected graphs on n vertices up to isomorphism (n <= 7 via the networkx atlas)."""
    if n > 7:
        raise SystemExit("atlas only covers n <= 7; supply a generator for larger n")
    out = []
    for G in nx.graph_atlas_g():
        if G.number_of_nodes() == n and n > 0 and nx.is_connected(G):
            out.append(nx.convert_node_labels_to_integers(G))
    return out


# ---------------------------------------------------------------- embeddings
def bfs_order(H):
    order = list(nx.bfs_tree(H, max(H.degree, key=lambda t: t[1])[0]))
    back = [[w for w in order[:i] if H.has_edge(order[i], w)] for i in range(len(order))]
    return order, back


def embeddings(H, adj, limit):
    """Yield up to `limit` injective maps V(H) -> [N] sending edges of H to edges of `adj`."""
    order, back = bfs_order(H)
    N = len(adj)
    phi, used, found = {}, [False] * N, [0]

    def rec(i):
        if found[0] >= limit:
            return
        if i == len(order):
            found[0] += 1
            yield dict(phi)
            return
        v = order[i]
        if back[i]:
            cand = set(adj[phi[back[i][0]]])
            for w in back[i][1:]:
                cand &= adj[phi[w]]
        else:
            cand = range(N)
        for c in cand:
            if not used[c]:
                used[c] = True
                phi[v] = c
                yield from rec(i + 1)
                used[c] = False
                del phi[v]
                if found[0] >= limit:
                    return

    yield from rec(0)


def is_spanning_subgraph(H1, H2):
    """H1 subgraph of H2 on the same number of vertices (up to isomorphism)."""
    if H1.number_of_edges() > H2.number_of_edges():
        return False
    adj = [set(H2[v]) for v in range(H2.number_of_nodes())]
    return next(embeddings(H1, adj, 1), None) is not None


# ---------------------------------------------------------------- SAT side
class Oracle:
    def __init__(self, N):
        self.N = N
        self.var = {}
        for a, b in itertools.combinations(range(N), 2):
            self.var[(a, b)] = len(self.var) + 1
        self.top = len(self.var)
        self.base = []
        for a, b, c in itertools.combinations(range(N), 3):
            self.base.append([-self.x(a, b), -self.x(b, c), -self.x(a, c)])
        self._lex()

    def x(self, a, b):
        return self.var[(a, b) if a < b else (b, a)]

    def _new(self):
        self.top += 1
        return self.top

    def _lex(self):
        """row_i <=lex row_j for all i<j, comparing columns k not in {i,j} (sound symmetry break)."""
        N = self.N
        for i, j in itertools.combinations(range(N), 2):
            prev = None                                   # None means "true"
            cols = [k for k in range(N) if k not in (i, j)]
            for t, k in enumerate(cols):
                a, b = self.x(i, k), self.x(j, k)
                guard = [] if prev is None else [-prev]
                self.base.append(guard + [-a, b])          # equal so far => a <= b
                if t < len(cols) - 1:
                    e = self._new()
                    self.base.append(guard + [a, b, e])    # equal so far and a=b=0 => e
                    self.base.append(guard + [-a, -b, e])  # equal so far and a=b=1 => e
                    prev = e

    def decide(self, H, batch=300, log=None):
        """Return (True, None, stats) if H is K3-good, else (False, F_edges, stats)."""
        N = self.N
        hedges = list(H.edges())
        s = Glucose4(bootstrap_with=self.base)
        lazy, rounds = 0, 0
        try:
            while True:
                rounds += 1
                if not s.solve():
                    return True, None, dict(rounds=rounds, lazy=lazy)
                model = set(l for l in s.get_model() if l > 0)
                F = [(a, b) for (a, b), v in self.var.items() if v in model]
                comp = [set(range(N)) - {a} for a in range(N)]
                for a, b in F:
                    comp[a].discard(b)
                    comp[b].discard(a)
                got = 0
                for phi in embeddings(H, comp, batch):
                    cl = sorted({self.x(phi[u], phi[v]) for u, v in hedges})
                    s.add_clause(cl)
                    if log is not None:
                        log.append(cl)
                    got += 1
                lazy += got
                if got == 0:
                    return False, F, dict(rounds=rounds, lazy=lazy)
        finally:
            s.delete()


# ---------------------------------------------------------------- independent checking
def check_witness(H, F, N):
    G = nx.Graph()
    G.add_nodes_from(range(N))
    G.add_edges_from(F)
    for a, b, c in itertools.combinations(range(N), 3):
        if G.has_edge(a, b) and G.has_edge(b, c) and G.has_edge(a, c):
            return False
    C = nx.complement(G)
    return not iso.GraphMatcher(C, H).subgraph_is_monomorphic()


def witness_works(H, F, N):
    comp = [set(range(N)) - {a} for a in range(N)]
    for a, b in F:
        comp[a].discard(b)
        comp[b].discard(a)
    return next(embeddings(H, comp, 1), None) is None


# ---------------------------------------------------------------- driver
def run(n):
    N = 2 * n - 1
    t0 = time.perf_counter()
    graphs = sorted(connected_graphs(n), key=lambda G: -G.number_of_edges())
    oracle = Oracle(N)
    good, bad, pool = [], [], []          # pool: witnesses F (triangle-free on N vertices)
    stats = dict(unsat_runs=0, sat_runs=0, by_containment=0, by_pool=0)
    verdict = {}
    for idx, H in enumerate(graphs):
        m = H.number_of_edges()
        key = idx
        if any(is_spanning_subgraph(H, G) for G in good if G.number_of_edges() > m):
            verdict[key] = True
            stats["by_containment"] += 1
            continue
        hit = next((F for F in pool if witness_works(H, F, N)), None)
        if hit is not None:
            assert check_witness(H, hit, N), "pool witness failed independent check"
            verdict[key] = False
            bad.append(H)
            stats["by_pool"] += 1
            continue
        t1 = time.perf_counter()
        isgood, F, st = oracle.decide(H)
        dt = time.perf_counter() - t1
        if isgood:
            good.append(H)
            verdict[key] = True
            stats["unsat_runs"] += 1
            print(f"   n={n} m={m:>2} GOOD   UNSAT after {st['rounds']:>5} rounds, {st['lazy']:>7} lazy clauses, {dt:6.1f}s")
        else:
            assert check_witness(H, F, N), "SAT witness failed independent check"
            pool.append(F)
            bad.append(H)
            verdict[key] = False
            stats["sat_runs"] += 1
            if dt > 5:
                print(f"   n={n} m={m:>2} bad    witness after {st['rounds']:>5} rounds, {dt:6.1f}s")
    by_m = {}
    for idx, H in enumerate(graphs):
        by_m.setdefault(H.number_of_edges(), []).append(verdict[idx])
    f_val = max(m for m, vs in by_m.items() if any(vs))
    F_val = n - 2
    for m in sorted(by_m):
        if all(by_m[m]):
            F_val = m
        else:
            break
    # h(n): smallest size of a maximal good graph (BBH 1998)
    maximal = [G for G in good]           # graphs certified by UNSAT are exactly the maximal good ones
    h_val = min(G.number_of_edges() for G in maximal)
    table = {m: (sum(vs), len(vs)) for m, vs in sorted(by_m.items())}
    print(f"n={n}  N={N}  connected graphs={len(graphs)}  F(n)={F_val}  f(n)={f_val}  h(n)={h_val}"
          f"   [{stats}]  {time.perf_counter() - t0:.1f}s")
    print("   good/total by edge count: " + "  ".join(f"{m}:{g}/{t}" for m, (g, t) in table.items()))
    return dict(n=n, N=N, F=F_val, f=f_val, h=h_val, table=table, stats=stats,
                maximal_good=[sorted(G.edges()) for G in maximal],
                seconds=round(time.perf_counter() - t0, 1))


if __name__ == "__main__":
    ns = [int(a) for a in sys.argv[1:]] or [3, 4, 5, 6]
    results = []
    for n in ns:
        results.append(run(n))
        json.dump(results, open(os.path.join(HERE, f"results_{'_'.join(map(str, ns))}.json"), "w"), indent=1)
