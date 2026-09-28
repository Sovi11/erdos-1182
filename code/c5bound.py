"""Upper bounds on F(n) (Erdős #1182) from blow-ups of the 5-cycle.

Let k = (k_0..k_4), sum = 2n-1. The blow-up C5[k] (vertex i becomes an independent set of size k_i, adjacent
vertices become complete bipartite) is triangle-free on 2n-1 vertices. Its complement is again a 5-cycle of
CLIQUES (because the complement of C5 is C5): bags B_0..B_4 of sizes k_i, consecutive bags completely joined.
So a graph H on n vertices lies in the complement iff V(H) can be split into bags U_0..U_4 with |U_i| <= k_i
such that no edge of H joins bags at cyclic distance 2. If a CONNECTED H admits no such placement then
R(K3, H) > 2n-1, H is not K3-good, and therefore

        F(n) <= e(H) - 1.

c5(n) := min over k and over connected placement-free H of e(H) - 1. Brandt-Brinkmann-Harmuth (1998, Problem 1)
ask whether F(n) = c5(n) for all large n. This program computes c5(n) exactly by a CEGAR loop:

    outer solver : edge variables of H, at most e edges, rows lexicographically sorted (sound symmetry break)
    inner check  : is there a placement?  yes -> add clause "H has an edge joining two bags at distance 2 of
                   THIS placement";  no -> H is a certificate.  Disconnected candidates get a cut clause.

    python c5bound.py 4 14            # c5(n) for n = 4..14, balanced part sizes and the BBH family
"""
import itertools, json, os, sys, time
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import networkx as nx
from pysat.solvers import Glucose4, Cadical153
from pysat.card import ITotalizer, CardEnc, EncType

HERE = os.path.dirname(os.path.abspath(__file__))


def capacity_vectors(n, slack=0):
    """Part sizes (k_0..k_4), sum 2n-1, 1 <= k_i <= ceil((2n-1)/5) + slack, up to rotation and reflection."""
    N = 2 * n - 1
    kmax = -(-N // 5) + slack
    seen, out = set(), []
    for k in itertools.product(range(1, kmax + 1), repeat=5):
        if sum(k) != N:
            continue
        variants = []
        for r in range(5):
            rot = k[r:] + k[:r]
            variants += [rot, rot[::-1]]
        canon = min(variants)
        if canon not in seen:
            seen.add(canon)
            out.append(canon)
    return out


class Placement:
    """Inner problem: place V(H) into five cyclic bags with capacities k, no H-edge between bags at distance 2."""

    def __init__(self, n, k):
        self.n, self.k = n, k
        self.b = lambda v, i: v * 5 + i + 1
        self.base = []
        top = 5 * n
        for v in range(n):
            self.base.append([self.b(v, i) for i in range(5)])
            for i, j in itertools.combinations(range(5), 2):
                self.base.append([-self.b(v, i), -self.b(v, j)])
        for i in range(5):
            if k[i] < n:
                enc = CardEnc.atmost(lits=[self.b(v, i) for v in range(n)], bound=k[i], top_id=top, encoding=EncType.seqcounter)
                top = max(top, enc.nv)
                self.base += enc.clauses
        self.far = [(i, (i + 2) % 5) for i in range(5)]           # unordered pairs of bags at cyclic distance 2

    def find(self, edges, how_many=1):
        """Placements (bag index per vertex), [] if none exists. The first one returned has the FEWEST vertex
        pairs in bags at distance 2: the clause it produces for the outer solver is 'H has an edge among those
        pairs', so fewer pairs means a stronger clause. Minimised by lowering a totalizer bound until UNSAT."""
        n = self.n
        cl = list(self.base)
        for u, v in edges:
            for i, j in self.far:
                cl.append([-self.b(u, i), -self.b(v, j)])
                cl.append([-self.b(u, j), -self.b(v, i)])
        top = max(max(abs(l) for l in c) for c in cl)
        z = {}
        for u, v in itertools.combinations(range(n), 2):          # z_uv <- u, v in bags at distance 2
            top += 1
            z[(u, v)] = top
            for i, j in self.far:
                cl.append([-self.b(u, i), -self.b(v, j), top])
                cl.append([-self.b(u, j), -self.b(v, i), top])
        tot = ITotalizer(lits=list(z.values()), ubound=len(z), top_id=top)
        out = []
        with Glucose4(bootstrap_with=cl + tot.cnf.clauses) as s:
            read = lambda model: [next(i for i in range(5) if model[self.b(v, i) - 1] > 0) for v in range(n)]
            if not s.solve():
                tot.delete()
                return []
            best = read(s.get_model())
            far = lambda pl: sum(1 for u, v in z if (pl[u] - pl[v]) % 5 in (2, 3))
            while True:
                bound = far(best) - 1
                if bound < 0 or not s.solve(assumptions=[-tot.rhs[bound]]):
                    break
                best = read(s.get_model())
            out.append(best)
            s.add_clause([-self.b(v, best[v]) for v in range(n)])
            bound = far(best) + 2                                  # a few more near-optimal, different placements
            while len(out) < how_many and s.solve(assumptions=[-tot.rhs[bound]] if bound < len(tot.rhs) else []):
                pl = read(s.get_model())
                out.append(pl)
                s.add_clause([-self.b(v, pl[v]) for v in range(n)])
        tot.delete()
        return out


def lex_clauses(n, y, top):
    """rows of the adjacency matrix of H lexicographically sorted (compare rows i<j outside columns i, j)."""
    cl = []
    for i, j in itertools.combinations(range(n), 2):
        prev = None
        cols = [c for c in range(n) if c not in (i, j)]
        for t, c in enumerate(cols):
            a, b = y(i, c), y(j, c)
            guard = [] if prev is None else [-prev]
            cl.append(guard + [-a, b])
            if t < len(cols) - 1:
                top += 1
                cl.append(guard + [a, b, top])
                cl.append(guard + [-a, -b, top])
                prev = top
    return cl, top


def min_bad_edges(n, k, e_lo, e_hi, per_round=4, log=None):
    """Smallest e in [e_lo, e_hi] such that a connected H with <= e edges has no placement for k, with H.
    Returns (e, edges) or (None, None)."""
    pairs = list(itertools.combinations(range(n), 2))
    var = {p: t + 1 for t, p in enumerate(pairs)}
    y = lambda a, b: var[(a, b) if a < b else (b, a)]
    top = len(pairs)
    lex, top = lex_clauses(n, y, top)
    tot = ITotalizer(lits=[var[p] for p in pairs], ubound=e_hi, top_id=top)
    P = Placement(n, k)
    far_of = {}
    s = Glucose4(bootstrap_with=lex + tot.cnf.clauses)
    for v in range(n):                                        # connected => every vertex has a neighbour
        s.add_clause([y(v, w) for w in range(n) if w != v])
    rounds = 0
    try:
        for e in range(e_lo, e_hi + 1):
            assume = [-tot.rhs[e]] if e < len(tot.rhs) else []
            while s.solve(assumptions=assume):
                rounds += 1
                model = s.get_model()
                edges = [p for p in pairs if model[var[p] - 1] > 0]
                G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(edges)
                if not nx.is_connected(G):
                    comp = next(iter(nx.connected_components(G)))
                    s.add_clause([y(a, b) for a in comp for b in range(n) if b not in comp])
                    continue
                places = P.find(edges, per_round)
                if not places:
                    return e, edges, rounds
                for place in places:
                    s.add_clause([var[(a, b)] for a, b in pairs if (place[a] - place[b]) % 5 in (2, 3)])
            if log:
                log(f"      k={k}: no bad connected graph with <= {e} edges ({rounds} rounds)")
        return None, None, rounds
    finally:
        s.delete()
        tot.delete()


def verify_bad(n, k, edges):
    """Independent re-check with a different solver and a different encoding (pairwise capacity via pigeonhole
    is too big, so: CaDiCaL + sequential counters rebuilt from scratch, plus connectivity via networkx)."""
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(edges)
    if not nx.is_connected(G):
        return False
    b = lambda v, i: v * 5 + i + 1
    cl, top = [], 5 * n
    for v in range(n):
        cl.append([b(v, i) for i in range(5)])
    for i in range(5):
        enc = CardEnc.atmost(lits=[b(v, i) for v in range(n)], bound=k[i], top_id=top, encoding=EncType.totalizer)
        top = max(top, enc.nv)
        cl += enc.clauses
    for u, v in edges:
        for i in range(5):
            for j in ((i + 2) % 5, (i + 3) % 5):
                cl.append([-b(u, i), -b(v, j)])
    with Cadical153(bootstrap_with=cl) as s:
        return not s.solve()


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    slack = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3].isdigit() else 0
    known_F = {3: 2, 4: 5, 5: 7, 6: 8, 7: 11, 8: 11, 9: 16, 10: 18, 11: 23, 12: 23}
    results = {}
    for n in range(lo, hi + 1):
        t0 = time.perf_counter()
        vecs = capacity_vectors(n, slack)
        best = (None, None, None)
        e_hi = n * (n - 1) // 2
        for k in vecs:
            cap = e_hi if best[0] is None else best[0] - 1          # only look for strictly better
            if cap < n - 1:
                break
            e, edges, rounds = min_bad_edges(n, k, n - 1, cap, log=print if '--verbose' in sys.argv else None)
            if e is not None:
                assert verify_bad(n, k, edges), "independent check failed"
                best = (e, k, edges)
        e, k, edges = best
        dt = time.perf_counter() - t0
        if e is None:
            print(f"n={n:>2}: no C5 blow-up on {2 * n - 1} vertices forces a bad connected graph   ({len(vecs)} part-size vectors, {dt:.0f}s)")
            continue
        tag = ""
        if n in known_F:
            tag = "  = F(n)" if e - 1 == known_F[n] else f"  (F(n) = {known_F[n]})"
        print(f"n={n:>2}: c5(n) = {e - 1:>3}{tag}   parts {k}   witness H with {e} edges   ({len(vecs)} vectors, {dt:.0f}s)")
        results[n] = dict(bound=e - 1, parts=k, H_edges=edges, g6=nx.to_graph6_bytes(nx.Graph(edges), header=False).decode().strip())
        json.dump(results, open(os.path.join(HERE, f"c5bound_{lo}_{hi}_slack{slack}.json"), "w"), indent=1)
