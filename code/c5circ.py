"""Quick rigorous upper bounds on F(n) from CIRCULANT certificates against C5 blow-ups.

c5top.py finds the sparsest certificate exactly but slows down past n = 13. Every extremal graph it found for
n <= 12 is a circulant or close to one (K4, octahedron = C6(1,2), C7(1,2), Wagner = C8(1,4), C12(2,3)), so this
script just tests candidates: circulants C_n(S) with up to 3 jumps, and circulants on n-1 vertices plus a
pendant vertex. A candidate with no placement in the five cyclic bags is a certificate: F(n) <= e(H) - 1.
Not necessarily optimal; every reported bound is checked by the SAT-free search of c5verify.py.

    python c5circ.py 8 30
"""
import itertools, json, os, sys, time
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import networkx as nx
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from c5bound import capacity_vectors
from c5verify import count_placements

HERE = os.path.dirname(os.path.abspath(__file__))


class Feasible:
    """Is there a placement of H (n vertices) into five cyclic bags with capacities k?"""

    def __init__(self, n, k):
        self.n = n
        self.b = lambda v, i: v * 5 + i + 1
        cl, top = [], 5 * n
        for v in range(n):
            cl.append([self.b(v, i) for i in range(5)])
        for i in range(5):
            if k[i] < n:
                enc = CardEnc.atmost(lits=[self.b(v, i) for v in range(n)], bound=k[i], top_id=top, encoding=EncType.seqcounter)
                top = max(top, enc.nv)
                cl += enc.clauses
        self.base = cl

    def __call__(self, edges):
        cl = list(self.base)
        for u, v in edges:
            for i in range(5):
                for j in ((i + 2) % 5, (i + 3) % 5):
                    cl.append([-self.b(u, i), -self.b(v, j)])
        with Glucose4(bootstrap_with=cl) as s:
            return s.solve()


def candidates(n, max_jumps=3):
    """(description, edge list) sorted by number of edges."""
    out = []
    for m, pend in ((n, 0), (n - 1, 1)):
        for r in range(1, max_jumps + 1):
            for S in itertools.combinations(range(1, m // 2 + 1), r):
                G = nx.circulant_graph(m, list(S))
                if not nx.is_connected(G):
                    continue
                edges = list(G.edges())
                if pend:
                    edges.append((0, m))
                out.append((len(edges), f"C{m}{S}" + (" + pendant" if pend else ""), edges))
    out.sort(key=lambda t: t[0])
    return out


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    known = {4: 5, 5: 7, 6: 8, 7: 11, 8: 11, 9: 16, 10: 18, 11: 23, 12: 23}
    results = {}
    for n in range(lo, hi + 1):
        t0 = time.perf_counter()
        vecs = capacity_vectors(n)
        checkers = [(k, Feasible(n, k)) for k in vecs]
        best = None
        for e, name, edges in candidates(n):
            if best is not None and e >= best[0]:
                break
            for k, feas in checkers:
                if not feas(edges):
                    best = (e, name, k, edges)
                    break
        if best is None:
            print(f"n={n:>2}: no circulant certificate with <= 3 jumps   ({time.perf_counter() - t0:.0f}s)")
            continue
        e, name, k, edges = best
        H = nx.Graph(); H.add_nodes_from(range(n)); H.add_edges_from(edges)
        assert nx.is_connected(H) and count_placements(H, k)[0] == 0, "SAT-free check failed"
        tag = f"   (F(n) = {known[n]})" if n in known else ""
        print(f"n={n:>2}: F(n) <= {e - 1:>3}  = {(e - 1) / n:.2f} n   via {name}, parts {k}{tag}   ({time.perf_counter() - t0:.0f}s)")
        results[str(n)] = dict(bound=e - 1, parts=list(k), H_edges=[list(x) for x in edges], graph=name)
        json.dump(results, open(os.path.join(HERE, f"c5circ_{lo}_{hi}.json"), "w"), indent=1)
