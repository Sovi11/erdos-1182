"""Upper bounds on F(n) (Erdős #1182) from blow-ups of ANY small triangle-free base graph M.

F = M[k]: vertex i of M becomes an independent set of size k_i (sum = 2n-1), adjacent vertices of M become
complete bipartite. F is triangle-free. A graph H on n vertices is a subgraph of the complement of F iff its
vertices can be assigned to the bags i in V(M), at most k_i per bag, so that no edge of H joins two bags that
are ADJACENT in M. A connected H with no such assignment has R(K3, H) > 2n-1, hence F(n) <= e(H) - 1.

c5top.py is the special case M = C5. Here M ranges over a small zoo and the part sizes are near-uniform
(floor or ceiling of (2n-1)/|M|, every choice of which bags get the extra vertex, up to automorphisms of M).

    python blowtop.py 6 12 --workers 4 --budget 600
"""
import argparse, itertools, json, os, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import networkx as nx
from networkx.algorithms import isomorphism as iso
from pysat.solvers import Glucose4, Cadical153
from pysat.card import ITotalizer, CardEnc, EncType
from c5bound import lex_clauses

HERE = os.path.dirname(os.path.abspath(__file__))


def zoo():
    Z = {"C5": nx.cycle_graph(5),
         "And3 (Wagner, 8)": nx.circulant_graph(8, [1, 4]),
         "And4 (11)": nx.circulant_graph(11, [1, 4]),
         "And5 (14)": nx.circulant_graph(14, [1, 4, 7]),
         "C13(1,5)": nx.circulant_graph(13, [1, 5]),
         "Petersen": nx.petersen_graph(),
         "Groetzsch (11)": nx.mycielski_graph(4),
         "Clebsch (16)": nx.Graph([(a, b) for a in range(16) for b in range(a + 1, 16) if bin(a ^ b).count("1") in (1, 4)]),
         "C7": nx.cycle_graph(7)}
    for name, M in Z.items():
        assert sum(nx.triangles(M).values()) == 0, name
    return Z


def weight_vectors(M, N, limit=40):
    """Near-uniform part sizes up to automorphisms of M."""
    t = M.number_of_nodes()
    q, r = divmod(N, t)
    if q == 0:
        return []
    autos = [tuple(m[i] for i in range(t)) for m in itertools.islice(iso.GraphMatcher(M, M).isomorphisms_iter(), 5000)]
    seen, out = set(), []
    for extra in itertools.combinations(range(t), r):
        k = tuple(q + (1 if i in extra else 0) for i in range(t))
        canon = min(tuple(k[a[i]] for i in range(t)) for a in autos)
        if canon not in seen:
            seen.add(canon)
            out.append(k)
            if len(out) >= limit:
                break
    return out


def max_weight_independent(M, k):
    """Largest total part size over independent sets of M = independence number of the blow-up."""
    best = 0
    nodes = list(M.nodes())
    def rec(i, chosen, w):
        nonlocal best
        if i == len(nodes):
            best = max(best, w)
            return
        v = nodes[i]
        if all(not M.has_edge(v, u) for u in chosen):
            rec(i + 1, chosen + [v], w + k[v])
        rec(i + 1, chosen, w)
    rec(0, [], 0)
    return best


class Placement:
    def __init__(self, n, M, k):
        self.n, self.t, self.k = n, M.number_of_nodes(), k
        self.medges = [tuple(e) for e in M.edges()]
        self.adjacent = {frozenset(e) for e in self.medges}
        self.b = lambda v, i: v * self.t + i + 1
        self.base, top = [], n * self.t
        for v in range(n):
            self.base.append([self.b(v, i) for i in range(self.t)])
            for i, j in itertools.combinations(range(self.t), 2):
                self.base.append([-self.b(v, i), -self.b(v, j)])
        for i in range(self.t):
            if k[i] < n:
                enc = CardEnc.atmost(lits=[self.b(v, i) for v in range(n)], bound=k[i], top_id=top, encoding=EncType.seqcounter)
                top = max(top, enc.nv)
                self.base += enc.clauses
        self.top = top

    def far(self, place, a, b):
        return frozenset((place[a], place[b])) in self.adjacent

    def find(self, edges, how_many=1):
        n, t = self.n, self.t
        cl = list(self.base)
        for u, v in edges:
            for i, j in self.medges:
                cl.append([-self.b(u, i), -self.b(v, j)])
                cl.append([-self.b(u, j), -self.b(v, i)])
        top, z = self.top, {}
        for u, v in itertools.combinations(range(n), 2):
            top += 1
            z[(u, v)] = top
            for i, j in self.medges:
                cl.append([-self.b(u, i), -self.b(v, j), top])
                cl.append([-self.b(u, j), -self.b(v, i), top])
        tot = ITotalizer(lits=list(z.values()), ubound=len(z), top_id=top)
        out = []
        with Glucose4(bootstrap_with=cl + tot.cnf.clauses) as s:
            read = lambda model: [next(i for i in range(t) if model[self.b(v, i) - 1] > 0) for v in range(n)]
            cost = lambda pl: sum(1 for u, v in z if self.far(pl, u, v))
            if s.solve():
                best = read(s.get_model())
                while cost(best) > 0 and s.solve(assumptions=[-tot.rhs[cost(best) - 1]]):
                    best = read(s.get_model())
                out.append(best)
                s.add_clause([-self.b(v, best[v]) for v in range(n)])
                bound = cost(best) + 2
                while len(out) < how_many and s.solve(assumptions=[-tot.rhs[bound]] if bound < len(tot.rhs) else []):
                    pl = read(s.get_model())
                    out.append(pl)
                    s.add_clause([-self.b(v, pl[v]) for v in range(n)])
        tot.delete()
        return out


def tighten(n, mname, medges, t, k, e_start, budget):
    t0 = time.perf_counter()
    M = nx.Graph(); M.add_nodes_from(range(t)); M.add_edges_from(medges)
    pairs = list(itertools.combinations(range(n), 2))
    var = {p: i + 1 for i, p in enumerate(pairs)}
    y = lambda a, b: var[(a, b) if a < b else (b, a)]
    lex, top = lex_clauses(n, y, len(pairs))
    tot = ITotalizer(lits=[var[p] for p in pairs], ubound=e_start, top_id=top)
    P = Placement(n, M, k)
    s = Glucose4(bootstrap_with=lex + tot.cnf.clauses)
    for v in range(n):
        s.add_clause([y(v, w) for w in range(n) if w != v])
    best_e, best_edges, status, rounds, e = None, None, "budget", 0, e_start
    try:
        while e >= n - 1:
            s.conf_budget(200000)
            res = s.solve_limited(assumptions=[-tot.rhs[e]] if e < len(tot.rhs) else [], expect_interrupt=False)
            if res is None:
                if time.perf_counter() - t0 > budget:
                    break
                continue
            if res is False:
                status = "minimal" if best_e is not None else "none"
                break
            rounds += 1
            model = s.get_model()
            edges = [p for p in pairs if model[var[p] - 1] > 0]
            G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(edges)
            if not nx.is_connected(G):
                comp = next(iter(nx.connected_components(G)))
                s.add_clause([y(a, b) for a in comp for b in range(n) if b not in comp])
                continue
            places = P.find(edges, 4)
            if not places:
                best_e, best_edges = len(edges), edges
                e = best_e - 1
                continue
            clauses = [[var[(a, b)] for a, b in pairs if P.far(pl, a, b)] for pl in places]
            if any(not c for c in clauses):                   # a placement with no far pairs fits EVERY graph
                status = "none"
                break
            for c in clauses:
                s.add_clause(c)
            if time.perf_counter() - t0 > budget:
                break
    finally:
        s.delete()
        tot.delete()
    return dict(M=mname, k=k, best_e=best_e, edges=best_edges, status=status, rounds=rounds, seconds=time.perf_counter() - t0)


def _watch_parent():
    """Workers must not outlive a killed parent (two stopped searches left five of them burning cores)."""
    import multiprocessing, threading
    parent = multiprocessing.parent_process()

    def watchdog():
        while parent.is_alive():
            time.sleep(5)
        os._exit(0)

    if parent is not None:
        threading.Thread(target=watchdog, daemon=True).start()


def _job(args):
    return tighten(*args)


def verify(n, M, k, edges):
    """Independent re-check: different solver, different cardinality encoding, no objective."""
    H = nx.Graph(); H.add_nodes_from(range(n)); H.add_edges_from(edges)
    if not nx.is_connected(H) or sum(k) != 2 * n - 1:
        return False
    t = M.number_of_nodes()
    b = lambda v, i: v * t + i + 1
    cl, top = [], n * t
    for v in range(n):
        cl.append([b(v, i) for i in range(t)])
    for i in range(t):
        enc = CardEnc.atmost(lits=[b(v, i) for v in range(n)], bound=k[i], top_id=top, encoding=EncType.totalizer)
        top = max(top, enc.nv)
        cl += enc.clauses
    for u, v in edges:
        for i, j in M.edges():
            cl.append([-b(u, i), -b(v, j)])
            cl.append([-b(u, j), -b(v, i)])
    with Cadical153(bootstrap_with=cl) as s:
        return not s.solve()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("lo", type=int)
    ap.add_argument("hi", type=int)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--budget", type=float, default=900)
    ap.add_argument("--skip", default="", help="comma-separated base graph names to skip (substring match)")
    ap.add_argument("--below", type=int, default=0, help="only look for certificates with at most this many edges")
    a = ap.parse_args()
    Z = zoo()
    known_F = {3: 2, 4: 5, 5: 7, 6: 8, 7: 11, 8: 11, 9: 16, 10: 18, 11: 23, 12: 23}
    out_path = os.path.join(HERE, f"blowtop_{a.lo}_{a.hi}{'_below' + str(a.below) if a.below else ''}.json")
    results = json.load(open(out_path)) if os.path.exists(out_path) else {}
    with ProcessPoolExecutor(max_workers=a.workers, initializer=_watch_parent) as ex:
        for n in range(a.lo, a.hi + 1):
            t0 = time.perf_counter()
            N = 2 * n - 1
            futs = {}
            for mname, M in Z.items():
                if any(sk and sk in mname for sk in a.skip.split(",")):
                    continue
                for k in weight_vectors(M, N):
                    if max_weight_independent(M, k) >= n:
                        continue                                  # F would have an independent n-set: never a witness
                    e_start = a.below if a.below else min(n * (n - 1) // 2, 3 * n)
                    futs[ex.submit(_job, (n, mname, [tuple(e) for e in M.edges()], M.number_of_nodes(), k, e_start, a.budget))] = (mname, k)
            per_base = {}
            for fut in as_completed(futs):
                r = fut.result()
                cur = per_base.get(r["M"])
                if r["best_e"] is not None and (cur is None or r["best_e"] < cur["best_e"]):
                    per_base[r["M"]] = r
            line = []
            for mname in Z:
                if mname in per_base:
                    r = per_base[mname]
                    assert verify(n, Z[mname], r["k"], r["edges"]), f"independent check failed for {mname}"
                    line.append(f"{mname}: {r['best_e'] - 1}{'' if r['status'] == 'minimal' else '?'}")
            best = min(per_base.values(), key=lambda r: r["best_e"]) if per_base else None
            tag = f"   (F(n) = {known_F[n]})" if n in known_F else ""
            print(f"n={n:>2}: best F(n) <= {best['best_e'] - 1 if best else '-'} via {best['M'] if best else '-'}{tag}   |  " + "   ".join(line)
                  + f"   [{time.perf_counter() - t0:.0f}s]")
            if best:
                results[str(n)] = dict(bound=best["best_e"] - 1, base=best["M"], parts=list(best["k"]), H_edges=best["edges"],
                                       per_base={m: r["best_e"] - 1 for m, r in per_base.items()})
                json.dump(results, open(out_path, "w"), indent=1)
