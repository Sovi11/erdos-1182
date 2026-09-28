"""Top-down version of c5bound.py: certificates first, minimality last.

For given n and part sizes k (sum 2n-1) it looks for a connected graph H on n vertices with at most e edges
that has no placement in the five cyclic bags, starting from a generous e and tightening:

    found H with e' edges  ->  F(n) <= e' - 1 is already a rigorous bound; continue with e' - 1
    UNSAT at level e       ->  no placement-free connected graph with <= e edges exists for THIS k: minimal

Every clause learned ("H has an edge among the far pairs of this placement", connectivity cuts) is valid at every
level, so the solver is reused. Part-size vectors are farmed out to worker processes.

    python c5top.py 13 16 --workers 4 --budget 1800
"""
import argparse, itertools, json, os, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import networkx as nx
from pysat.solvers import Glucose4
from pysat.card import ITotalizer
from c5bound import Placement, lex_clauses, capacity_vectors, verify_bad

HERE = os.path.dirname(os.path.abspath(__file__))


def tighten(n, k, e_start, floor, budget, perms=0):
    """Returns dict(k, best_e, edges, minimal, rounds, seconds). floor: stop once best_e - 1 < floor."""
    t0 = time.perf_counter()
    import random
    rng = random.Random(12345)
    pairs = list(itertools.combinations(range(n), 2))
    var = {p: t + 1 for t, p in enumerate(pairs)}
    y = lambda a, b: var[(a, b) if a < b else (b, a)]
    lex, top = lex_clauses(n, y, len(pairs))
    tot = ITotalizer(lits=[var[p] for p in pairs], ubound=e_start, top_id=top)
    P = Placement(n, k)
    s = Glucose4(bootstrap_with=lex + tot.cnf.clauses)
    for v in range(n):
        s.add_clause([y(v, w) for w in range(n) if w != v])
    best_e, best_edges, status, rounds, e = None, None, "budget", 0, e_start
    try:
        while e >= max(floor, n - 1):
            assume = [-tot.rhs[e]] if e < len(tot.rhs) else []
            s.conf_budget(200000)
            res = s.solve_limited(assumptions=assume, expect_interrupt=False)
            if res is None:                                   # conflict budget hit: check the clock, go on
                if time.perf_counter() - t0 > budget:
                    break
                continue
            if res is False:                                  # nothing with <= e edges for this k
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
            for place in places:
                s.add_clause([var[(a, b)] for a, b in pairs if (place[a] - place[b]) % 5 in (2, 3)])
                # Any relabelling of V(H) turns a capacity-respecting assignment into another one, so these
                # clauses are valid too and cost no inner solve. Nearby relabellings (a few transpositions)
                # keep them relevant to the graphs the outer solver is currently proposing.
                for _ in range(perms):
                    q = list(place)
                    for _ in range(rng.choice((1, 1, 2, 3))):
                        i, j = rng.sample(range(n), 2)
                        q[i], q[j] = q[j], q[i]
                    s.add_clause([var[(a, b)] for a, b in pairs if (q[a] - q[b]) % 5 in (2, 3)])
            if time.perf_counter() - t0 > budget:
                break
    finally:
        s.delete()
        tot.delete()
    if best_e is not None and best_e - 1 < max(floor, n - 1):
        status = "minimal"                                  # cannot go below a spanning tree
    return dict(k=k, best_e=best_e, edges=best_edges, status=status, rounds=rounds, seconds=time.perf_counter() - t0)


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


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("lo", type=int)
    ap.add_argument("hi", type=int)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--budget", type=float, default=1800, help="seconds per (n, part-size vector)")
    ap.add_argument("--slack", type=int, default=0)
    ap.add_argument("--perms", type=int, default=0, help="extra relabelled copies of every learned clause")
    ap.add_argument("--tag", default="")
    a = ap.parse_args()
    out_path = os.path.join(HERE, f"c5top_{a.lo}_{a.hi}{'_slack' + str(a.slack) if a.slack else ''}{a.tag}.json")
    results = json.load(open(out_path)) if os.path.exists(out_path) else {}
    with ProcessPoolExecutor(max_workers=a.workers, initializer=_watch_parent) as ex:
        for n in range(a.lo, a.hi + 1):
            t0 = time.perf_counter()
            vecs = capacity_vectors(n, a.slack)
            e_start = min(n * (n - 1) // 2, 3 * n)             # generous: certificates so far have < 2.2 n edges
            futs = {ex.submit(_job, (n, k, e_start, n - 1, a.budget, a.perms)): k for k in vecs}
            best = None
            for fut in as_completed(futs):
                r = fut.result()
                tag = {"minimal": "minimal for this k", "none": f"no certificate with <= {e_start} edges", "budget": "budget hit, not proven minimal"}[r["status"]]
                print(f"   n={n} k={tuple(r['k'])}: best {r['best_e']} edges  [{tag}]  {r['rounds']} rounds  {r['seconds']:.0f}s")
                if r["best_e"] is not None and (best is None or r["best_e"] < best["best_e"]):
                    best = r
            if best is None:
                print(f"n={n:>2}: no certificate found within budget")
                continue
            assert verify_bad(n, tuple(best["k"]), best["edges"]), "independent check failed"
            proven = all(f.result()["status"] != "budget" for f in futs)
            print(f"n={n:>2}: F(n) <= {best['best_e'] - 1}   parts {tuple(best['k'])}   "
                  f"{'= c5(n): every part-size vector searched to minimality' if proven else 'upper bound only (minimality not proven for every vector)'}"
                  f"   {time.perf_counter() - t0:.0f}s")
            results[str(n)] = dict(bound=best["best_e"] - 1, parts=list(best["k"]), H_edges=best["edges"], proven_minimal=proven,
                                   g6=nx.to_graph6_bytes(nx.Graph(best["edges"]), header=False).decode().strip())
            json.dump(results, open(out_path, "w"), indent=1)
