"""Independent check of the certificates produced by c5bound.py. No SAT solver is used for the main check.

For each n the certificate is (parts k, graph H). Claim: H is connected on n vertices and is NOT a subgraph of
the complement of F = C5[k], a triangle-free graph on 2n-1 vertices. Then R(K3, H) > 2n-1, H is not K3-good,
and F(n) <= e(H) - 1.

Checks performed here:
    1. H has n vertices, is connected, and has bound + 1 edges; sum(k) = 2n - 1.
    2. F is built explicitly and is triangle-free (brute force over all triples).
    3. H is not a subgraph of the complement of F. The complement is a cycle of five cliques (bags) with
       consecutive bags completely joined, so an embedding exists iff the vertices of H can be assigned to bags,
       at most k_i to bag i, with no edge of H between non-consecutive bags. (An embedding gives such an
       assignment; conversely any such assignment is realised by an arbitrary injection inside each bag.)
       All assignments are enumerated by depth-first search in BFS order of H. Every vertex after the first has
       an already-placed neighbour, so it has at most three admissible bags. Plain Python, no solver.
    4. For n <= 9 the definition itself is also checked on the explicit F: an embedding CSP refuted by CaDiCaL
       and networkx VF2 (rmgood.check_witness_m). For larger n that CSP is pigeonhole-hard and is skipped.

c5bound.py lists parts in the cyclic order of the COMPLEMENT. In F itself bags i and j are joined iff they are
not consecutive in that order, i.e. iff (i - j) mod 5 is 2 or 3.

    python c5verify.py c5bound_4_10_slack0.json c5bound_11_14_slack0.json
"""
import itertools, json, sys
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import networkx as nx


def blowup_edges(k):
    bags, nxt = [], 0
    for size in k:
        bags.append(list(range(nxt, nxt + size)))
        nxt += size
    edges = []
    for i, j in itertools.combinations(range(5), 2):
        if (i - j) % 5 in (2, 3):
            edges += [(a, b) for a in bags[i] for b in bags[j]]
    return edges, nxt


def triangle_free(edges, N):
    adj = [set() for _ in range(N)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return not any(b in adj[a] and c in adj[a] and c in adj[b] for a, b, c in itertools.combinations(range(N), 3))


def count_placements(H, k, stop_at=1):
    """Number of bag assignments (up to stop_at) with capacities k and no edge between non-consecutive bags."""
    order = list(nx.bfs_tree(H, max(H.degree, key=lambda t: t[1])[0]))
    pos = {v: i for i, v in enumerate(order)}
    back = [[pos[w] for w in H[v] if pos[w] < i] for i, v in enumerate(order)]
    bag, load, found, nodes = [0] * len(order), [0] * 5, [0], [0]

    def rec(i):
        if i == len(order):
            found[0] += 1
            return found[0] >= stop_at
        for b in range(5):
            if load[b] >= k[b]:
                continue
            if any((b - bag[j]) % 5 in (2, 3) for j in back[i]):
                continue
            nodes[0] += 1
            bag[i] = b
            load[b] += 1
            if rec(i + 1):
                return True
            load[b] -= 1
        return False

    rec(0)
    return found[0], nodes[0]


if __name__ == "__main__":
    for path in sys.argv[1:]:
        data = json.load(open(path))
        for n_str, rec in sorted(data.items(), key=lambda t: int(t[0])):
            n, k = int(n_str), tuple(rec["parts"])
            H = nx.Graph()
            H.add_nodes_from(range(n))
            H.add_edges_from(tuple(e) for e in rec["H_edges"])
            F, N = blowup_edges(k)
            shape = N == 2 * n - 1 and H.number_of_nodes() == n and nx.is_connected(H) and H.number_of_edges() == rec["bound"] + 1
            placements, nodes = count_placements(H, k)
            ok = shape and triangle_free(F, N) and placements == 0
            extra = ""
            if n <= 9:
                from rmgood import check_witness_m
                definition = check_witness_m(H, F, N, 3, vf2_upto=17)
                ok = ok and definition
                extra = f", definition-level check {'ok' if definition else 'FAILED'}"
            # sanity of the checker itself: deleting any one edge of H must make a placement possible
            # (true whenever H is an edge-minimal certificate; reported, not required)
            minimal = True
            for d in list(H.edges()):
                H2 = H.copy()
                H2.remove_edge(*d)
                if nx.is_connected(H2) and count_placements(H2, k)[0] == 0:
                    minimal = False
            print(f"n={n:>2}: F(n) <= {rec['bound']:>3}  H {H.number_of_edges()} edges deg {sorted((d for _, d in H.degree()), reverse=True)}"
                  f"  parts {k}  search nodes {nodes}{extra}  edge-minimal: {minimal}  {'VERIFIED' if ok else 'FAILED'}")
