"""Independent check of the small-n certificates in note.tex (no code shared with the repo).
Claim per row: H (graph6) is connected, has n vertices and bound+1 edges, and has NO assignment
c: V(H) -> Z_5 with |c^-1(i)| <= k_i and no edge between classes i, i+1 (mod 5)."""
import sys, itertools

def g6decode(s):
    data = [ord(c) - 63 for c in s]
    n = data[0]; bits = []
    for v in data[1:]:
        bits += [(v >> (5 - j)) & 1 for j in range(6)]
    E, t = set(), 0
    for j in range(1, n):
        for i in range(j):
            if bits[t]: E.add((i, j))
            t += 1
    return n, E

def connected(n, E):
    adj = {v: set() for v in range(n)}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    seen, st = {0}, [0]
    while st:
        v = st.pop()
        for w in adj[v]:
            if w not in seen: seen.add(w); st.append(w)
    return len(seen) == n, adj

def has_assignment(n, adj, caps):
    # order vertices by BFS so each later vertex has a placed neighbour
    order, seen = [0], {0}
    for v in order:
        for w in sorted(adj[v]):
            if w not in seen: seen.add(w); order.append(w)
    c, load = {}, [0]*5
    nodes = [0]
    def rec(idx):
        nodes[0] += 1
        if idx == n: return True
        v = order[idx]
        for i in range(5):
            if load[i] >= caps[i]: continue
            if any(w in c and (c[w] - i) % 5 in (1, 4) for w in adj[v]): continue
            c[v] = i; load[i] += 1
            if rec(idx + 1): return True
            del c[v]; load[i] -= 1
        return False
    return rec(0), nodes[0]

rows = [  # n, bound, parts, graph6  (copied from note.tex appendix)
 (13, 24, (5,5,5,5,5), "LhG_WdADIQbCPP"),
 (14, 29, (5,6,6,5,5), "M?Ciah__[KpSkAz??"),
 (15, 33, (5,6,6,6,6), "N???GskWrhN?dUg`YC?"),
 (16, 39, (5,7,7,6,6), "OlSggUDOhAaDAD`AgOlAD"),
 (17, 43, (6,7,7,6,7), "P???W_dKaUigd_i@WNMPCscC"),
 (18, 44, (7,7,7,7,7), "QzKWWKB_Y@cBCBA@__WCB_ON?_W"),
]
ok_all = True
for n, bound, k, g in rows:
    m, E = g6decode(g)
    conn, adj = connected(m, E)
    asg, nodes = has_assignment(m, adj, k)
    ok = (m == n and len(E) == bound + 1 and sum(k) == 2*n - 1 and conn and not asg)
    ok_all &= ok
    print(f"n={n}: vertices={m} edges={len(E)} (need {bound+1}) sum(k)={sum(k)} connected={conn} "
          f"assignment_exists={asg} dfs_nodes={nodes} -> {'OK' if ok else 'FAIL'}")
print("ALL OK" if ok_all else "SOME FAILED")
