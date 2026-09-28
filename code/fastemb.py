"""Bitset embedding search: drop-in replacement for r3good.embeddings / witness_works.

Host graphs are lists of Python-int bitmasks (adj[c] = neighbours of c). H is compiled once into a
static vertex order (max degree first, then most already-placed neighbours, ties by degree) so every
vertex after the first is placed inside the intersection of its placed neighbours' masks.
Profiling showed the SAT solver takes ~0 s and the pure-Python set-based search takes all of it.
"""
import networkx as nx


class Pattern:
    def __init__(self, H):
        nodes = list(H.nodes())
        deg = dict(H.degree())
        order = [max(nodes, key=lambda v: deg[v])]
        placed = set(order)
        while len(order) < len(nodes):
            best = max((v for v in nodes if v not in placed),
                       key=lambda v: (sum(1 for w in H[v] if w in placed), deg[v]))
            order.append(best)
            placed.add(best)
        pos = {v: i for i, v in enumerate(order)}
        self.order = order
        self.n = len(order)
        self.back = [[pos[w] for w in H[v] if pos[w] < i] for i, v in enumerate(order)]
        self.deg = [deg[v] for v in order]
        self.edges = [(pos[u], pos[v]) for u, v in H.edges()]          # in position space
        assert all(self.back[i] for i in range(1, self.n)), "H must be connected"

    def find(self, adj, N, limit):
        """Up to `limit` injective maps (as lists indexed by position) with edges of H -> edges of host."""
        n, back, degH = self.n, self.back, self.deg
        hostdeg = [bin(a).count("1") for a in adj]
        ok0 = 0
        for c in range(N):
            if hostdeg[c] >= degH[0]:
                ok0 |= 1 << c
        degmask = {}
        for d in set(degH):
            mk = 0
            for c in range(N):
                if hostdeg[c] >= d:
                    mk |= 1 << c
            degmask[d] = mk
        res, img = [], [0] * n

        def rec(i, used):
            if i == n:
                res.append(img[:])
                return len(res) >= limit
            bp = back[i]
            cand = adj[img[bp[0]]]
            for j in bp[1:]:
                cand &= adj[img[j]]
            cand &= ~used & degmask[degH[i]]
            while cand:
                low = cand & -cand
                img[i] = low.bit_length() - 1
                if rec(i + 1, used | low):
                    return True
                cand ^= low
            return False

        cand = ok0
        while cand:
            low = cand & -cand
            img[0] = low.bit_length() - 1
            if rec(1, low):
                break
            cand ^= low
        return res


def find_diverse(P, adj, N, per_branch=1, depth=2, limit=10**9):
    """Embeddings spread over the search tree: at most `per_branch` per choice of the first `depth` images.
    Plain DFS enumeration returns hundreds of maps that differ only in their last few images, which makes
    nearly identical clauses; spreading them makes each lazy clause cut a different part of the space."""
    n, back, degH = P.n, P.back, P.deg
    hostdeg = [bin(a).count("1") for a in adj]
    degmask = {}
    for d in set(degH):
        mk = 0
        for c in range(N):
            if hostdeg[c] >= d:
                mk |= 1 << c
        degmask[d] = mk
    res, img = [], [0] * n
    quota = [0]

    def rec(i, used):
        if i == n:
            res.append(img[:])
            quota[0] -= 1
            return quota[0] <= 0
        bp = back[i]
        cand = adj[img[bp[0]]]
        for j in bp[1:]:
            cand &= adj[img[j]]
        cand &= ~used & degmask[degH[i]]
        while cand:
            low = cand & -cand
            img[i] = low.bit_length() - 1
            if i == depth - 1:
                quota[0] = per_branch
                rec(i + 1, used | low)
                if len(res) >= limit:
                    return True
            elif rec(i + 1, used | low):
                return True
            cand ^= low
        return False

    cand = degmask[degH[0]]
    while cand:
        low = cand & -cand
        img[0] = low.bit_length() - 1
        if depth == 1:
            quota[0] = per_branch
            rec(1, low)
        elif rec(1, low) and len(res) >= limit:
            break
        if len(res) >= limit:
            break
        cand ^= low
    return res


def complement_masks(F, N):
    full = (1 << N) - 1
    adj = [full & ~(1 << c) for c in range(N)]
    for a, b in F:
        adj[a] &= ~(1 << b)
        adj[b] &= ~(1 << a)
    return adj


def graph_masks(G):
    n = G.number_of_nodes()
    idx = {v: i for i, v in enumerate(G.nodes())}
    adj = [0] * n
    for u, v in G.edges():
        adj[idx[u]] |= 1 << idx[v]
        adj[idx[v]] |= 1 << idx[u]
    return adj
