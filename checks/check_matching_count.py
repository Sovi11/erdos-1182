"""Exact check of the matching-count formula in Section 3.2 of note.tex (independent code).
Random d-regular multigraph on n vertices = uniform perfect matching of V x [d].
For each map c: V -> Z5 we count matchings with no pair between classes i, i+1 (mod 5) directly,
and compare with the formula sum_m prod(d a_i)! / (prod 2^m_ii m_ii! prod m_{i,i+2}!)."""
import itertools, math
from fractions import Fraction

def all_matchings(pts):
    if not pts: yield []; return
    a = pts[0]
    for j in range(1, len(pts)):
        rest = pts[1:j] + pts[j+1:]
        for m in all_matchings(rest): yield [(a, pts[j])] + m

def formula(a, d):
    # sum over m_ii, m_{i,i+2} >= 0 with 2 m_ii + m_{i,i+2} + m_{i-2,i} = d a_i
    tot = 0
    D = [d*x for x in a]
    for mc in itertools.product(*[range(D[i]+1) for i in range(5)]):  # mc[i] = m_{i,i+2}
        mii = []
        ok = True
        for i in range(5):
            r = D[i] - mc[i] - mc[(i-2) % 5]
            if r < 0 or r % 2: ok = False; break
            mii.append(r // 2)
        if not ok: continue
        num = math.prod(math.factorial(x) for x in D)
        den = math.prod(2**m * math.factorial(m) for m in mii) * math.prod(math.factorial(m) for m in mc)
        tot += Fraction(num, den)
    return tot

for n, d in [(4, 3), (4, 2), (6, 2)]:
    pts = [(v, s) for v in range(n) for s in range(d)]
    M = list(all_matchings(pts))
    total = (n*d - 1)
    maps = list(itertools.product(range(5), repeat=n))
    mism = 0; checked = 0
    # count, for each class-size profile, valid matchings for one representative map and compare
    seen = {}
    for c in maps:
        a = tuple(sum(1 for v in range(n) if c[v] == i) for i in range(5))
        if a in seen: continue
        good = sum(1 for m in M if all((c[p[0]] - c[q[0]]) % 5 not in (1, 4) for p, q in m))
        f = formula(a, d)
        seen[a] = (good, f); checked += 1
        if f != good: mism += 1
    print(f"n={n} d={d}: matchings={len(M)} profiles checked={checked} mismatches={mism}")
