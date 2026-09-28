# Two improved bounds for F(n) in Erdős Problem #1182

Written 20 Sep 2026. **Unrefereed.** Both arguments are short; read them as a referee would before repeating
either claim. Produced with Claude (Anthropic); see the AI disclosure in the README.

F(n) is the largest q such that every connected graph G with n vertices and at most q edges has
R(K3, G) = 2n − 1 ("G is K3-good"). The problem page records

    (17n + 1)/15  ≤  F(n)  ≤  84n     (Burr–Erdős–Faudree–Rousseau–Schelp 1980; Brandt 1996)

and Brandt's expectation 2n < F(n) < 6n for large n. According to the LaTeX reconstruction of Brandt's paper
linked from the forum thread (I have not seen the original), 84n is the only bound he proves; he adds that "a
different approach and a more refined analysis which is not presented here" gives 11.75n, which is the 12n
quoted without proof by Brandt–Brinkmann–Harmuth 1998.

**Results.**

- **Theorem L.** For every n ≥ 4, F(n) ≥ n + ⌊(n − 1)/6⌋. This is never below the 1980 bound n + ⌊(2n + 1)/15⌋, is
  strictly above it for n = 13, 14, 19–21, 25–29 and every n ≥ 31, and moves the constant from 17/15 = 1.133 to
  7/6 = 1.167.
- **Theorem U.** For all sufficiently large n, F(n) ≤ 11n/2. With a slightly irregular random graph, F(n) ≤ 5.03n.
  This proves the upper half of Brandt's expectation (F(n) < 6n).

So the known window for lim F(n)/n, if the limit exists, shrinks from [1.133, 84] to [1.167, 5.03].
Both are improvements of constants. Neither changes the order of magnitude, which was already known to be linear.

---

## Theorem L: inserting Sidorenko's theorem into the 1980 argument

**Tools.** From BEFRS 1980, with K_p → (K3, H) meaning "every red/blue colouring of K_p has a red triangle or a
blue H":

1. (Lemma 1.3) If G has order n' and H is obtained from G by deleting a vertex of degree one, or by replacing a
   suspended path of length three by one of length two, then K_p → (K3, H) implies K_p → (K3, G). BEFRS state it
   for p = 2n' − 1 and use it, as here, for the fixed larger p = 2n − 1 ≥ 2n' − 1; their proof only needs at least n'
   vertices outside a blue copy of H, which holds for every p ≥ 2n' − 1.
2. (Lemma 1.4) A connected graph with ℓ vertices and ℓ + k edges, k ≥ 1, with no vertex of degree one and no
   suspended path of length three, has ℓ ≤ 5k. For k = 0 it is a triangle.
3. (Sidorenko 1993; Goddard–Kleitman 1994) R(K3, H) ≤ 2 e(H) + 1 for every graph H without isolated vertices.
   BEFRS only had R(K3, H) ≤ |H| + 2 e(H).

**Proof.** Let G be connected with n ≥ 4 vertices and n + k edges, k ≤ (n − 1)/6, and suppose
K_{2n−1} ↛ (K3, G). Trees are good (Chvátal), so k ≥ 0. Apply tool 1 repeatedly. Each step removes one vertex and one
edge and keeps the graph connected, so we reach a connected H with ℓ vertices and ℓ + k edges, no vertex of degree
one, no suspended path of length three, and K_{2n−1} ↛ (K3, H). If k = 0 then H is a triangle and
R(K3, K3) = 6 ≤ 2n − 1, a contradiction. If k ≥ 1 then ℓ ≤ 5k, so e(H) ≤ 6k and by tool 3

    R(K3, H) ≤ 12k + 1 ≤ 2(n − 1) + 1 = 2n − 1,

again a contradiction. Hence G is K3-good. ∎

**Why it stops at 7/6.** The extremal cores are subdivisions of cubic multigraphs (ℓ = 5k, e = 6k), and for those
2e + 1 = 2.4ℓ + 1. BEFRS's other tool, deleting a vertex of degree two, needs 2n − 1 ≥ 3ℓ − 2, which fails exactly
in that range. Going beyond 7n/6 this way needs a bound R(K3, H) < 2.4 |H| for subdivided cubic graphs; if they are
all K3-good the same argument gives 6n/5 and no more.

**Consistency.** n + ⌊(n − 1)/6⌋ = 8, 9, 10, 11, 12, 13 for n = 7, …, 12, against the true values
11, 11, 16, 18, 23, 23.

---

## Theorem U: a first-moment count over bag assignments

**Setup.** Let F_n = C5[k] be the blow-up of the 5-cycle with part sizes k_0, …, k_4, each ⌊(2n − 1)/5⌋ or
⌈(2n − 1)/5⌉, summing to 2n − 1. It is triangle-free on 2n − 1 vertices. A graph H on n vertices is a subgraph of
the complement of F_n iff there is an *assignment* c: V(H) → Z_5 with |c⁻¹(i)| ≤ k_i and no edge of H between
classes i and i + 1 (the classes adjacent in C5). An embedding gives such an assignment, and conversely any such
assignment is realised by injecting each class into its part. So

    H connected, no assignment   ⟹   R(K3, H) > 2n − 1   ⟹   F(n) ≤ e(H) − 1.

**First moment.** Let H be a random d-regular multigraph from the configuration model (dn points, uniform
perfect matching). Fix an assignment with class sizes a_i = u_i n. Let m_ii be the number of edges inside class
i and m_ij the number between the non-adjacent classes i, j, so 2m_ii + Σ_j m_ij = d a_i. The number of perfect
matchings with these counts is

    Π_i (d a_i)!  /  ( Π_i 2^{m_ii} m_ii!  ·  Π_{i<j} m_ij! ),

out of (dn)! / (2^{dn/2} (dn/2)!). (Checked against Monte Carlo at n = 6 and 8: the expected number of valid
assignments from this formula and from sampled matchings agree to within sampling error.) With m = xn, Stirling
gives (1/n) ln P(no forbidden edge, type x) = d Σ u_i ln u_i + (d/2) ln d − Σ x_ii ln(2x_ii) − Σ x_ij ln x_ij + o(1).
There are at most e^{nH(u)} assignments with profile u, where H(u) = −Σ u_i ln u_i, and polynomially many profiles
and types. Therefore

    E[number of valid assignments]  ≤  poly(n) · exp( n · max_u Ψ_d(u) ),

    Ψ_d(u) = −(d − 1) H(u) + (d/2) ln d + T_d(u),
    T_d(u) = max { −Σ x_ii ln(2x_ii) − Σ_{i<j non-adjacent} x_ij ln x_ij  :  2x_ii + Σ_j x_ij = d u_i,  x ≥ 0 },

the maximum over u with Σ u_i = 1 and 0 ≤ u_i ≤ k_i/n ≤ 0.4 + 1/n. Two exact checks of Ψ: with no forbidden pairs
it is identically 0, and for "two classes, no edges between them" it reduces to the classical (1 − d/2) H(u).

**Certificate that Ψ_d < 0.** For any λ ∈ R^5, adding λ_i (d u_i − 2x_ii − Σ_j x_ij) = 0 to the objective and
maximising each x separately gives

    T_d(u) ≤ d Σ λ_i u_i + ½ Σ_i e^{−1−2λ_i} + Σ_{i<j non-adjacent} e^{−1−λ_i−λ_j}.

For fixed λ the resulting bound on Ψ_d is (d − 1) Σ u_i ln u_i plus an affine function of u, hence **convex**, so on
a region {l ≤ u ≤ r, Σu = 1} its maximum sits at a vertex, and the vertices are the points with all but one
coordinate at a bound. `certify.py` runs branch and bound with λ taken optimal for the centre of each region.
Any λ gives a valid bound, so nothing depends on how well the inner problem was solved; only exp and log are
evaluated. `certify_exact.py` replays the search with every accepted bound evaluated in 100-digit decimal
arithmetic (region bounds converted exactly, so vertices are enumerated exactly; ln and exp correctly rounded).
It accepts the same regions: 2,390 for d = 12 (worst bound −0.05138), 5,555 for d = 11 (worst bound −0.05008) and
74,710 for the 10-regular graph plus 0.03n random edges (worst bound −0.000500006).

| random graph | part-size cap | certified | regions | edges |
|---|---|---|---|---|
| 12-regular | u_i ≤ 0.401 | Ψ ≤ −0.05 everywhere | 2,390 | 6n |
| **11-regular** | u_i ≤ 0.401 | Ψ ≤ −0.05 everywhere | 5,555 | **5.5n** |
| 10-regular | u_i ≤ 0.4 | cannot be certified: max Ψ ≈ +0.003 | | |
| 10-regular plus 0.03n independent random edges | u_i ≤ 0.4001 | exponent ≤ −0.0005 | 74,710 | **5.03n** |
| 10-regular plus 0.025n independent random edges | u_i ≤ 0.4001 | exponent ≤ −0.0002 | 117,416 | 5.025n |

For the last two rows the extra edges contribute (1 − φ)^{εn} with φ ≥ 2 Σ u_i u_{i+1}, which on a region is at
most (1 − 2 Σ l_i l_{i+1})^{εn}; the two random graphs are independent, so the exponents add.

**Finishing.** For d = 11 and even n ≥ 1000 (so that k_i/n ≤ 0.401), E → 0, so a.a.s. the random multigraph has no
valid assignment. The configuration model is simple with probability bounded away from 0 and random d-regular
graphs are a.a.s. connected for d ≥ 3, so for large n some connected 11-regular simple graph on n vertices has no
assignment, and F(n) ≤ 11n/2 − 1. For odd n, take such a graph on n − 1 vertices (its capacities 0.4n + 1 are still
below 0.401(n − 1)) and hang one pendant vertex on it: any assignment of the larger graph restricts to the smaller
one, so F(n) ≤ 11(n − 1)/2. For the 5.03n version the union with εn random edges contains the connected regular
graph, and coinciding edges only lower the count. ∎

**Why C5, and where the method ends.** The same exponent for uniform blow-ups of the Andrásfai graphs on 8, 11, 14,
17 vertices, C7, Petersen, C13(1,5) and Clebsch is still positive at d = 16 (`fm2.py`), so C5 is far the best of
these, as BBH98's Problem 1 would suggest. For C5 the exponent changes sign at d ≈ 10.03; the uniform model G(n, cn)
changes sign at c ≈ 6.13, worse, as Jensen predicts. So about 5.02n is the end of this road: the first moment says
nothing about whether random 9- or 10-regular graphs have assignments.

**Sanity experiment.** Random d-regular graphs become unplaceable at d = 6–7 for n = 16–20 and d = 7–8 for
n = 24–28 (4 samples each), creeping up with n as the asymptotic threshold near 10 predicts.

---

## What a referee should check

1. Theorem L: that Lemma 1.3 of BEFRS really holds for p larger than 2n' − 1 (BEFRS use it that way themselves),
   and that the cited form of Sidorenko's theorem needs only "no isolated vertices".
2. Theorem U: the matching count; the uniformity of the o(1) terms (the feasible region is compact and Ψ is
   continuous, the certificate gives a uniform margin); the transfer from the configuration model to simple
   connected graphs; the odd-n patch.
3. Whether either bound is already in the literature. I searched the Ramsey-goodness papers I could reach and the
   2024 dynamic survey and found neither, but the lower bound in particular is a two-line observation that someone
   may have made in passing.

## Reproduce

```bash
python certify.py 12 0.401 0.05            # 3 s
python certify.py 11 0.401 0.05            # 7 s
python certify.py 10 0.4001 0.0005 0.03    # about 2.5 min
python certify_exact.py 11 0.401 0.05      # the same in exact decimal arithmetic, 30 s
python fm2.py                              # exponents for the other base graphs
```
