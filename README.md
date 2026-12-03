# Erdős Problem #1182: improved bounds on F(n), and an independent check of the small values

[Problem page](https://www.erdosproblems.com/1182). A connected graph G on n vertices has R(K3, G) ≥ 2n − 1; call G
*good* if equality holds. F(n) is the largest q such that every connected graph with n vertices and at most q edges
is good. The page records (17n + 1)/15 ≤ F(n) ≤ 84n.

**Status: unrefereed.** Read everything here as claims to be checked. Corrections are welcome.

**Correction (4 Dec 2026).** The first versions of this note proved claim 1 using Lemma 1.4 of Burr–Erdős–Faudree–
Rousseau–Schelp (1980), which is **false as stated**: two triangles joined by an edge is a counterexample. Claim 1
still holds. [Version 2 of the preprint](preprint/Kataria_Erdos1182_preprint.pdf) adds a pendant-triangle lemma and
the missing hypothesis, which also repairs the 1980 proof. Claim 2 is unaffected. Details are in the preprint's
"Changes in version 2". `note/note.pdf` and `BOUNDS.md` are the superseded September versions.

**AI disclosure.** The arguments, code, computations and text were produced with Claude (Anthropic) under human
direction. The human author has read and re-run them, and takes responsibility for posting them, but no specialist
has checked them.

## Claims

1. **F(n) ≥ n + ⌊(n − 1)/6⌋ for n ≥ 4.** Sidorenko's theorem R(K3, H) ≤ 2e(H) + 1 inserted into the 1980 reduction
   of Burr, Erdős, Faudree, Rousseau and Schelp, after repairing a gap in that reduction (pendant triangles; see the
   correction above). Constant 17/15 → 7/6.
2. **F(n) ≤ 11n/2 for all large n, and F(n) ≤ 5.03n.** First-moment count of the embeddings of a random regular graph
   into the complement of the balanced blow-up of C5; the exponent is negative, certified by a small branch and bound
   that is replayed in 100-digit exact arithmetic. Brandt (1996) proved 84n, announced 11.75n without proof, and
   expected less than 6n.
3. **Exact values.** Brandt, Brinkmann and Harmuth (EJC 5, 1998, #R7, Table 2) already give F(n) and f(n) for n ≤ 12;
   the problem page lists them only to n = 6 and neither sequence is in the OEIS. An independent SAT-based
   classification reproduces their tables through n = 9, including the number of good graphs
   (1, 5, 18, 98, 772, 9 024, 242 773 for n = 3, …, 9).
4. **Small n.** Blow-ups of C5, of the 11-vertex Andrásfai graph and of C13(1,5) reproduce the exact F(n) for every
   n = 4, …, 12. Past the table: F(13) ≤ 24 (improving Brandt's F(13) ≤ 25; best possible among C5 blow-ups on 25 vertices with all parts ≤ 6), F(14) ≤ 29, F(15) ≤ 33,
   F(16) ≤ 39, F(17) ≤ 43, F(18) ≤ 44.

Proofs of 1 and 2: [`preprint/Kataria_Erdos1182_preprint.pdf`](preprint/Kataria_Erdos1182_preprint.pdf) (version 2).
Independent checks are in [`checks/`](checks/).

## Reproduce

```bash
pip install python-sat networkx numpy scipy
cd code
python certify_exact.py 11 0.401 0.05           # the certificate behind F(n) <= 11n/2, exact arithmetic, 30 s
python certify_exact.py 10 0.4001 0.0005 0.03   # the certificate behind F(n) <= 5.03n, about 9 min
python fm2.py                                   # first-moment exponents for other base graphs (C5 is far the best)
python r3good.py 3 4 5 6 7                      # SAT classification, reference implementation
python goodpar.py 3 9 --workers 10              # all 261,080 connected graphs of order 9 (needs graph9c.g6)
python c5top.py 8 13 --workers 3 --budget 3600  # sparsest graphs with no placement in the C5 bags
python c5verify.py ../results/c5top_13_proven.json ../results/c5best_14_20.json   # SAT-free check of those certificates
```

`graph8c.g6` and `graph9c.g6` are Brendan McKay's lists of connected graphs
(<https://users.cecs.anu.edu.au/~bdm/data/graphs.html>) and are not included. Scripts read and write data files in
their own directory, so copy the JSON files from `results/` next to the scripts if you want to reuse them.

## Layout

- `note/` the write-up; `BOUNDS.md` the same material with more commentary.
- `code/` everything that produced the numbers. `r3good.py`, `rmgood.py` are the slow reference oracle;
  `fastemb.py`, `goodfast.py`, `goodpar.py` the fast and parallel versions; `c5*.py`, `blowtop.py` the blow-up
  bounds; `fm2.py`, `certify.py`, `certify_exact.py` the first-moment bound.
- `results/` JSON output: per-graph verdicts, maximal good graphs, witnesses, certificates.
- `logs/` run logs.
