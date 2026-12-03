# Correction for the erdosproblems.com proof claim (#1182)

To post yourself on https://www.erdosproblems.com/forum/thread/1182/proof-claims (a comment on your 29 Sep claim,
or an edit of its summary). Before posting, read the preprint's pendant-triangle lemma and the repaired core lemma (Section 2), and make
sure you can explain both. The last sentence below says you checked the repair, so only post once that's true.

---

**Correction to my proof claim (lower bound).** The summary says the [BEFRS80] reduction "leaves a core with at most
6k edges". That is false as stated. It relies on BEFRS Lemma 1.4 (a connected (ℓ, ℓ+k) graph with no vertex of
degree one and no suspended path of length three has ℓ ≤ 5k), which fails for two triangles joined by an edge
(ℓ = 6, k = 1). The same gap is in the 1980 proof.

The bound F(n) ≥ n + ⌊(n−1)/6⌋ still holds. Lemma 1.4 is true with the extra hypothesis "no pendant triangle" (no
triangle uab with deg a = deg b = 2). A pendant triangle can be removed: if G has order n' ≥ 4 and a pendant triangle
uab, p ≥ 2n'−1 and K_p → (K3, G − {a,b}), then K_p → (K3, G). With that step added to the reduction, the core has
at most 6k edges and Sidorenko's bound gives the result. Version 2 of the note has full proofs, and an exhaustive
check over graphs on at most 7 vertices finds no other exceptions:
https://github.com/Sovi11/erdos-1182/blob/main/preprint/Kataria_Erdos1182_preprint.pdf

The upper bound (11n/2, and 5.03n) is unchanged. Two smaller corrections: F(13) ≤ 24 is best possible only among C5
blow-ups on 25 vertices with all parts ≤ 6, and Brandt (1996) already had F(13) ≤ 25.

The error was found by an independent AI-assisted review of my note; I have checked the repair myself.
