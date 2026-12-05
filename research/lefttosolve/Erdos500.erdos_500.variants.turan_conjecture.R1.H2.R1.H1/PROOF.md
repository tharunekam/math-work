# Restricted tetrahedron density

This is the registered H1 of the Erdős 500 reduction, attributed there to Razborov. It formalizes the induced-restricted theorem from [On 3-hypergraphs with forbidden 4-vertex configurations](https://doi.org/10.1137/090747476). The unrestricted tetrahedron conjecture is a separate problem.

Let H be the complementary triple system on n vertices. Every four-set now has one, two, or four edges. If p is the probability that three independent uniform vertices form an edge of H, the proposed finite bound, for n ≥ 6, is

```
4/9 ≤ p + 1239/(4n).
```

1. For an ordered sample of six vertices, use the integer score 72 times the slack in Razborov's four-term inequality. The first term is `8(9 E₀₁₂ − 4)(1 − E₀₃₄)`, where each E is an edge indicator. The type-one correction is three times its integer bilinear form. The type-two correction is three times the second form plus 36 times the product of the two antisymmetric coordinates. Values for the two extensions use the same ordered four roots.
2. Conditional on four fixed roots, the fifth and sixth independent uniform vertices give independent vectors of flag coordinates. Each expected bilinear correction equals a quadratic form on the conditional means. Both forms admit exact rational decompositions into positively weighted squares. The antisymmetric product contributes the square of its conditional mean. Therefore the expected correction is nonnegative.
3. For injective samples, reorder the six slots to minimize the 20-bit encoding of the induced system. Every admissible mask in that position is among 34 representatives. The refined checker first normalizes the ten high bits describing a five-vertex restriction. It tests 1,024 such restrictions, then tests 9,216 extensions of the nine remaining restrictions. The sum of the six-slot score over all 720 permutations is nonnegative at every representative. This proves nonnegativity after averaging on injective samples. The Python replay provides independent arithmetic diagnostics. The Lean finite declarations supply the mathematical certificate.
4. The score lies between −537 and 289 on every sample, including samples with repeated vertices. Six independent draws have collision probability at most 15/n. Replacing the injective average by the all-map average therefore loses at most 12,390/n in integer-score units.
5. Write d(v) for the probability that two further independent vertices complete an edge through v. The one-root term has expectation 72 times the mean of (d−4/9)(1−d). The identity (x−4/9)(1−x) = (5/9)(x−4/9) − (x−4/9)² bounds this by 40(p−4/9). Combining these estimates gives the displayed finite bound.
6. Every edge admits exactly six orderings, so p = 6|H|/n³ ≤ |H|/choose(n,3). Complementation converts the density lower bound into the required upper bound on G. For every positive ε, it suffices to take n ≥ 6 large enough that 1239/(4n) ≤ ε.

The recorded rational replay recovers all 34 final slacks. Table 3 of the published version prints −103/14404 for the first matrix term in row H12. Exact counting gives −103/1440, consistent with the author's preprint and the published final slack 203/4320. The flags F₁, F₂ and F₃ in the first coordinate group all belong to the first four-root type as in Figure 3. The differing superscripts printed in the formula on page 953 are inconsistent with that figure. The Lean score is defined from the flags and matrices directly.

A source milestone does not constitute a full kernel receipt. The per-module and stock-check receipts record the exact revision and declarations accepted by each run.

For a check of the finite error, partition 3t vertices into three equal classes. Take G to consist of rainbow triples and triples with two vertices in one class and the third in its cyclic successor. The four-set edge counts in the complement are 1, 2 and 4. With n = 3t its ordered edge probability is exactly 4/9 − 2/n + 2/n². The exact six-slot replay groups tuples by their equality pattern and vertex classes. At n = 6, 9, 30, 300 and 3000 it gives zero total score on injections, verifies nonnegative expected correction and recovers the conditional degree identity. The program and its integer counts are in certificates/balanced_host.py and certificates/balanced_host_receipt.json.
