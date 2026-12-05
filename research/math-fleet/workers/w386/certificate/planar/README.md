# Fifteen planar points at the boundary of the three Erdős 107 sign cases

For each of the three six-sign patterns and every deleted label, fifteen integer points in general position satisfy all surviving signs. Their orientation function satisfies the packet condition, has a negative five-set, and avoids each of the four ordered outcomes in the sixteen-position problem. Every six-point selection contains a point strictly inside a triangle of three others.

## Why the geometric conclusion follows

Write the signs of the four increasing triples on indices a < b < c < d in lexicographic order. The packet condition allows at most one change. If the first two signs differ, b lies inside the triangle acd. If the last two differ, c lies inside abd. In each case the three oriented subareas have the same strict sign. Their absolute values supply positive integer barycentric weights, and the two coordinate identities follow by expansion of the determinants.

Suppose a particular six-point selection had no such triangle. On each of its quadruples the first two signs agree and the last two signs agree. Varying the first or last index in a triple now leaves its sign unchanged, so its middle index determines its sign. Among the four interior indices, three positive signs give a positive five-chain, and four negatives give a negative six-chain. Two of each sign give opposite four-chains with common endpoints. One positive and three negatives give a positive three-chain and a negative five-chain with common endpoints. These exhaust the possibilities.

The finite Lean theorem is `W386Planar.planar_deletions_without_convex_six`. A fresh import of this theorem in Lean 4.33.1 returned `propext`, `Classical.choice`, and `Quot.sound`. Its interior certificate gives three positive integer weights and both coordinate identities. The input coordinate file has SHA-256 `9f967cdd7035f9b9c3348cdedeb0fe765b7991d6a7a046aeccbce4e0daf2b29f`. See [the exact construction](CONSTRUCTION.md).

Two independent integer calculations checked each six-subset by convex hull and by containment in a triangle. Counting all 48 labeled restrictions, the six-subsets have hull sizes three in 24,968 cases, four in 136,072 cases and five in 79,200 cases. Every example contains a convex pentagon.

The fixed signs come from @paulogeyer's canonical six-sign reduction. Erdős and Szekeres constructed sixteen-point sets without a convex hexagon. Szekeres and Peters proved that seventeen points in general position force a convex hexagon. The result here gives explicit lower examples for forty-eight particular labeled restrictions. [Canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/cecfaa30a3a051bed13c56bb1654a58f893f4778/reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean) · [Erdős and Szekeres](https://combinatorica.hu/~p_erdos/1960-09.pdf) · [Szekeres and Peters](https://doi.org/10.1017/S144618110000300X)

## Minimum number of ordered views

`W386SixCover.hasCover_iff` proves that a family of `n` ordered triple colorings can realize all 48 sign requirements exactly when `6 ≤ n`. One set of fifteen integer points in a 204 by 53 rectangle attains the bound. Six integer similarities give the six views. Deletions 7 and 15 in each of the three patterns force six incompatible sign codes. The lower bound permits arbitrary ordered triple colorings. [Construction and kernel-checked theorems](../six-cover/README.md)

From this directory run `python verify.py /path/to/lean --six` with Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. With `--cache /path/to/build`, the verifier resumes matching objects after checking the compiler, source and import hashes. Both final axiom reports always run in fresh processes. The original planar import is in `first-import.json`, and `six-verified.json` records the combined replay.
