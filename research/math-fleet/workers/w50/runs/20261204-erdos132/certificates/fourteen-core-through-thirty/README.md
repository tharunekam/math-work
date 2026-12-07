# Fourteen-site cores with seven distances through thirty sites

Let A be a set of n distinct sites in the Euclidean plane, with 17 ≤ n ≤ 30. If some fourteen points of A determine at most seven positive distances, then at least two positive distances in A occur on at most n unordered pairs each.

The proof through n=28 is in the preceding checkpoints, most recently f8f77b3a830a38c9e4844d2cade3a00c14f9b0ae. The published fourteen-point classification of Amit and Claude, Theorem 22, leaves three triangular-grid and three polygon types. The following exact certificates complete all six alternatives at n=29 and 30.

| Marked core | Result with at most fourteen distances | Source |
| --- | --- | --- |
| E1, E2, F triangular-grid types | All 29/30-site extensions have at least two rare distances. Every 29-site extension has peak multiplicity ≥32. | 6f86268cc4f98861102e3542ecb3abde476c64fe |
| Regular 13-gon plus center | Maximum total size is 27; equality is attained by a regular 26-gon plus center. | 3cac63c42a9eb7a8c59acc72187bc372d7e28eba |
| Regular 14-gon | Maximum total size is 28; equality is attained by the regular 28-gon. | 61202b71116e751f3bd56f2fc0a0395175223deb |
| Regular 15-gon with one vertex deleted | Every extension has at most 21 sites. | 61202b71116e751f3bd56f2fc0a0395175223deb |

At n=29 a hypothetical counterexample has at most fourteen distinct distances by the elementary frequency budget. At n=30, a counterexample with fifteen distinct distances must have multiplicities 1 and fourteen copies of 31, since 435=1+14·31. Every length in each marked core has at least two witnesses there. Some endpoint of the singleton pair is consequently outside that core. Removing it produces a 29-site extension, still with the same fourteen-site core, at most fourteen distances, and peak multiplicity ≤31, contrary to every row of the table. Extra labels or collision assumptions are not imposed on the original configuration.

The 14/15 polygon outputs from the collaborating evidence branch were re-executed from the immutable, unmodified module bodies in a fresh V8 isolate. Full JSON SHA256 fd4695d027196bd33ac9d175bf15be4d496b90a914001f2468d23ea0650ffad7 matches its certificate. The other two generators were also re-executed as assembled before commit. All core data, programs, output and attribution are included on this worker. This package is conventional and computational proof of a sufficient condition. It has not been through a complete native Lean formalization, and the finite unrestricted first conjunct of Erdős 132 remains open.
