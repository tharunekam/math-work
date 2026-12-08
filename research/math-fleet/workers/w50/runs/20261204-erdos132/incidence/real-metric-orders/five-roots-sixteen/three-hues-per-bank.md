# Each of the three fifth-root residue banks requires three abundant distances

Assume a characteristic-two specialization of the physical equal-length phase ring with phase residues in H=μ₅. In a putative one-rare configuration on any finite n≥5, take the joint next-grade partition of nineteen-projections.md. Each of its three norm banks must contain at least THREE distinct abundant physical distances. In particular its next grade supplies at least nine abundant distances. This is a size-independent restriction.

Write k₀,k₁,k₂ for the counts, in nondecreasing order. Scalar multiplication cycles the banks and Frobenius interchanges two, so the order can be chosen at will. The existing small-palette argument gives sum kᵢ≥7. One bank has degree five on digits, each occupied by at most two sites, which bounds its unordered edge mass at 5n. Since every one of its hues occurs strictly more than n times, kᵢ≤4.

For any tile write C for its occupied digits, T for its doubles, and s=|C|+|T|. At each double, a bank with ≤1 hue has at most one neighbor digit, since the leading projection must vanish. With ≤2 hues it has at most three neighbor digits (the common nonzero projection and the one zero direction) and at most two neighbor doubles by the planar diameter-observer lemma. These are necessary conditions in all possible valuation-depth cases. They are vacuous for an empty bank. The exact maxima of weighted edges in an unrestricted other bank under these local conditions are as follows. Ratios are maximized independently across every tile.

| Small banks imposed | Admissible labeled nonempty tiles | Maximum number of edges in the selected other bank divided by s |
|---|---:|---:|
| One with ≤1 hue | 339,201 | 3 |
| One with ≤2 hues | 7,376,757 | 17/5 |
| Two with ≤2 hues | 3,465,003 | 23/8 |

The last bank therefore cannot supply three abundant hues when the smallest count is ≤1; with total ≥7 this is impossible. If the smallest count is two, no other bank can supply four since 17/5<4. When two counts are two, the remaining bank cannot supply the required three since 23/8<3. This leaves (2,3,3).

For these eight physical colors to be abundant, the sum of the cross-edge counts must exceed 8n. Some tile consequently has s(s−1)/2−|T|>8s. With the two-hue bank fixed, exactly 13,460 labeled tiles meet this strict inequality and the small-bank bounds. Translations, H-scalings and four Frobenius powers partition them into 61 orbits. In each representative a doubled digit has ≥2 occupied neighbor digits in the two-hue bank. This excludes every unnormalized case, where that bound is one. In the normalized case, enumerate each of the three possible shared nonzero difference values for the two-hue bank. The three-hue bound in every bank forbids independent projections at either end of a pair of doubles. None of the 183 branches admits an assignment of axes. Thus (2,3,3) is impossible at any size.

Run `node three-hues-per-bank.mjs` to reproduce the complete maxima and enumerate the representatives. The common orientation constraints and the physical reduction are in nineteen-projections.md and README.md. This conventional proof establishes a necessary condition for counterexamples; the unrestricted Erdős theorem remains open.
