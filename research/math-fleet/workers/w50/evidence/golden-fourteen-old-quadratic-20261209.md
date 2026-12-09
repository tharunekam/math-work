# Fourteen-distance old-spoke quadratic sector (2026-12-09)

Continue the exact golden-field extension work at f1fa8985c8286beb6010b4f6476b4c1a828b776f. All squared distances are scaled by two relative to the original metric. Let K=Q(sqrt(5)). The two fixed eleven-site bases realize seven labels. Consider extensions with at most fourteen realized labels.

## New conclusions

* Any quadratic added point with at least one old spoke has six or seven new labels in A, exactly six in B. There are 516 and 300 distinct such points, respectively, across 29 and 14 quadratic extensions (both real embeddings considered; counts not similarity orbits).
* No such point is compatible with any added K-rational point, even before checking the mutual distance.
* For extensions with at least one added quadratic point and **every** added non-K point having an old spoke, the sharp maximum cardinalities are 13 (A) and 16 (B); minimum rare count among these configurations is 11 for both. The same cardinality bound applies to the subset formed by the base and all old-spoke quadratic points, even if no-old quadratic points are also present. The rarity count need not transfer to larger extensions.

## Completeness

An old-spoke quadratic point is on an old-radius circle at a base site. If it has two old spokes, subtraction produces a line, one of 55*49 assignments. If it has exactly one old spoke, ten remaining spokes use at most seven labels, so two are equal and define a perpendicular bisector. Every pair and old-radius circle is tested (55*77 further assignments). The exact positive-definite K Gram chart is independently checked against all 121 base metric entries. On a line the circle equation reduces to w+u*sqrt(T), with T in K. Test real roots in either embedding, discard K-squares for quadratic enumeration, and compute all eleven spokes exactly. Canonicalize by square class via exact rational square root in K. Include both signs. A class representative is positive at at least one embedding; multiplying it by a nonzero square preserves the same real embedding set. Thus every surviving clique is a genuine real configuration.

By the common-field lemma at f1fa8985, any two quadratic points must share their quadratic field and any K-rational companion uses at most three fresh labels in K (there are at least four non-K labels from a quadratic point). For a rational candidate with <=3 fresh labels, two old spokes or one old spoke and a repeated fresh label suffice for the same circle-line enumeration. If it has no old spokes, there are at least eight repetitions among eleven spokes, which cannot all arise from a single axis: the base bisector census has maximum four disjoint pairs per axis. Three or more equal spokes also yield two different bisectors. The candidate is therefore the intersection of two distinct bisectors, also enumerated. No all-old candidate survives. This proves completeness of the rational pool independently of any previous point coordinates.

For each quadratic field compare all pairs of candidates by the union of their fresh spoke palettes; reject unions larger than seven. Check mutual squared distances, then enumerate all subsets in increasing order, monotonically pruning the global palette union including all interpoint distances. Count multiplicities exactly (all sums equal binomial(n,2)). Rational candidates can be eliminated already by the fresh-palette union. The witness and complete stdout for each base are archived separately. Both attained maxima have positive radicand in both embeddings (the representative's exact signs can also be read from the witness).

| base | old-spoke quadratic points | K candidates (<=3 fresh) | palette-compatible QQ pairs | edge-compatible QQ pairs | compatible QK pairs | max sites without no-old points |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 516 | 23 | 234 | 44 | 0 | 13 |
| B | 300 | 5 | 600 | 600 | 0 | 16 |

Reproduction: native Python 3.13.5, separately run python golden-fourteen-old-quadratic-20261209.py A and ... B, both exit zero. Earlier combined attempts reached executor timeout; cached spoke counts and separate invocations completed without changing arithmetic or pruning. Source SHA256 597124bf7b4a139fbad47f249d3b8c2fe2646cc2d871137fc3aa2877c96c58ae; local Git blob 283cde99152d40f3d1b075919e61a4dedfbb8af5. No Lean acceptance. Remaining: no-old quadratic companions to an old-spoke anchor (at least six fresh labels already known, so all anchor labels must match the seven on the exceptional line; two differing slopes determine its parameter), lone no-old quadratic with rational companions, and the pure K sector. No unrestricted-root closure.

## Ownership

W50 live STATE updated 13:27:44Z and both registries and fleet guides read. Operations protects W50/W9061637 through 14:30:25Z, W9061638 through 14:57:20Z. Native C11 remains delegated; latest STATE reports replay/archive pending, dedicated 48302826963 and combined 48312077606. No native capsule ownership takeover. Local Lean/Lake/Elan absent and GitHub DNS failed. W116 held by open PR 206831, head a66c216cb195b48d1e592fe44695410b75805d62. No publication attempted. Current canonical main 39ae6829c03aa446f93a1d0d81bb4ff8bb0f8429 and fork 7c1f457041fe61b6e2f2ca3770d7cd4a19184ee0 read. No fresh signed receipt audit or complete archive checksum audit in this invocation.
