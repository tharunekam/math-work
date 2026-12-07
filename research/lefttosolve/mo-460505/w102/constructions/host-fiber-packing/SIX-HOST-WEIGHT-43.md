# Six-host five-space weight at most 43

Conditional regular ternary translation model (2187,3,27). Continue SIX-HOST-WEIGHT-45.md at cd0572dd90c392e3158f78be26f99b08f7b99f8b, with the same incidence, cap and host hypotheses. The conclusions here apply to every such translation geometry, without linear symmetry or a Bose specimen assumption. No registered root proof.

**Theorem.** If a five-dimensional vector subspace U contains six hosts, then W(U)<=43 (previously 45). This also applies to six-host concurrent configurations.

Use the preceding equations W=b+20, 2b<=67-n, y>=n+3b-67, where n is the short cap size in U, b is the number of crossing host lines and y counts those with two shorts. Suppose W>=44. Then b>=24, n<=19, and y>=n+5.

## Nonconcurrent six hosts

The previous normalization proves every nonconcurrent six-host section is represented by one of 90 double-graph branches: if four share a short choose one of the two outside hosts as the root, otherwise all groups have size at most two and the double-group profile forces (2,1,1,1). Five concurrent hosts and a sixth outside are impossible because the latter would require five distinct short intersections.

Extend the exhaustive cap completion through size 19. The JS implementation uses physical point labels, reversible forbidden counts and incremental free-secant endpoint degrees. The independent C++ implementation generates actual vector spans, uses 121-bit masks, chooses a minimum-slack deficient host, and accumulates free secant masks. Both return 90 branches, 1638 exact host-cap completions, and 4517226 cap sections:

    n    normalized sections   max elementary matching upper bound
    11          18              1
    12         648              5
    13       10692             11
    14       97524             14
    15      481356             17
    16     1210140             19
    17     1463832             22
    18      906228             22
    19      346788             23

The bound is min(number of eligible secant edges, floor(number of incident free vertices/2)). Only n=17 at bound 22 can meet y>=n+5. There are exactly 108 such sections. C++ Edmonds maximum cardinality matching gives matching number 16 in every one; a separate connected-component count on these same graphs gives the elementary upper bound 19 in all 108. Both suffice to exclude y>=22. Thus no nonconcurrent six-host section has W>=44.

Sources: JS full extension at a8b666fcd3ed2c6ac98f7f39f4694b0e8eca66e7 (blob b62bcbe29867b0ea69c01f8f21ae2747e50c337c); C++ independent full extension and exact matching at cf4af271adf119b582ef7860dd09d56b16b3818a (blob 6df115c667be986251cdc7eeac383c1776c34089; SHA256 6e8793aed56aba72fafdb7478cd9882058d9bfdb7cd039a62c1f3abe036b79a4). Both executed and their source bytes were read back. The component check is an additional local run, not a second independent graph generator for the matching step.

## Concurrent six hosts

If all six contain s, their remaining three shorts per host are distinct, so n>=19. The assumed W>=44 forces b=24 and n=19. Hence all shorts of U belong to the six hosts, and y=24. All 48 nonshort points outside the union of the six hosts would have to be covered by the free secant matching.

Choose any of the six as H and normalize s to e1 within its quadrangle. Every other host has one exterior short in each of three distinct quotient fibers: two in one fiber would be collinear with s. Thus there are exactly 15 exterior shorts, with each of the four fibers having at most five. The largest two sizes must both be at least four (otherwise the total is at most 5+3+3+3=14). Normalize the two largest fibers by a change of splitting and choose them as quotient basis as in SIX-HOST-WEIGHT-45.md. This gives exactly 1876 normalized first pairs with sizes 4,5. Enumerate all remaining fiber subsets with sizes adding to 15 and at most the second largest; impose all cross-fiber cap conditions.

For each cap, generate the 81 graphs over the two-dimensional quotient with direction e1. Keep those containing exactly three of the exterior shorts. Choose five with pairwise disjoint exterior point sets. Their 15 short points then partition the exterior cap. No normalization of these graphs is needed; all possible concurrent host rosters are covered. The union of the six host subspaces has exactly 73 projective points (19 shorts and 54 nonshorts).

For every roster form the free secant graph using actual projective pair lines. A matching of size 24 requires at least 24 edges and all 48 free points incident. Two independent cap-first implementations agree on the complete counts:
    normalized first pairs           1876
    residual cap pairs tested    84388984
    cap sections                  160080
    cap sections with roster        2802
    host rosters                    6264
    passing the matching prerequisites 0

The independent JS physical implementation directly counts incident free points: at most 46, even though some rosters have up to 45 edges. Its elementary matching upper bound histogram is 11:48,12:984,13:480,14:252,15:672,17:216,18:1188,19:1296,20:144,21:648,23:336. There are no 24-matchings. This contradicts W>=44 and proves W<=43 also in the concurrent case.

The physical JS verifier is at 7b975b16d88702f0607b829553bab42f3d8bc219 (blob 5b69e62d262cfa7b50cdf7063699b42e2eb027fe), executed and read back. The independent C++ verifier uses affine sumset masks and physical host bitmasks; its local executed blob is 4d55aaff6e3c54648cf106b3561bf376ee69d963, SHA256 d7d374671df8a80c7299561b7c61bd6d5e404f5074738c998adddaeee211ad5c. It also excludes all 6264 rosters before exact matching. An initial C++ compile error (ambiguous negate identifier) was corrected before the successful run. A preliminary quotient-only test at c5934dff52b2b1b176057ba40ceb17bdee4d6f17 leaves 73940 of 496640 omission patterns; the full cap-first obstruction supersedes that relaxation for W>=44.

No complete root proof, new Lean kernel acceptance, or upstream submission is asserted. The current signed search ranges are unchanged. The next mathematical question is whether six-host sections of weight 43 or lower can be excluded, and whether their section restrictions force a global contradiction.
