# The 93-site equality catalogue

Exactly **14 labelled 42-point subsets** of the 93-site interval avoid four-term arithmetic progressions. Their decimal masks are listed in `six-ends93.json`. The prior numerical value belongs to the Cariboni table in [OEIS A003003](https://oeis.org/A003003).

The first or last 90-window either has 40 points or both have at most 39. In the first case, insert two of the three outside marks into each possibility in the complete 3,453-word catalogue at 41c39fdf1038fbe43b2553efb26be5ccde741035. Exactly 14 distinct words survive. In the second case, the two triples of omitted sites must each be full. Thus the remaining board has prescribed selected sites 0, 1, 2, 90, 91, 92.

Reflect to place the larger of the two outer 45-site populations on the left. Its size a lies from 20 through 24, since the middle three sites contribute at most three. Fix their three-bit mask m, of population j. The opposite population is 42−a−j and cannot exceed a. Three sites at the far right are prescribed, leaving exactly 39−a−j to be selected from the 22 near sites 48 through 69 and the 20 far sites 70 through 89. For a=20 only middle masks of population at least two can occur.

Every physical progression with an absent middle coordinate imposes no restriction. For other progressions, delete the already present middle/end coordinates and prohibit the simultaneous presence of all remaining sites. A required group confined to the selected left part rules out the word; a lone far mark with no required near marks is removed from its available mask. The remaining clauses and exact capacities are treated by the same search as the 90-site proof. The pure far four-site progressions are accounted for by the induced 23-site capacity applied to a mask whose last three bits are zero. The conditioned and full physical progression tests agree on 15,264 planted/mixed boards, of which 2,175 are free.

| Larger outer population | Pieces | Left/middle assignments | Near nodes | Far residuals |
|---:|---:|---:|---:|---:|
| 20 | 128 | 85,673,000 | 117,666,516 | 40,425 |
| 21 | 56 | 16,363,320 | 87,034,869 | 88,671 |
| 22 | 48 | 689,632 | 2,738,833 | 14,275 |
| 23 | 40 | 10,048 | 34,335 | 710 |
| 24 | 32 | 16 | 34 | 0 |

Every one of the 144,081 residual states closes by the deletion/capacity test. No physical candidate remains. Both complete traversals cover the same 102,736,016 assignments and 207,474,587 near nodes. Run `node six-ends93.cjs` to repeat the 304 saved rows, or append a single middle mask. Run `node verify-six-clauses.cjs` for the independent physical-clause comparisons. None of the 14 extremizers extends to 43 on 94. A separate direct 13,812-witness proof of the 94-site upper bound is archived at 055f343592da5fff49a53fa2da5f0516010f3618.

On 95 sites a 43-set cannot contain 40 points in any 90-window or 42 in any 93-window, by direct tests of 207,180 and 84 extensions. Therefore each terminal five-block must omit exactly one site of local index 1, 2, or 3. Writing these indices L and R from left to right within their respective blocks, L<R would exhibit a 40-point shifted 90-window. L=1 or R=3 would exhibit a 42-point 93-window. This leaves (2,1), (2,2), (3,1), (3,2), with the first and last exchanging under reflection. The 95-site full decision is separate from the complete 93-site classification.
