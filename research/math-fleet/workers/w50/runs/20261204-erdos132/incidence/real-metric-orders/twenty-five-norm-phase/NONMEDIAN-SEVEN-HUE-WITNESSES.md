# Seven true colours in five nonmedian tags

Assume the one-coset hypotheses of BRANCH-FORCED-FIVE-COLOURS.md. A marked pair uses every one of the five nonmedian first-order tags. If there are at least seven true hues, deleting surplus colours from their tag histogram leaves one of three multiplicity patterns up to rotation and reflection:

| True hues per tag | Witness tag set | Minimum count |
|---|---|---:|
| (3,1,1,1,1) | {0} | 3L |
| (2,2,1,1,1) | {0,1,3} | 5L |
| (2,1,2,1,1) | {0,2} | 4L |

Here L=n+1, the tag step is the common spacing of the triangle projections and the table uses an orientation placing a singly or doubly crowded tag in column zero as indicated. For the middle case the two doubled tags are adjacent; for the last they are nonadjacent. For each witness set sum the indicator on every projected pair, allowing an independent cyclic shift and orientation for each digit pair. The maximum contributions from T,T; T,R; R,R; T against one arbitrary point; R against one arbitrary point are respectively (3,4,6,1,2), (6,8,11,2,3), (4,6,8,2,2). The pinned shapes are precisely those from the earlier nonmedian argument, including both aligned and unaligned rhombi. nonmedian-seven-hue-tag-cuts.mjs computes these numbers plus all short-double and 120-degree-triple types. An arbitrary unmarked w-site digit may always be relaxed to w separate unknown single points.

If a bank contains a rhombus pair, the six-hue thin-colour test is valid under the hypothesis of exactly six colours at **any** raw mass W. Its failure forces a seventh true colour even when W≥7L. On a nonmedian bank each of the three capacities above can therefore be compared with its own demand. Failure for all three patterns is impossible.

At 37 extras the residual 19-digit shape has three rhombi, fourteen marked short triangles and two singletons. Every remaining assignment has a rhombus-pair bank where the six-hue bound fails and the single-coset hypothesis holds. For the first remaining assignment, that bank h=4 contains 23 TT, 10 TR, 3 RR and 8 T–point pairs. Its three capacities are 135,267,192, below 3L=171,5L=285,4L=228 respectively. The same three witness sets exclude all 68 provisional placements, including the symmetric assignments with h=1. This calculation uses the true nonmedian assignment; the opposite choice of global norm class already fails the earlier frame/tag checks.
