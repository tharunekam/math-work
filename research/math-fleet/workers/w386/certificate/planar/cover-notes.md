# Six ordered lists suffice and are necessary

The 48 labelled fifteen-point cases can be covered by six ordered views of one integer point set. The point set has coordinates

    (0,10) (4,0) (8,11) (11,53) (14,12) (16,1) (18,13) (20,2)
    (46,3) (54,4) (66,5) (164,6) (174,7) (186,8) (204,9)

For each matrix below, form (X,Y) = (Ax+By,Cx+Dy) and sort by increasing X. The six matrices are similarities, so the underlying convex subsets are preserved. Five maps preserve orientation and one reverses it.

| A | B | C | D | Positive-turn bit mask | Cases covered |
|--:|--:|--:|--:|--:|--:|
| 0 | −1 | 1 | 0 | 2920 | 8 |
| −3 | −11 | 11 | −3 | 1746 | 11 |
| 10 | −263 | 263 | 10 | 5480 | 11 |
| −2 | −1 | 1 | −2 | 6875 | 11 |
| −2 | −11 | 11 | −2 | 1382 | 11 |
| 2 | 11 | 11 | −2 | 3284 | 8 |

Bit i records the orientation of the increasing consecutive triple starting at i, with indices beginning at 0. The six sets of covered cases overlap. Their union comprises all 48 cases. The certificate checks all increasing quadruple packet conditions and the four prohibited chain outcomes directly. It exhibits an all-negative five-point cap for each list and independently checks all six-point convex hulls.

For the lower bound, consider the deletions 7 and 15 in each of H1, H2 and H3. Each pair of these six cases requires opposite signs at some common consecutive triple of the relabelled 15 points. For example, omitting 7 from H1 requires the turn at position 7 to be negative, while omitting 15 from H1 requires that turn to be positive. The report lists the conflicting turn for all 15 pairs. A single ordered sign list can cover at most one of these six cases. This argument allows arbitrary triple colorings and proves the minimum across all ordered point sets.

Run `python six-template.py` to regenerate the six matrices and ordered coordinates in `six-lists.json`. Run `python six-cover.py` to check their geometry, their 48 coverage assignments and the lower bound. Both use integer arithmetic. The construction applies high insertion, deletion of a different point and generic projection to an earlier separated-slope example. The original reduction’s hypotheses and the unrestricted hexagon threshold are discussed in `convex-notes.md`.

## Comparison with the original separated-slope catalog

The catalog in `construction/planar.py` keeps 29 terminal templates. Every generic projection order of each template is represented by an interval between pairwise tie slopes, including the two exterior intervals. All 29 have no convex six-subset. Among the projected lists with no positive five-chain, a negative five-chain and some compatible labelled deletion, there are 273 distinct turn words and 21 distinct coverage sets. Sixteen individual templates can cover all 48 labels if allowed several views. Seven views are necessary and sufficient within this particular catalog. The enumeration shows that every view covers at most one member of the seven cases (H3,15), (H3,10), (H3,7), (H3,1), (H2,15), (H2,10), (H1,7). A seven-view cover is recorded for one specific original template.

Run `python catalog-cover.py` to regenerate the catalog and the seven-view certificate. `python compact-cover.py` independently realizes this earlier seven-view construction from a single point set of integer height 436. The six-view theorem above uses a further deletion after insertion.
