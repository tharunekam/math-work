# The fixed ten-plane board is impossible before choosing a pivot

For the named six-full ten-plane board with mixed heavy choices 734, 374, 448 and 1140, **the nonpivot constraints alone rule out every one of its 40 light-omission assignments**. It is sufficient to cover the open maximum-light incidences at maxima 351 and 1401. No pivot is selected, no candidate pivot list is read, and no radial restriction is imposed. This exclusion concerns this particular unpointed board within the (13,0,21,5) six-full setup.

| Certified finite set | Count |
| --- | ---: |
| Light-omission patterns | 40 |
| Possible new heavies per pattern | 347 to 352 |
| Single-maximum quadrangles across the patterns | 142,045 |
| Patterns excluded using only the six spokes at 351, under the light-secant test | 31 |
| Additional patterns excluded using also the five spokes at 1401 | 9 |
| Nodes for the same two maxima in every pattern, direct secant-intersection replay | 38,143 |
| Candidate attempts in that uniform replay | 905,679 |

The other three maxima and their prescribed adjacencies enter as compulsory facts. The search never selects the new planes at those other maxima. The requirement of at most four omitted heavy pairs and the light-pair incidence charge u still apply. The term “before choosing a pivot” refers to the point and its radial constraints; the general incidence identities of the weight-twelve-pivot model supply the nonpivot host and adjacency counts.

## Why a crossing sometimes forces a unique four-mark host

Let a,b be two chosen heavy marks and let h,l be a compulsory maximum-light pair. Their ordinary secant points are the two projective rays of the sum and difference of any chosen lifts. If the two secants share an ordinary point and a,b are joined, then the two host planes coincide, since the shared ordinary point belongs to a unique host. Hence its four short marks must be precisely a,b,h,l.

The true two-maximum planes on the board contain at most one heavy. Consequently a true h,l,a,b plane, if possible, occurs in the complete flat-first catalogue of new single-maximum quadrangles. If two different compulsory maximum-light pairs impose different four-mark planes on the same heavy pair, that heavy pair must be omitted. It must also be omitted if its unique required plane is absent from the catalogue, or if that plane cannot coexist with the quadrangles already selected. When no compulsory light secant crosses, the new test imposes no restriction. The number of definitely omitted, distinct heavy pairs is added to the light-pair charge on the selected single-maximum planes; a sum exceeding four is impossible. The remainder of the cover and cap checks is described in [the pointed replay](POINTED-REPLAY.md).

Two independent computations of the crossings give the finite result. One takes each ordinary point of the heavy secant and a maximum and reconstructs possible light endpoints by ternary addition on that line. It searches first at 351 and then, when needed, at 351 and 1401. It yields 43,583 nodes and 1,092,110 candidate attempts across the selected contradictory subproblems. The second intersects the two physical ordinary-point lists for each heavy pair and compulsory maximum-light line directly, then exhausts the same two maxima at every root. Neither computation requires a crossing with a hypothetical maximum-heavy edge for this result.

## What changes when the pivot is dropped

At omission pattern zero, the earlier conservative single-maximum tests with no pivot admit the partial cover

    3,351,806,1424
    351,479,808,1284
    9,139,314,351
    297,351,1016,1205

It covers all six open incidences at 351. The compulsory-light crossing test excludes every such cover in this pattern. This illustrates which additional nonpivot fact closes the enlarged search; the displayed partial cover does not satisfy all model constraints.

Run `node verify-ten-plane-board.mjs unpointed` to replay the uniform two-maximum proof, or `node verify-ten-plane-board.mjs unpointed-cores` to replay the 31 one-maximum and nine two-maximum obstructions. Both modes compare every domain size, search-node count and candidate-attempt count to the local receipt. The original positive rays and ten planes are literal inputs. The 40 masks are regenerated from compulsory edge incidences and compared with the complete adjacent omission list. The results leave other ten-plane boards and the full histogram open.
