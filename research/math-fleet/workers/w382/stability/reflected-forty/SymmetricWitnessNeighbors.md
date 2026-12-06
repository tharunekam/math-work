# Two nearest 40-point neighbors and an overlap bound on [1,90]

Let W be the reflection-invariant 40-point set specified in the accompanying JSON. Every 41-point set on [1,90] avoiding nonconstant four-term arithmetic progressions must intersect W in **13 to 29 points**, inclusive. Exactly two other progression-free 40-point sets have intersection 32 with W. No other 40-point set has larger intersection, and none has intersection 30 or 31. This is a conditional restriction on a possible 41-point set. The global upper bound remains open.

The two nearest sets are exchanged by x ↦ 91−x. Obtain the first from W by deleting 6,16,19,35,50,62,67,76 and inserting 12,14,23,31,42,52,70,74. Direct checking against all 1,305 progressions verifies both sets. Each contains twelve complete reflection pairs. Since every member of the previous 2,394-set catalogue meets W in at most 27 points (previous hourly reflection classification), both are outside that catalogue.

## Search from the witness

Delete exactly r points of W, then test every possible r- or (r+1)-point insertion in its complement. An outside point is eligible for insertion exactly when every incident progression with three witness members has a deleted member. Fix the first r−2 deletions; the remaining blockers for each outside point are triples. The singleton hitters are their intersection. For two hitters, one hits the first triple, and the second must hit every triple missed by the first. Inclusion–exclusion corrects the contribution of two singleton hitters. Summing these contributions gives the exact number of eligible points per final deletion pair; at every qualifying pair the program independently reconstructs the eligible list. Incremental checks of every progression with at least two outside members then enumerate all completions. For r=1, direct physical checks suffice. At r=0 maximality follows from the r=1 checks.

| Deleted | Masks with at least r eligible points | 40-point completions | 41-point completions |
|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 |
| 2 | 0 | 0 | 0 |
| 3 | 0 | 0 | 0 |
| 4 | 4 | 0 | 0 |
| 5 | 22 | 0 | 0 |
| 6 | 217 | 0 | 0 |
| 7 | 2,326 | 0 | 0 |
| 8 | 24,975 | 2 | 0 |
| 9 | 260,718 | 0 | 0 |
| 10 | 2,541,216 | 0 | 0 |

The ten-deletion search covered all 847,660,528 masks in four disjoint ranges of the smallest deleted index. Of these, 503,027 had at least eleven eligible insertions. The final completion search made 11,075,146 calls. Zero 40- or 41-point completions survived.

## Search from the complement

The parent certificate proves that W's complement has maximum progression-free size 33. For each possible outside cardinality from 29 to 33, branch on a complement point being deleted or retained. Prune when disjoint uncovered progressions exceed the remaining deletion budget. When every progression has been hit, choose all further deletions in the unassigned points. Each set is produced once. Test each possible internal addition for a progression involving three retained outside members. Enumerate all completions among those still allowed, checking the remaining progressions as each point is inserted.

| Outside size | Progression-free outside sets | Sets with enough eligible inside points | 41-point completions |
|---:|---:|---:|---:|
| 29 | 48,681,388 | 69,838 | 0 |
| 30 | 3,137,112 | 922 | 0 |
| 31 | 130,688 | 2 | 0 |
| 32 | 3,274 | 0 | 0 |
| 33 | 38 | 0 | 0 |

Replay with `node verify-symmetric-witness-band.mjs` (Node with BigInt support). The JSON includes the complete eligibility histogram and branch counts for each outside size. These finite exhaustive computations extend the parent certificate a50d5c0ece029e4aaeadd8dcb09afbff4c584f27.
