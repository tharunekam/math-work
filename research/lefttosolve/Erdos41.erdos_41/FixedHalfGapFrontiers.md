# Fixed half-gaps and the cubic frontiers

If a B₃ set contains an old gap `2*d>0`, it cannot contain any two entries a distance `d` apart. Indeed, writing the two putative pairs as `a-b=d` and `c-e=2*d` gives `a+a+e=b+b+c`. Equality up to permutation is impossible because the first triple contains two copies of `a`, the second contains two copies of `b`, and `a≠b`.

The prescribed fourteen entries have 43 distinct positive even differences. Their positive halves define a fixed mask. At each node, the search marks every translate of the mask by a current row element and then performs the full one-copy test. It evaluates the general two-copy collision rule only at the additional candidates listed below. The first column of counts always corresponds to rank 15.

| Final rank | Additional candidates | Strict level counts |
| ---: | --- | --- |
| 20 | empty | 110, 591, 601, 130, 10, 0 |
| 21 | 10357 | 256, 2893, 8943, 7264, 2106, 157, 0 |
| 22 | empty | 389, 7036, 33914, 52971, 28987, 5049, 243, 0 |
| 23 | empty | 521, 14763, 110145, 288721, 289425, 96561, 10422, 329, 0 |
| 24 | 8636 | 659, 27261, 302705, 1246153, 2139013, 1274054, 272675, 18101, 356, 0 |

In rank 21 the half-gap test alone leaves the tail `3179,3635,5142,6343,7799,8952,10357`. It violates `2*10357+26=5142+7799+7799`. At rank 24 the additional test is `2*8636=4784+5359+7129`. Ranks 22 and 23 need no exceptional candidates.

`DyadicDifferences.excludes_double` and `FrontierGapMask.excludes` prove the uniform exclusion in Lean. These numerical tree sizes are computed independently. Reproduce ranks 20–22 with `node rooted_14_frontiers_20_22.mjs --seed-gaps` and ranks 23–24 with `node rooted_14_frontiers_20_22.mjs rooted_14_frontiers_23_24.json --seed-gaps`.
