# Exact original geodesics beyond the signed translation circle

The matrices below rule out candidate signed diameters at four principal-systole 56 levels. The distances and word counts concern the original alphabet S,S⁻¹,T,T⁻¹. The two central signs have the same distance and word count. Each physical sign has a shortest spelling in the JSON.

| n | Matrix row entries | Distance | Projective cut vertices | Shortest signed words for each sign |
|---:|---|---:|---:|---:|
| 3209 | 484, 0, 0, 2725 | 60 | 152 | 9,953,280 |
| 3633 | 1037, 0, 0, 1037 | 58 | 360 | 410,517,504 |
| 3633 | 1385, 0, 0, 1385 | 58 | 296 | 8,552,448 |
| 3237 | 248, 0, 0, 248 | 59 | 712 | 530,694,144 |
| 2489 | 132, 66, 0, 132 | 55 | 19 | 5,087,232 |
| 2489 | 132, 2423, 0, 132 | 55 | 19 | 5,087,232 |

In particular the signed diameter at 3209 is at least **60**, although a split translation there would require diameter 56. The scalar matrices at 3633 both have distance 58. Their geodesic multiplicities differ by a factor of 48. At 3237 the scalar 248I has distance 59, and the two indicated triangular matrices at 2489 have distance 55.

For each calculation reduce the entire integral half-ball projectively modulo n and keep its minimum physical heights. Every target spelling of length at most the cutoff has a cut in that table and vice versa. At the exact minimum d retain only cut vertices X with height floor(d/2) and complementary height ceil(d/2). Compute the weighted number of shortest projective words at each half endpoint recursively over its truly descending neighbors. A shear has weight one and a rotation has weight two in the original signed alphabet. The sum of the products of the two half counts over the balanced cuts counts every shortest spelling exactly once. For these targets a rotation is necessary. Flipping the first rotation pairs the two central signs, so half the weighted total is the count for each original matrix. The two signed examples are multiplied independently by the verifier. At 1663 this separate implementation recovers the earlier literal four-generator result of 6144 shortest words per sign at distance 37.

Run node verify-literal-high-diameter-geodesics.cjs --replay to regenerate all half-balls, shortest cuts, path multiplicities and signed examples.
