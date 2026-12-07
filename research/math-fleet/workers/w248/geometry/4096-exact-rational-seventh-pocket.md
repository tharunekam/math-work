# Complete bilateral radius-five ball around the signed rational seventh at 4096

Start from T^585=-1/7 in the translation coordinate modulo 4096 and permit one of the original four generators on either the left or the right. All 356 distinct signed finite matrices in the resulting radius-five ball have now been assigned their exact **original** signed distance from the identity. The complete original level-4096 translation circle was computed independently at 068576ed8887ea93163bc3a3d2f5c4f14cdbfd8d.

| Bilateral distance from T^585 | Exact original distance and population |
| ---: | --- |
| 0 | 59 (1) |
| 1 | 58 (6) |
| 2 | 57 (20), 59 (1) |
| 3 | 56 (46), 58 (2) |
| 4 | 55 (93), 57 (3) |
| 5 | 54 (171), 56 (13) |

The only two rank-59 points in this whole ball are T^585 and -T^585. Each has 196 distinct integral representatives attaining its true signed distance. Every other level-4096 point of height at least 59 lies at bilateral distance at least eight from T^585: any path of length r>=5 crosses the fifth bilateral sphere, whose maximum original height is 56, and carries final height at most 56+r-5. For height h>=60 the stronger necessary inequality is r>=h-51. Reflection gives the counterpart around T^-585, and inversion/central sign give the corresponding physical variants wherever the endpoints lie in the recorded nonpure region.

For each finite point choose one explicit pair of integral products L,R of combined length at most five with Y=L T^585 R. An integral representative of the target at signed length at most 60 must be L W R for an integral W reducing to T^585 and of projective length at most 65. The bounded determinant-congruence search examined 8,794,422 candidate integral matrices in normalized orientation; 4,967 passed the cutoff, giving 9,934 integral anchor matrices after diagonal exchange. Transporting each through each of the 356 chosen pairs gave 3,536,504 true four-coordinate integral representatives to test. Every reported minimum lies at most 59, strictly within the exhaustion bound. Distinct minimizing representatives cannot coincide for a given target because left/right multiplication by the fixed pair is invertible.

The JSON preserves every signed matrix, its bilateral layer, actual original signed height, count of minimizing integral representatives and one four-coordinate integer witness. Run `node geometry/verify-4096-rational-seventh-radius-five.mjs` to reproduce it from the congruence and signed metric.
