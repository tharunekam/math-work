# Joining marked inputs and coefficients across the Pell family

A direct integer-square search through input \(2^{20}\) on all 1,372 distinct primitive charts constructed in ThreeParameterTwistedFamily.md and RationalShapeNineOrbits.md found no further input. This covered 1,438,646,272 positions. All 1,408 positions surviving the 27-prime sieve were either known marks or were checked by exact integer square root.

We separately took every three distinct marked inputs from a single chart as a prospective coefficient triple. For each primitive normalization we tested the 4,820 distinct source coefficients and marked heights, both directly and after scaling the input by the coefficient gcd. Across 5,494 primitive triples and 5,781 distinct lists this checked 27,864,420 positions. Exactly 1,532 survived the modular filters and every one yielded a square. Adding the regular input when integral, 62 charts had three marks and none had four in this transposed pool.

## A wider coefficient search

Take the union of the coefficients and heights from the 1,372 charts and the 457 previously archived curves in pell-secant-orbits/source-models.json. Retain positive integers with at most 320 decimal digits and add 1 through 256. This gives 4,116 distinct integers. For every member \(x\) as an input and every first coefficient \(1\le a\le24\), the verifier checks every pair \(a<b<c\) of remaining catalog members as the other two coefficients.

For each odd prime \(p\) it stores the sign of the multiplicative character
\[
 n\mapsto(-1)^{v_p(n)}\left(\frac{n/p^{v_p(n)}}p\right).
\]
This is trivial on squares. A prime-square lookup computes it on \(1+bx\) except when the valuation is at least two; in those cases the implementation computes the valuation and unit directly using integer arithmetic. Thirty-two separate primes give a binary signature. At a fixed input the signature for \(1+cx\) must equal the XOR of the other two signatures. Each matching triple was checked by an integer square root. The implementation independently compared 2,170 full signatures with direct valuation calculations.

There were 405,360,144 pair lookups, 4,686,183 signature matches and 4,683,902 actual square incidences. Dividing coefficients by their gcd and multiplying each input by that gcd yielded 4,471,673 distinct primitive models with at least one verified input. The verifier merges all occurrences of each primitive model. It adds the regular input \((c-a-b)/(ab)\) whenever positive and integral, including outside the catalog.

| Recorded number of positive inputs | Primitive models |
|---:|---:|
| 1 | 4,259,777 |
| 2 | 210,291 |
| 3 | 671 |
| 4 | 923 |
| 5 | 11 |

Every five-input result is one of the published examples represented in the earlier source census. The JSON records all eleven and the five four-input models outside the two source lists. Absence from those two lists does not establish priority. These are finite input sets with a single regular-input extension, and do not determine the full integral points on each output curve. Run `node verify-shape-catalog-join.mjs` for the full reconstruction from the recorded parameters and historical source file.
