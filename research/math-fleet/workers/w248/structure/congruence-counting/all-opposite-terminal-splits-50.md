# Complete classification of opposite terminal splits at distance at most 50

For n≥1341 exactly eight original signed Cayley graphs have two opposite terminal split sites at projective right distance at most 50. The complete original sphere sequence is strictly unimodal at every one of the eight levels. Thus **every possible counterexample to the original problem** at the remaining levels has all opposite terminal splits at distance at least 51. The conclusion imposes no bound on the size of its terminal sphere, and applies to a putative violation at any pair of radii.

Here g_d counts the actual matrices in SL₂(ℤ/n) of original signed length d, and D is the signed diameter. A split exponent e means that −T^e belongs to the terminal sphere and T^e does not. In each row the complete signed split set consists of the two exponents ±k. The signed distance between the two actual negative matrices also equals the displayed projective distance, since their quotient is a positive translation.

| n | Group order | D | Peak radius | Peak population | g_(D−1) | g_D | k | Opposite distance |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,434 | 1,965,841,920 | 50 | 40 | 329,082,432 | 1,670 | 280 | 48 | 50 |
| 1,663 | 4,599,139,584 | 52 | 42 | 779,864,112 | 552 | 30 | 50 | 50 |
| 1,676 | 3,530,862,720 | 52 | 41 | 595,019,020 | 636 | 36 | 50 | 50 |
| 1,713 | 4,468,052,160 | 52 | 41 | 756,114,724 | 640 | 22 | 51 | 50 |
| 1,805 | 5,629,867,200 | 52 | 42 | 975,714,386 | 1,828 | 198 | 51 | 49 |
| 1,822 | 4,536,342,720 | 53 | 42 | 746,338,832 | 348 | 20 | 51 | 50 |
| 1,957 | 7,473,548,160 | 53 | 43 | 1,267,639,684 | 864 | 34 | 51 | 50 |
| 2,034 | 5,609,544,192 | 53 | 42 | 944,905,478 | 1,200 | 96 | 51 | 50 |

Throughout this class the sharp lower bound on g_(D−1)/g_D is 167/28, attained only at 1434. The sharp lower bound on g_(D−1)−g_D is 328, attained only at 1822. The separately sharp population minima 348 and 20 occur there as well. In the unique 49-step case at n=1805 the two integral lifts supply 49,152 shortest signed strings per central sign.

### Exhaustiveness and verification

The balanced integral radius-25 row census, signed spelling certificates and exact signed-circle reductions leave twenty split-exponent candidates at nineteen moduli. Their proposed diameters and all opposite gap exponents are independently derived in `verify-sharp-small-gap-terminal-populations.cjs`. At 1797, 1813 and 2017 all candidate gaps already exceed 50. At 1511, 1512, 1653, 1795, 1886, 1974 and 2150 a projective diagonal or antidiagonal matrix is beyond the proposed diameter. The scaled row-flag test checks every unit and both cosets. At 1511, for example, the antidiagonal at unit 176 is outside radius 51. The remaining modulus 1714 has actual signed diameter **54**, two more than the proposed 52. Its elementary torus test alone did not exclude the candidate.

For each remaining modulus traverse every primitive row fibre, obtain all projective spheres, and recover the signed spheres by the exact negative-translation correction. Check both signs of every translation against its actual terminal incidence. The distance between the opposite split sites is the positive translation distance at exponent 2k. Test the strict increase and strict decrease at every radius in the full signed histogram. All comparisons use integer counts. The sharp quotient comparison uses cross-products.

Run `node verify-all-opposite-terminal-splits-50.cjs` for the exact classification. Add `--replay` to regenerate all nine full signed-group traversals, including the excluded 1714. The earlier arithmetic and row-flag verifiers regenerate the all-modulus preliminary reductions. The signed and projective word distances throughout use the original generators S,S⁻¹,T,T⁻¹ and their projective images.
