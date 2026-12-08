# Twenty-two distinct top digits require ten true distances

Let at least 22 sites have mutually distinct digits at a conjugation-stable place above five with residue F25 and Frobenius conjugation. The sites determine at least ten true Euclidean distances. This permits physical equilateral triangles and arbitrary ramification.

Twenty distinct sites already determine nine physical distances by g(8)=19. At these support sizes the twenty-digit single-norm obstruction requires every norm bank to carry at least two true distances, even allowing equilateral triangles. With exactly nine, the unique bank carrying three true lengths can be normalized to norm one by choosing any actual representative edge in that bank. Normalize its endpoints to zero and one. The chart budgets are then (3,2,2,2).

Apply the ring and tangent alternatives of SEVENTEEN-DIGIT-LIFTS.md. The affine tangent alternative with at most three lengths per bank is excluded for at least nineteen sites in NINETEEN-AFFINE-PHASES.md. Enumerate all padded correction portfolios for the ring chart and for a necessarily nonaffine first tangent. The normalized norm-one codes contain 1. The tangent replay uses the four scalar multiples of the correction as a symmetry and gives every representative its orbit weight. Ring portfolios are evaluated separately.

| Distinct digits | Ring portfolios | Ring search nodes | Feasible ring portfolios | Tangent portfolios | Nonaffine search nodes | Feasible nonaffine portfolios |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 6,000 | 57,226 | 3 | 6,000 | 3,202,286 | 0 |
| 21 | 6,000 | 39,118 | 3 | 6,000 | 3,202,284 | 0 |
| 22 | 6,000 | 26,144 | 0 | 6,000 | 3,202,284 | 0 |
| 23 | 6,000 | 17,264 | 0 | 6,000 | 3,202,284 | 0 |

These are broad feasibility counts; the three surviving smaller ring portfolios do not by themselves yield real configurations. At size 22 neither kind of chart exists. Larger supports inherit the conclusion by restriction to 22 representatives. Run `node dense-nine-hue-cutoff.mjs SIZE`.