# Strictly positive rational completion with all four pencils fixed

Keep all 46 six-direction blocks on the four complete core pencils in the sibling 111-block witness. Also retain the eight exterior physical Steiner planes, with their prescribed direction triples and signs. The residual direction-pair equations have a rational solution with positive weight on **every one of the 55,662 admissible six-direction blocks**. The construction below gives each residual block weight greater than 0.000159392. The 46 fixed blocks have weight one. This is a rationally weighted extension of the four pencils; it does not furnish the 97 integral residual blocks of a full Steiner design.

The other 65 blocks of the displayed 111-block partial packing may vary in this calculation. Their purpose in the sibling witness is to furnish a simultaneous finite physical realization. Every residual candidate individually is compatible with the eight physical sections, so it too can carry a local rooted STS(13).

## Residual blocks and physical compatibility

The four completed pencils occupy 690 of the 2,145 direction pairs. A residual block has six of the other 62 directions, uses no occupied pair, and contains the intrinsic third point of every pair it takes from one of the eight projected planes. The program enumerates the candidates in increasing label order. It rejects a partial choice when a required earlier third point has already been skipped and tests every forced third on the completed six-set. This enumerates 55,662 candidates, and each of the 1,455 unoccupied pairs is covered by at least 121.

Exactly 42,174 candidates carry no prescribed physical exterior line, 12,785 carry one, 701 carry two and two carry three. For zero or one line, relabel any rooted STS(13) to meet the prescription. For the other cases there are 71 distinct labeled lists of prescribed local signs and ray triples. The verifier exactly covers the 60 off-ray physical pairs on six ray pairs, in each case finding a rooted STS(13) containing every prescribed line.

## Exact correction of the positive trial weights

For every unoccupied pair (p), its equation is the sum of the unknown block weights on blocks containing (p), with target one. Compare the complete lists of incident candidate row indices to identify identical equations. Exactly 1,327 equations remain. Let A be this binary incidence matrix, with one column per candidate block and at most 15 ones in any column. Write G = A Aᵀ.

The supplied nonnegative integer coefficients W are stored in the candidate enumeration order, 3 bytes each, with common denominator D = 67108864. Their smallest numerator is 10,737 and their largest is 10,705,514. For the exact integer residual r = D·1 − AW the maximum absolute entry is 37 and its squared Euclidean norm is 110,755.

The program also certifies

`λ_min(G) ≥ 2196331640241 / 68719476736.`

To obtain an integer lower-triangular matrix V, it first uses floating point to propose a Cholesky factor of G − 32I and rounds each entry after multiplying by 2¹⁸. It then verifies the inequality using exact integer arithmetic: form H = 2³⁶G − VVᵀ and subtract the sum of absolute off-diagonal entries from the diagonal in each row. The smallest result is 2196331640241. Gershgorin's bound and positive semidefiniteness of VVᵀ prove the stated result. The program explicitly bounds every absolute product accumulation below the exact-integer range of its numeric representation. The rounded matrix is judged solely by these integer inequalities.

Define the exact rational solution

`w = (W + AᵀG⁻¹r)/D.`

Since G is invertible, A w = 1. The absolute numerator correction on each block is at most √(15·110755) · 68719476736/2196331640241, strictly below the smallest numerator. This proves the stated lower bound simultaneously on all the residual weights. In particular G has full rank 1,327 and the affine dimension of the fractional extension polytope is 55,662 − 1,327 = 54,335. Multiplication by D·det(G) yields an integral multidesign at that index by the integer adjugate formula.

Run `node verify.cjs` in this directory. The program reads the adjacent eight-plane witness and the explicit integer trial coefficients, reconstructs all candidate blocks and missing-pair equations, verifies every local physical prescription, and recomputes the integer Gram and residual bounds. No optimizer, external numerical library or downloaded data is required.
