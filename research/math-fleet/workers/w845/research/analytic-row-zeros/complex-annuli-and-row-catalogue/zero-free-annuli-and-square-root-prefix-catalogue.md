# Four larger zero-free disks and a catalogue of signed row prefixes

For the nine signed partition factors in MO 151173, suppose their unshifted product C is flat at every degree. Normalize each signed row F_k to have constant coefficient 1. Its zeros then annihilate every normalized residue component of C modulo k. The factorization, exact periodic support s, and initial scalar triangle bounds are established and checked in W845 tree 2620e2c6019f0b20be45cb9a4b8107fa0dacd612, manuscript 1f4f347a5caec69645c709af2badfa81cc7017c1. Here is a stronger full-disk conclusion.

| Row | Scalar inner radius | Larger closed-disk radius | Certified squares |
| ---: | ---: | ---: | ---: |
| 2 | 0.655027 | 0.693000 | 66 |
| 4 | 0.738752 | 0.751200 | 69 |
| 8 | 0.779381 | 0.786400 | 65 |
| 9 | 0.760248 | 0.764400 | 85 |

## Proof on complete annuli

The necessary simultaneous signed-support zero set is invariant under conjugation and negation. Negation changes the possible sign at exponent j by (−1)^j. Thus quadrant one suffices. Bisect both axes of [0,1]^2, dropping squares strictly inside the verified scalar disk or strictly beyond the outer circle by exact corner norm bounds. For a remaining square let c be its centre, delta an upper bound on its circumradius and R>=|c|+delta. Use a residue of the given row and discard its common initial zero terms. Let J be its positive supported exponents through 74. Across the entire square the contribution of those powers relative to c has variation at most sum_{j in J} j delta R^(j−1). The remaining flat tail has modulus at most R^75/(1−R).

In annuli.cjs, c^j is computed as a Gaussian fixed-point integer in units 2^(−42). Truncating each coordinate toward zero gives Euclidean error at most two units per multiplication step, so by |c|<=1 the accumulated error is at most 2j units. Add this for every supported monomial. For each partial assignment of support signs at c, project the current partial sum on the twelve integer directions in the checker. In each direction the unassigned truncated terms contribute at most the sum of their absolute projections, plus the direction norm times the uniform error from the square, rounding and tail. A strict violation eliminates that entire branch. Otherwise try both next signs. When all branches for a residue fail the entire square is excluded. The search budget only abandons a candidate test: the square must then be excluded by another residue or subdivided. The integer checker closes all four annuli through subdivision depth at most fifteen. Each boundary is covered along with the interior.

## Finite prefix square-root test

If a signed row F is nonvanishing on |t|<r, its analytic square root with constant 1 has Taylor coefficients b_j prescribed up to j=N by the first N signs. Parseval for the square root and Cauchy–Schwarz give, on a circle of radius v<r,

    sum_j b_j²v^(2j) = integral |F| <= (integral |F|²)^(1/2)=(1−v²)^(−1/2).

Keep only the first N terms and let v tend to r. Every candidate prefix must therefore satisfy (1−r²)(sum_{j=0}^N b_j²r^(2j))²<=1. Write t_n=4^n b_n, so t_0=1 and 2t_n=4^n a_n−sum_{1<=j<n}t_j t_(n−j). The checker verifies exact divisibility and the cleared integer inequality. A separate real test examines v=j/100 with 0.50<=v<r. If P(±v)+v^(N+1)/(1−v)<=0, the prefix polynomial P forces a real zero of every extension. Both tests use the guaranteed radii, with the four improvements above.

Here are the numbers of nonconstant sign words excluded out of 4096 at length twelve, counting a contradiction on any initial segment of the word.

| Row | Real grid | Square root | Union |
| ---: | ---: | ---: | ---: |
| 1 | 702 | 0 | 702 |
| 2 | 1314 | 658 | 1314 |
| 3 | 1554 | 1174 | 1766 |
| 4 | 1494 | 882 | 1512 |
| 5 | 1570 | 1506 | 2024 |
| 6 | 1554 | 1250 | 1822 |
| 7 | 1518 | 982 | 1592 |
| 8 | 1554 | 1240 | 1812 |
| 9 | 1518 | 1000 | 1604 |

The exact surviving fraction of nine-row tuples is 29125013894691995868570255/2475880078570760549798248448, approximately 1.17635 percent. Survival is a necessary condition. The full list of minimal prefix cylinders for these tests is in minimal-words.json.

For a genuinely complex example take a row starting with three negative signs and then all positive signs. This infinite extension has series (1−2t+2t^4)/(1−t), strictly positive throughout real (−1,1). For nonnegative t the numerator has minimum 1−(3/2)4^(−1/3)>0; for negative t it exceeds one. Nevertheless the square-root test excludes prefixes of that same sequence at lengths 56,13,15,11,12,14,13,14 in rows 2 through 9 respectively. The earlier W845 random-first-row paper 4694a5c1aa635860463d9d69256c55a7da969c38 used a positive real root for an initial first-row word; here the explicit continuation has none.

Run node annuli.cjs, node catalogue.cjs, and node catalogue.cjs --words. The supplied JSON reproduces each command. The per-row catalogues classify the stated tests, rather than the entire set of impossible prefixes. They leave the unrestricted existence question open.
