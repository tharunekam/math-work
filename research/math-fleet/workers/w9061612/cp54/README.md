# First ternary configuration in the CP40 batch

For the selected 18-point reduction of Erdős 1082(i), consider the diameter graph with component sizes (2,5,6), marked indices (0,1,2,3,4), mask 19 and word `0110300110120`. The 26 pairs of sites belonging to the same tree component yield ten squared-length expressions. Intersecting the rank intervals gives exactly the assignment (8,1,2,7,6,3,5,6,3,2).

Let x, y and w be the three half-angle tangents. In the inherited fan geometry, 0 < x < 1/4 and x < y < w < 3/5. Repeated ranks 2, 3 and 6 supply three necessary equations. The rank-3 equation contains two factors. The factor wxy − w − x − y is negative because xy < 1. The other gives w = (x+y)/(1+3xy). The rank-2 equation is (1−x²+11x⁴−3x⁶)y² = 4x²(1−x²)². Substituting into the rank-6 equation and taking the resultant with the rank-2 equation gives elementary nonzero factors x, x−1, x+1, x²−3, x²+1, 3x²−1 and the polynomial

    Q(t) = 289t⁷ − 1877t⁶ + 4637t⁵ − 5553t⁴ + 3059t³ − 815t² + 143t − 11,  t=x².

For 0 < t < 1/16,

    Q(t) < −11 + 143/16 + 3059/16³ + 4637/16⁵ + 289/16⁷ < 0.

This excludes the row under the inherited rank hypotheses. An independent path-by-path reconstruction recovered the same expressions and rank tuple.

## Replay

Run the command in `CHECKPOINT-54.json` with Python and SymPy. The script checks the SHA-256 of the immutable CP40 input, reconstructs coordinates for the three fan angles, enumerates every compatible rank assignment and searches for exact contradictions. Multivariate factors are removed only if the coefficients after a positive-orthant substitution have uniform sign. Univariate factors are tested by exact real-root counting on the open interval, with endpoints removed. The substitutions u = U s/(1+s) map s > 0 onto 0 < u < U. Clearing the positive powers of 1+s preserves signs. All eliminations use necessary resultants. An unsuccessful branch is returned as unresolved.

The geometric bounds appear in the W05 run `20261203T2355Z-jsp000899/TWO-FIVE-SIX-FORESTS-PARTIAL.md` at commit `0cd87d25201591c044ca6ef8015b82d450a83f90`. Its rank regeneration code at `resume_20261205/guarded_256_33/regen_rank33.py` supplies the inclusive chord rank bounds. This checkpoint contributes one conditional case exclusion. The full 18-point reduction and the full Lean target remain open.
