# Independent ordinary review: linear third-moment countermodel

**Verdict: pass for the exact stated theorem and scope.** For every integer `t>=10000`, the proof constructs rational moments satisfying the specified first/second moments, all local Boolean probability inequalities on at most three coordinates, fixed-cardinality identities through degree three, ordinary AP zeros, and both conditional Sidon localizers at every site and ordinary distance.

Reviewed final source SHA-256: `e7d690d93a1e633ec95ca65fd8ca540da7361b4233555201ce6a241f8db7be06`.

This is ordinary mathematical review. No Lean invocation, large LP, or extrapolation from finite examples was used. Conditional PSD and degree-four zero-collision equations remain outside the statement.

## Algebra and feasibility

The edge-to-triangle map is an exact right inverse. The AP-restricted operator has the stated sup-norm bound, so its Neumann correction both retains pair marginals and kills ordinary AP moments while preserving a quantitative positive baseline. The general AP-free right inverse satisfies the displayed `9/n` bound.

The short-distance transfer has exact zero column sums and prescribed row sums. A permitted triple has exactly one ordinary short edge, so assembling all distances does not multiply its pointwise norm by the number of distances. The forbidden-column count, common-column lower bound, and `4H` incidence counts are correct. Pair repair feeds back into short rows with norm at most `144/t`, preserving their zero-total subspace; the second inverse therefore gives the exact targets.

The final pointwise perturbation is at most `48p^2/n=48p^3/k`. It is smaller than the proven positive baseline at the stated threshold. The upper bound `3p^3`, pair floor, and `p<=1/9` give all eight nonnegative atoms on each triple.

## Boundary estimates and all conditional caps

The short-row formulas account correctly for the omitted wrap-edge pair. In the interior formula, `S` is the full deficit mass on wrap endpoints. In the wrap-endpoint formula, both endpoints of the omitted edge containing the site must be excluded; the final source now states this explicitly. Reversing exactly these explanatory additions and the reviewed-status metadata reproduces the prior independently reviewed draft hash `e55692ada77c1396684b207fcb0bfee8414f3214e3dde05c5c677f2545a5f935`.

For long distances, the half-mass triangular-kernel estimate is valid on the discrete interval, including boundary cases. The three distance regimes give baseline room of at least `p^2/4`. The AP correction costs at most `80p^3` and the final transfer at most `960p^2/t`, leaving positive room for `t>=10000`. Short rows are repaired to exactly `pR_d`. The complementary localizers follow from this equality and the long-distance inequality `R_d<=1-p`.

## Interpretation

The cardinality surplus tends to `(1/2)n^(1/4)` in the stated normalization. Therefore feasibility of this explicitly specified linear system cannot imply a smaller asymptotic error. This does not produce actual Sidon sets, a global distribution, conditional PSD matrices, or a complete hierarchy counterexample. It does not prove or refute Erdős 30.

All finite operators are rational, and their proven invertibility makes their inverses rational. The existence argument is algebraic; it does not claim that the enormous moment arrays are practically materialized.
