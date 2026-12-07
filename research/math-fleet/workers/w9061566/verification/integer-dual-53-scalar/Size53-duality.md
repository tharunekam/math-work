# Exact integer duality for the 53-point certificate

In `DualBox.lean`, a certificate has a finite coordinate set, two finite sets of row indices, integer coefficients, and an integer scale. Equality-row multipliers are unrestricted. Every inequality uses the orientation `row ≤ right side` and receives a nonpositive multiplier. The primal coordinates have integer lower and upper bounds. No condition on the sign of the scale is needed for the scaled inequality.

For a column $i$, the definition `Certificate.residual` subtracts both weighted coefficient sums from the scaled objective coefficient. The theorem `Certificate.lower_bound` adds the signed right sides to the sum of the smaller endpoint products $\min(r_i l_i,r_i u_i)$. It proves this quantity is at most the scaled objective for any feasible integer assignment. The theorem `Certificate.excludes_value` derives a contradiction when a specified exact objective lies strictly below that bound.

## Application to 53 points

The certificate in `../../finite-53/certificate53.json.gz` uses 4,569 coordinates. These are membership indicators, one-hot sum-count selectors, positive-difference multiplicities, and their squares. For a proposed 53-element set, the assignment is forced by those definitions. Its objective is the negative sum energy plus twice the sum of positive-difference squares. Counting ordered additive quadruples by signed difference gives the exact objective $-53^2=-2809$.

The 1,517 selected rows include finite identities for mass, parity, and moments; pair-count estimates; quadratic tangent rows; and Gram and scalar spectral bounds. The exact integer replay `../../finite-53/audit53.py` reconstructs the row coefficients and independently checks the spectral table inequalities. Its reported numbers specialize the Lean interface as follows.

| Lean field or definition | Audited integer |
|---|---:|
| `scale` | $10^{26}$ |
| `rhsPart` | −166404148376316561963975928283 |
| `boxPart` | −114104894902444616198194649541 |
| Lower bound on scaled objective | −280509043278761178162170577824 |
| Scaled objective at 53 points | −280900000000000000000000000000 |
| Strict gap | 390956721238821837829422176 |

`DualBox53.lean` specializes the generic theorem to these numbers. Its hypotheses explicitly retain the equality of both computed parts to their audited integers, the multiplier signs, and the feasibility of the combinatorial assignment. A full Lean theorem excluding 53 points still requires formal construction of this finite matrix from the certificate, evaluation of its sums, and derivation of all its rows and the objective from a hypothetical set.

To check the two modules, compile `DualBox.lean` to `DualBox.olean` with Mathlib on the Lean search path, then compile `DualBox53.lean` in the same directory. The audited Python report is `../../finite-53/audit53.json`.
