# Integer box certificates for finite orientation rows

`IntegerBoxCertificate.lean` verifies a separating certificate for any finite
integer matrix. The variables are integer counts `x_j` with
`0 ≤ x_j ≤ D`, where the common denominator `D` is a positive integer.
Each supplied inequality has the form

\[
\sum_j A_{ij}x_j\le D b_i.
\]

For nonnegative integer multipliers `y_i`, let
`c_j = Σ_i y_i A_ij`. Weighted addition gives the upper bound
`D Σ_i y_i b_i`, while the box constraints give the lower bound
`D Σ_j min(c_j,0)`. The theorem `excludes` derives a contradiction whenever

\[
\sum_i y_i b_i<\sum_j\min(c_j,0).
\]

The source also proves the exact transposition of these finite sums. Its two
printed exports depend on `propext` and `Quot.sound`. The compiler uses the
official Lean 4.33.1 toolchain.

## Signed-thirteen case 4124

The native packet `h5-box-4124.json` supplies 23 selected inequalities on 619
orbit variables. Its weighted right side is −78 and its coefficientwise box
minimum is −72. The exact separating gap is 6.

The orbit-average interpretation permits denominator 576. The relabelling group
has four admissible hole permutations and 144 permutations inside identical
degree and hole-incidence classes. Averaging an actual orientation over those
576 relabellings makes each variable an integer event count divided by 576.
The bound for arbitrary positive `D` applies to these counts.

`generate_box_4124.py` checks the sparse packet with Python integers and emits
the complete dense matrix, multipliers and bounds in
`FleetHelpers/SignedThirteenBox4124.lean`. The generated theorem asks the Lean
kernel to evaluate the certificate and applies `excludes` to the supplied row
inequalities. The source retains the packet SHA256 and labels each row.

The combinatorial derivation of the row system and the complete hole-incidence
catalogue have independent native audits. Their integration with the Lean
orientation definitions remains pending. The original Erdős 712 theorem remains
open.
