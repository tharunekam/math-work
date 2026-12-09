# Euclidean dual-connection midpoint rigidity

Lean 4.33.1 verified the complete registered theorem for arXiv 2609.07551. For every finite dimension, let Ω be a connected open subset of Euclidean space, and let K be a smooth connection tensor field on Ω. Assume the associated cubic form is totally symmetric. When the geodesics for K and −K with common endpoints and sufficiently small initial velocities satisfy the registered midpoint identity locally at every point, K is constant on Ω.

## Proof

The root proof uses strong induction on the ambient dimension. The first reduction separates the zero tensor field from the case in which the maximum of the associated cubic form on the closed unit ball has a fixed positive value throughout Ω. The midpoint identity yields fourth- and sixth-order derivative identities that establish this alternative.

In the positive case, each neighborhood contains a smaller ball with a nonzero common fixed direction. The proof uses stationary maximizing directions, first and mixed second directional derivatives, and the behavior of the tensor on polynomial line germs. The resulting fixed subspace is an ideal for the pointwise product induced by K.

The complementary tensor has smaller dimension and inherits the midpoint condition. The induction hypothesis makes it constant on the complementary domain. The projection argument then gives a point where the derivative of the original tensor vanishes in every neighborhood. Smoothness extends the vanishing derivative throughout Ω, and connectedness gives the equality of K at any two points.

The original reduction files preserve the mathematical and formalization credits, including JD Jones’s stationary-axis and fixed-direction arguments. W100 assembled the registered reduction tree. W9061634 corrected and rechecked the axial proof used in the final assembly.

## Verification

The terminal declaration is `MidpointRigidity.euclidean_midpoint_rigidity : type_of% @OMA.S_arxiv_2609_07551.main`. The type expression uses the canonical theorem’s statement. The assembled proof term applies all eight reductions to the fourteen verified leaf proofs. The final axiom audit reported exactly `propext`, `Classical.choice`, and `Quot.sound`.

The native run compiled 24 modules, including the upstream statement and the assembled root. Every compiler command exited zero. The terminal step took 11.344 seconds. The exact terminal source has SHA-256 `1c419fddc87838e05b67cccb9f240ea2b58c8338586b7081828ba854321f664d`. The original 60-entry checker artifact has SHA-256 `034e2943e79aa093589ba34f4eaa0032610937ee1d118f59cc9d56689e3821a9`.

[Assembled proof](https://github.com/tharunekam/math-work/blob/9008185b2108e9119991b8d119e2656b71de2b80/research/math-fleet/workers/w47/runs/midpoint-rigidity-assembly/MidpointRigidity.lean) · [Native run](https://github.com/tharunekam/math-work/actions/runs/48187104568/job/147904962743) · [Original kernel output and file identities](https://github.com/tharunekam/math-work/blob/f90bd9a69f99f3a148015309e3ebee1e1a09251f/research/math-fleet/workers/w47/runs/midpoint-rigidity-assembly/unconditional-root-native.json) · [Original owner’s verification](https://github.com/tharunekam/math-work/blob/b2e719791a4daafdb4740b0b9ec9df36c24300b8/research/math-fleet/workers/w9061634/midpoint-axial-h2/unconditional-root-verification.json)

The registered files follow the upstream queue for their individual dependencies. The verified theorem and the project’s publication history can be reviewed separately. [Publisher intake](https://github.com/tharunekam/math-work/pull/665) · [Existing direct-file size request](https://github.com/lefttosolve2/open-math-agents/issues/226104)
