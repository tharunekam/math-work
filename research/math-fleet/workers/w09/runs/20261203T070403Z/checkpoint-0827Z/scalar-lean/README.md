# Convex order for one exceptional coordinate

Let (n=m+1\ge4) and (r=2m). The two finite binomial sums in
`ScalarBase.lean` represent

```
X = n U,       U ~ Bin(r,1/n),
Y = 2 Z + r H, Z ~ Bin(m,1/2), H ~ Ber(1/2), Z and H independent.
```

The declaration `MO121687.Scalar.scalar_stop_loss` states
`E (Y-t)₊ ≤ E (X-t)₊` for every real threshold. The declaration
`MO121687.Scalar.scalar_convex_order` proves `E φ(Y) ≤ E φ(X)` for
every convex real-valued function. Its discrete version only requires
nonnegative second differences between points on the finite support.

The proof works directly with binomial masses. It checks the strikes
(n,2n,3n), uses a chord inequality between them, and uses equal means
below the support. For (n\ge13) the estimate
(((n-1)/n)^{2n-2}\ge324/2401) follows from Mathlib's exponential
bound. For (5\le n\le12) the same moment estimates work with the
exact zero-atom probability. The remaining size (n=4) is computed
from the finite sum.

## Polynomial consequence

`oneExceptional_coeff_nonneg` proves positivity of the coefficients of
the explicit original power-minus-product expression after choosing one
input (P) and (m) equal inputs (Q), in both normalized orientations
((P,Q)=(1+u,1)) and ((P,Q)=(1,1+u)). Inputs are real polynomials.
The intermediate theorem `both_choose_gaps` gives the corresponding
expectation comparisons of every binomial-coefficient function, with
and without reflection of the scalar atom about total degree (nr).

This is a specialization. The multivariate statement with independently
varying cumulative increments is still open.

## Reproduction

From this directory, the direct command

```sh
python3 check.py ScalarBase.lean
python3 audit.py ScalarBase
```

runs the Lean 4.33.1 compiler through the shared-cache locking wrapper
of the isolated Formal Conjectures checkout. The compiler writes the log,
source fingerprint, elapsed time, exit status and a locally importable
object. The audit checks the log against every `#print axioms` in the
source and verifies that all listed axioms belong to the allowed set
`propext`, `Classical.choice`, and `Quot.sound`.

The official root checker applies to the full MO 121687 statement.
It was not run on this research specialization.
