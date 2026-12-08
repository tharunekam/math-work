# From the registered projector chart to a countable analytic graph atlas

Status: mathematical derivation plus staged Lean adapter, not kernel verified.
Input head 0ba91702e8b06a7e484b8b4223b17cb668ae11eb; exact registered statement blob 3a83d9fa72d8630839eee225f00391912cac7dac at canonical a2111c8b20e3352d7064ca65112dc4eafe67d88c.

The chart supplied by SmoothProj has an open parameter domain U in C^d,
a holomorphic homogeneous lift g nonzero on U, a continuous inverse on its
relative image, and an injective REAL derivative of F = projPt ∘ g.
The jet avoidance argument needs a countable cover by analytic affine
graph charts with an actual complex immersion. It is unnecessary to assume
that extra rank condition.

1. At u choose r with g_r(u) != 0. On a smaller open neighborhood where
g_r never vanishes set q_i = g_i/g_r. Thus q_r = 1, q is holomorphic,
and projPt(q) = F, by scalar invariance of the registered projector.
The latter equality holds on a neighborhood, not merely at u.
The projector is real differentiable at the nonzero q(u). The real
chain rule and restriction of scalars give

  D_R F(u) = D_R projPt(q(u)) ∘ (D_C q(u))|_R.

If D_C q(u) sends two vectors to the same vector, the injective
registered derivative D_R F(u) sends them to the same vector, hence
they are equal. This proves the required complex rank d without computing
a derivative of the projectivization quotient or its kernel.

2. Since q_r is constant near u, the r-row of D_C q(u) is zero.
Delete it. The remaining n-by-d complex matrix has full column rank d;
there is a d-row nonsingular minor (in particular d <= n).
Write J for its indices, K for the remaining n-d indices. The coordinate
projection p = (q_j)_{j in J} has invertible derivative at u.
The usual finite-dimensional complex analytic inverse function theorem
gives open neighborhoods U' of u and A of p(u), and a mutually inverse
analytic map p: U' -> A with inverse v. The analytic graph is then
(1, z, f(z)) in the order (r,J,K), with f=(q_k ∘ v)_{k in K}.
The case d=0 uses the unique map between zero-dimensional coordinate
spaces and the empty minor (determinant 1).

3. Shrink U' inside the original U and the nonvanishing denominator
neighborhood. The original chart is a homeomorphism onto X ∩ V:
continuity follows from g and projPt; its inverse h is continuous there.
Consequently the image of U' is relatively open in X (because V is
ambient open). These local graph patches cover X. The ambient matrix
space is finite-dimensional metrizable and second countable, so its
subspace X is second countable and Lindelöf. Select a countable subcover.
All graph charts use the same d,n-d after choosing a fixed ordering of
the homogeneous indices, and chart-dependent permutations are exactly
the ones handled by W863JetPermutation.

4. The analytic premise follows in classical mathematics from
holomorphicity on the open finite-dimensional complex domain (local
polydisc Cauchy formula). Native formalization of that upgrade in this
dimension, the finite-coordinate minor, inverse chart, relative image
and countable selection remain open. This note does not assert the
registered scheme smoothness comparison, nor connectedness/nonemptiness
of the resulting hyperplane section.

The staged source verifies only the normalization/rank part if it
compiles. It deliberately uses the existing scalar projector invariance
and real projector differentiability instead of introducing any new
projective geometry axioms. No active checker input is changed. No
registered H1/H2 result or new native theorem verdict is claimed.
