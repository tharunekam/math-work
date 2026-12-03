# The affine-factor shortcut fails with any number of free parameters

This is a separate extension of the quadratic obstruction in
`BALANCED_SEMIPRIME_CRITERION.md`. It concerns polynomial identities, not
the existence of individual semiprime endpoints.

**Theorem.** Let `d≥1`, and let
`F∈Q[X_1,…,X_d]` have total degree exactly two. The four polynomials

\[
F-1,\quad F-2,\quad F-3,\quad F-4
\]

cannot all be products of affine polynomials over `Q`.

**Proof.** Write `F_2` for the nonzero homogeneous quadratic part of `F`.
There is a rational vector `v` with `F_2(v)≠0`. Explicitly, if some squared
coordinate has a nonzero coefficient, use its basis vector. Otherwise use
the sum of two basis vectors for a nonzero cross-term coefficient.

Restrict the claimed polynomial identities to the line `X=t v`. Then

\[
f(t)=F(tv)=At^2+Bt+C,\qquad A=F_2(v)\ne0.
\]

Each `f(t)−c`, `c=1,2,3,4`, is a product of rational affine polynomials.
Its discriminant is therefore a rational square. The discriminants

\[
B^2-4AC+4A c\qquad(c=1,2,3,4)
\]

would be four distinct rational squares in arithmetic progression. A
common denominator of their square roots converts them into four distinct
integer squares in arithmetic progression, which Fermat's four-squares
theorem excludes. If the common difference is negative, reverse their
order. This proves the obstruction.

## Application and exact scope

Suppose an attempted width-`L` construction, `L≥4`, gives affine
polynomials `P_c,Q_c` in any fixed finite number of free parameters and
requires the identities

\[
N+1-c=c P_c Q_c\qquad(c=1,\ldots,L).
\]

If the common endpoint polynomial `N+1` has degree two, the theorem
already contradicts the first four identities, before asking whether any
factor values are prime or lie in a carry-producing ratio interval.
Multiplication by the nonzero rational constant `c` does not change
rational splitting. The same conclusion holds if the identities are
required only on a Zariski-dense set of rational parameter points, because
then each polynomial difference vanishes identically.

Allowing more free parameters therefore does not repair the fixed affine
prime-factor construction. This rules out applying a prime-pattern
theorem to such a collection of globally compatible affine factors.

The statement does **not** exclude parameter points constrained to a
proper nonlinear algebraic subvariety, polynomial factors of higher
degree, irreducible polynomials that take semiprime values, a finite list
of accidental identities, or arbitrary aligned semiprime endpoints. If
the common endpoint polynomial has degree one, a product of affine
polynomials can represent it only if at least one factor is constant;
that separate case cannot produce an unbounded paid semiprime family
while keeping the bounded ratio `q<2cp` and a fixed prime factor.

## Source and verification boundary

The classical no-four-square-progression theorem is explicitly stated in
Andrew Granville,
[*Squares in arithmetic progressions and infinitely many primes*](https://dms.umontreal.ca/~andrew/PDF/MonthlyNotePrimesVanDerW.pdf),
page 1. The restriction-to-a-line argument above is an ordinary algebraic
deduction. No formalization, compilation, novelty, or all-prime endpoint
existence claim is made.
