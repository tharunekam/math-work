# One simple first real zero at every real saturated height, ranks 3 through 20

For \(3\le k\le20\) and **every real \(m\ge k\)**, the first positive
real zero of the original cleared saturated numerator is simple and is the
only real zero, counted with multiplicity, of the open interval
\[
  1+\frac{m-k}{m(k-1)}
          < u <
  1+\frac{m-k+1}{m(k-2)},\qquad u=z/m .
\]
The [all-rank result for \(m\ge k+1\)](CONTINUOUS_SURPLUS_UNIQUENESS.md)
and the [existence and left-endpoint result](CLEARED_ENDPOINT.md) are
already available. What is added here is uniqueness throughout
\(k\le m\le k+1\), including fractional heights at which additional
denominator poles collide. The count is for the cleared polynomial; it
does not require the interval to be pole-free.

Fix \(k\). Put \(K=k-1,\ d=k(k-1)/2,\ D=k(k+1)/2\) and \(a=m-k\).
In \(y=z/(m-1)\) the two \(u\)-endpoints are \(k/K\) and \(K/(K-1)\).
Substituting
\[
 y=\frac{k(K-1)+K^2 t}{K(K-1)(1+t)}
\]
parametrizes the interval by \(0<t<\infty\), preserving multiplicities.
After multiplication by \([K(K-1)(1+t)]^d\), the degree-\(d\) numerator
is a polynomial in \(t\) with coefficients polynomial of degree at most
\(D\) in \(a\), up to one common positive normalization. These degree
bounds and the original row-by-row clearing are described in the
[finite-rank construction](FINITE_RANK_UNIQUENESS.md).

The [replay](check_fractional_bridge.py) reconstructs the coefficient
polynomials using exact triangular evaluations at \(D+1\) consecutive
integer heights. It converts them to the Bernstein basis on \([0,1]\).
When necessary it bisects using exact integer de Casteljau subdivision.
On each final closed subinterval the ascending coefficients have strict
positive constant, strict negative leading coefficient and sign pattern
\(+\cdots+\,?\,-\cdots-\), with at most one undecided coefficient.
The Bernstein convex-hull property proves this simultaneous statement
for every real parameter in that subinterval. Whether the undecided
coefficient is positive, negative, or zero, the variation is exactly one.
Descartes' rule and the opposite endpoint signs therefore give exactly
one positive \(t\)-root **counting multiplicity**.

The [exact receipt](FRACTIONAL_BRIDGE_CHECK.json) contains all 321 final
dyadic intervals at the 18 ranks, the deepest subdivision being six, and
a SHA-256 of the entire integer Bernstein tensor for each rank. Decode a
leaf by successively choosing the left (0) or right (1) half of \([0,1]\).
The two outer ranges and every shared endpoint are included. For direct
reproduction run the script with arguments `3 20` alongside the two
finite-rank helper scripts. This is an exact polynomial certificate,
not a submitted Lean proof.
