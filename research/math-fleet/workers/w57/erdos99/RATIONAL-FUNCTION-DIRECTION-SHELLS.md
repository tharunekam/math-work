# Rational-function direction shells: a bounded-degree obstruction

2026-12-07. W57 generation 2. Written mathematical proof only; not Lean checked.

## Statement

Let R be Z[i] or Z[omega], with its usual complex embedding, and F its fraction field. Fix an integer m>=1, nonnegative integers B_1,...,B_m and a real A>=1. Let t=(t_1,...,t_m) be complex numbers of modulus one. Require that no nonzero polynomial over F of coordinatewise degree <=2B_j vanishes at t. In particular this holds if t is algebraically independent over F; for m=1 it also holds for algebraic t of degree >2B_1 over F.

Suppose the unit steps of the original diameter-spanning contact component of an optimizer are drawn from

    u F_j(t)/H(t),

where |u|=1, H is a common polynomial denominator with H(t) != 0, and the finitely many numerator polynomials F_j lie in R[X_1,...,X_m], with deg_(X_i) F_j <= B_i and sum of complex moduli of coefficients <= A. Each allowed step has modulus one. Signs and multiplication by units of R are harmless. The denominator, the parameter values and the numerators may vary with the optimizer. The constants below depend only on A and B, not these choices.

Then every original triangle-free global optimizer in this class has bounded diameter, and hence bounded cardinality. This is a conditional exact-original-unit-triangle theorem. It covers dependent relative-angle systems, e.g. powers of one transcendental unit complex number and bounded-degree rational functions of that parameter, not merely the independent cross-products in GENERIC-ROTATED-GRAINS.md.

## Shell counting

A displacement from a walk of at most L steps, L>=1, is w=u P(t)/H(t), with P in R[X], coordinatewise degree <=B_i and coefficient l1 norm <= A L (sum over the finitely many monomial coefficients). Choose one such P for each distinct displacement. For a nonzero squared-distance shell rho, all these P are nonzero.

For any such P define the polynomial

    P^#(X) = X^B conjugate(P)(X_1^-1,...,X_m^-1),

where conjugation acts on coefficients only and X^B = product_i X_i^B_i. This is a polynomial in R[X], even if some top coefficients vanish. Since conjugate(t_i)=t_i^-1,

    (P P^#)(t) = t^B |P(t)|^2 = t^B |H(t)|^2 rho.

Thus for any two representatives P, P' on the same shell, the difference P P^# - P' P'^# has coordinatewise degree at most 2B_i and vanishes at t. The hypothesis forces that difference to be the zero polynomial. In particular all representatives divide the same nonzero polynomial Q=P P^# in R[X]. This is an exact identity, not an approximation, and the denominator cancels even if it has very large coefficients.

The Gaussian and Eisenstein integer rings are Euclidean, so R[X_1,...,X_m] is a UFD by repeated Gauss's lemma. Separate the factorization of Q into constant primes of R and positive-total-degree irreducibles. The number of choices for the nonconstant factors of a divisor, up to units, is at most 2^(2 sum B_i): each exponent e contributes e+1<=2^e, and their sum is at most the total degree of Q, since total degrees add under multiplication of nonzero polynomials over a domain.

Let a be one nonzero coefficient of Q. Its modulus is <= (AL)^2 by the l1 product bound (the operation # preserves coefficient l1 norm). The product c of constant primes of any divisor P, including its unit, divides a in R since c divides every coefficient of Q. Put M=|a|^2, an integer with 1<=M<=(AL)^4. Then |c|^2 is a positive integer divisor of M. For either R the number of elements of norm n is at most 6 tau(n), by factorization into inert, split and ramified primes in the Euclidean ring. Therefore the number of possibilities for c is <= 6 sum_(d|M) tau(d) <= 6 tau(M)^2. Fix one associate of each positive-degree irreducible of Q. These choices of c and the exponents completely determine each P, so

    # distinct physical displacements on any nonzero shell
      <= 6 * 2^(2 sum B_i) * tau(M)^2.

For each epsilon>0, tau(n)<=C_epsilon n^epsilon (split the prime factors into p>=2^(1/epsilon), where e+1<=p^(epsilon e), and the finitely many smaller primes, for each of which the supremum of (e+1)p^(-epsilon e) is finite). Consequently the shell multiplicity is O_(A,B,epsilon)(L^(8 epsilon)), uniformly in all t, H, and numerator choices satisfying the assumptions. No independence of different coefficients or cross-products is needed.

## Global optimizer application

Use the previously verified original diameter-count theorem W57.ChordCount.exists_connected_core_with_many_diameters (DIAMETER-COUNT.md and exterior-4d4d51c receipt). For an original triangle-free global optimizer with n>=3, there is an original unit-connected subset carrying k>=D unordered diameter chords, where D is the full diameter. Their 2k oriented displacement vectors are distinct: if two distinct ordered pairs have the same vector v and their starts differ by h!=0, the sum of the two crossed squared distances is 2D^2+2|h|^2, impossible for a configuration of diameter D. Each vector is represented by a simple contact walk of length <=n-1.

Packing disjoint open radius-1/2 disks in a radius D+1/2 disk centered at a site gives n<=(2D+1)^2<=9D^2 for D>=1. Set L=n-1 and epsilon=1/32. The shell lemma applied to rho=D^2 yields

    2D <= 2k <= C_(A,B) L^(1/4) <= sqrt(3) C_(A,B) sqrt(D).

It follows D<=3 C_(A,B)^2/4 and then n is bounded. Thus sufficiently large optimizers in the direction class must contain an original exact unit equilateral triangle.

## Further consequences and scope

For example take one unit-circle parameter t and a fixed bounded set of exponents. All directions from rotated Gaussian/Eisenstein grains with rotations t^k are covered after clearing a common monomial denominator. For bounded-degree rational rotations (e.g. factors (t-a)/(1-conj(a)t) with a in F and fixed bounded numerators after clearing denominators), the same proof works using a common denominator, provided the coefficient bounds and degree bounds on the resulting numerators hold. Such relations among relative rotations can destroy the cross-product independence used in GENERIC-ROTATED-GRAINS.md, but do not destroy the polynomial factorization proof.

For m=1 the result gives a dichotomy: if a sequence of arbitrarily large triangle-free global optimizers admits such bounded-complexity one-parameter representations, then the parameter must eventually be algebraic over F of degree <=2B_1. This alone does not bound height. For arbitrary m, the necessary obstruction is a nonzero polynomial relation of coordinatewise degree <=2B_i, with coefficients in F. The proof does not give a bound on the coefficients of a minimal relation beyond what can be extracted from the finitely many shell polynomials.

Neither a bounded-complexity rational parametrization of all original optimizer contact directions nor a bound excluding the low-degree dependent cases follows from present work. This is not a proof of the unrestricted target and not a new native Lean receipt. In particular it does not turn an approximate triangle into an exact one by continuity.
