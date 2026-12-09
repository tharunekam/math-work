# One-parameter direction shells without an independence hypothesis

2026-12-07. W57 generation 2. Written mathematical argument, not Lean-verified.
This closes the low-degree algebraic exception left in RATIONAL-FUNCTION-DIRECTION-SHELLS.md for one parameter, by combining its divisor argument with BOUNDED-HEIGHT-NORM-SHELLS.md. It permits polynomially growing numerator coefficients. It does not impose a bound on the original parameter's height.

## Conditional theorem

Fix a nonnegative integer B and a real s >= 0. Put R=Z[i] or Z[omega], F=Frac(R).
There is a uniform diameter bound for original triangle-free global diameter optimizers of at least three sites with the following representation of the oriented unit steps in their diameter-spanning contact component:

    u F_j(t)/H(t),  |u|=|t|=1, H(t) != 0,

where all F_j are in R[X], degree <= B, and coefficient l1 norm <= D^s. A fixed multiplicative constant in the l1 bound is harmless. All signs may be included. The common denominator H, parameter t, numerators and field choice may vary with the optimizer. In particular t may be any algebraic or transcendental unit complex number, with no height, degree or independence assumption. The denominator need not have bounded degree or coefficients. Consequently sufficiently large optimizers in this representation class contain an exact unit triangle in the original set.

## Common input

The verified original-chord theorem W57.ChordCount.exists_connected_core_with_many_diameters supplies k>=D distinct unordered diameter chords in an original unit-connected subset of the critical component. Their 2k oriented displacement vectors are distinct: coincident vectors from distinct starts separated by h give crossed squared distances summing to 2D^2+2|h|^2. Represent each of these vectors by u P(t)/H(t) using a simple unit-contact path of at most n-1 steps. Each P has degree <=B and coefficient l1 norm <= T := D^s(n-1) <= 9 D^(s+2) (disjoint half-unit disks in a disk of radius D+1/2). Their values P(t) are nonzero, distinct, and have a common modulus |H(t)| D.

Define P#(X)=X^B conjugate(P)(1/X), where conjugation affects coefficients only. The autocorrelation polynomial Q_P=P P# has degree <=2B and coefficient l1 norm <=T^2. All Q_P(t) coincide, since conjugate(t)=1/t.

## Case A: all autocorrelation polynomials coincide identically

All P divide the same nonzero polynomial Q in the UFD R[X]. Positive-degree factors contribute at most 2^(2B) possible exponent patterns. Constant prime factors, including the unit, form a divisor of any nonzero coefficient a of Q. As in RATIONAL-FUNCTION-DIRECTION-SHELLS.md, the number of choices is <=6 tau(|a|^2)^2 and 1<=|a|^2<=T^4. Thus

    2D <= 6 * 2^(2B) * C_epsilon^2 T^(8 epsilon).

For any fixed epsilon>0 the elementary divisor bound tau(N)<=C_epsilon N^epsilon follows by splitting primes at 2^(1/epsilon). Taking epsilon=1/(16(s+2)) gives an O_(B,s)(sqrt(D)) upper bound, so D is bounded. This includes B=0.

## Case B: two autocorrelation polynomials differ

For two such polynomials set G=Q_P-Q_P'. Then G != 0, G(t)=0, deg G<=2B and coefficient l1 norm <=2T^2. This case forces B>=1. The product J=G conjugate(G) (coefficient conjugation only) is a nonzero polynomial in Z[X], because the coefficients of R fixed by conjugation are integers. Its degree d0<=4B, coefficient l1 norm <=4T^4, and J(t)=0. Let a be its nonzero integer leading coefficient. The elementary root bound for a polynomial yields |sigma(t)| <= 1+4T^4 for every embedding of K=F(t) into C. Also a t is integral: if J(X)=a X^d0 + b_(d0-1) X^(d0-1)+...+b_0, then substituting X=Y/a and multiplying by a^(d0-1) gives a monic integer polynomial for Y=a t. We have [K:Q]<=8B and |a|<=4T^4.

For each diameter polynomial P set z_P=a^B P(t). This is integral because each term a^B t^j=a^(B-j)(at)^j is integral for 0<=j<=B and coefficients lie in R. Its conjugate modulus is bounded by

    V := (4T^4)^B T (1+4T^4)^B.

For the complex conjugate embedding of F, the coefficient l1 norm is unchanged, so the same bound holds for every embedding of K. Since T>=1, V<=20^B T^(8B+1). This is polynomial in D, with fixed exponents depending only on B,s. The 2k integers z_P are distinct, nonzero and all have the same physical modulus |a|^B |H(t)| D. The possibly very large denominator H(t) has disappeared from the conjugate bound.

Apply the two elementary shell lemmas in BOUNDED-HEIGHT-NORM-SHELLS.md, here directly to these integers rather than to unit steps. For clarity: in K conjugate(K), equality of physical squared moduli implies equality of absolute norms in K by applying the field norm and its invariance under complex conjugation. Their common nonzero integer absolute norm N is <=V^M for M=8B. There are at most tau(N)^M integral ideals of norm N, by unique factorization into prime ideals. Each principal-ideal fiber of integers with conjugate moduli <=V has size <=U_M(2+4M log V/delta_M)^M, with positive uniform delta_M and finite U_M from the bounded-degree monic minimal polynomial argument in that note. The elementary divisor bound gives, for every eta>0,

    # {z_P} <= C_(B,s,eta) D^eta.

Indeed log V=O_(B,s)(log D); choose the divisor exponent small enough for D^(eta/2), and absorb the fixed log power in D^(eta/2). Taking eta=1/2 again gives 2D <= C_(B,s) sqrt(D), a finite diameter bound.

## Scope and next steps

The dichotomy is driven by actual original optimality through the verified diameter-chord multiplicity. There is no need to assume t has sufficiently high algebraic degree, or to bound the height of t in advance: any failure of exact polynomial identity produces a bounded-height integer relation, and that is enough. The result includes all fixed-degree one-parameter rotation-power systems with polynomially bounded integral numerator coefficients, regardless of dependencies among those powers. Even the denominator H may be chosen afresh for each configuration.

The result does not show that an arbitrary original optimizer has such a one-parameter representation. More than one parameter with a positive-dimensional relation locus is not covered by this argument: one small relation need not bound the entire field degree. Nor does the argument use approximate triangles as exact triangles, assert that a new minimizer implies a property of the original one, or provide an unrestricted exact root proof. The ideal norm and factorization lemmas remain written mathematics and require Lean formalization independently of the verified geometric input.
