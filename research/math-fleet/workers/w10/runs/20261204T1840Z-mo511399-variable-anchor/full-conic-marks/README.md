# Fourth-mark sections on the full two-root conic

Take 360M²−17L²=7, z=(L²−1)/48 and F(X)=(1+X)(1+50X)(1+zX). In its affine coordinate ring over Q, every X with F(X) square in the function field is on this list:
* Constants −1, −1/50, 0, 34, 48.
* The nonconstant mark (z−51)/50.

The sibling joint-three-mark packet proves the constant classification, gives a positive infinite integer Pell sequence starting at L=2057,M=447, and verifies three distinct positive inputs on every member. This packet permits arbitrary regular functions of both L and M. It makes no assertion excluding extra inputs on any one integer curve.

## Reduction to a finite Laurent calculation

Put K=Q(√170), t=17L+6√170 M, so its K/Q conjugation on the base-changed conic takes t to −119/t. Then L=(t−119/t)/34, M=(t+119/t)/(12√170). The scalar-extended affine ring is K[t,t⁻¹]. Since conjugation swaps the two ends, a nonconstant Q-regular X has the same positive pole order d at 0 and infinity. The coefficient z has order two at both ends, so a square F(X) forces 3d+2 even, whence d is even. Set Y=(100X+51)/49. Every finite odd zero of Y²−1 away from 0 must lie above z=1 or z=50. Indeed, the factors 1+X and 1+50X are coprime there, and a zero shared with 1+zX forces precisely the indicated coefficient. The corresponding L values are ±7,±49. For each l in those four values the polynomial p_l=t²−34l t−119 is irreducible over K. Its discriminants at |l|=7,49 are 57120 and 2776032, of rational squareclasses 3570 and 238, respectively. Neither is square in K. At 0 the order of Y²−1 is even. Thus Y²−1=D H² for a product D of distinct p_l and Laurent polynomial H over K. The scalar can be absorbed because the leading coefficient is square and D is monic.

The nonzero constant D(0)=(−119)^j, where j is the number of factors, must be square in the real field K, so j is even. The case j=0 is impossible: F square and Y²−1 square would make (1+zX)/50 square. At the rational place over z=0 after adjoining √15 we have L=±1, M²=1/15. The regular function takes value 1/50, which is not square in Q(√170,√15), whose nontrivial rational squareclasses are 170,15,102. Hence j=2 or 4, corresponding to degrees k=4 or 8.

Let H₁=Y'/H with the derivative in t. It has no poles on the punctured line since a root of H divides Y' to at least the same multiplicity. At t=0 it has pole order one. At infinity its order is k/2−1. Hence H₁=l(t)/t, where l has exact degree k/2. The differential identity is D(Y')²=H₁²(Y²−1). At a zero of G=1+zX, z≠0 and Y−J vanishes to the same multiplicity, for J=(51z−100)/(49z). Thus any multiplicity m≥2 contributes at least m−1 to the zero order of
    50 D (z')² − H₁² z²(z−1)(z−50).
Writing z=P/(K₁ t²), K₁=48·34² and P=(t²−119)²−34²t², the numerator after multiplying by K₁⁴t¹⁰ is
    50 K₁² D t⁴ (tP'−2P)² − l² P²(P−K₁t²)(P−50K₁t²).
Its degree is k+16 because the first summand has degree at most k+12. The sum of the excess multiplicities m−1 is therefore at most k+16. The square hypothesis allows at most eight distinct odd zeros of G, all above z=1,50. Since G has exactly 2d+4 zeros, counted with multiplicity, on the punctured line, 2d+4≤2(k+16)+8 gives d≤k+18≤26.

## Two expansions

Write Y=y/t^d and H=h/t^d. The degrees of y,h are 2d and 2d−k/2. The identity becomes y²−D h²=t^(2d). Fix the square root of D with monic leading term at infinity by choosing the sign of h. At 0 its square root starts with ±119^(j/2), giving the two relative signs that the code handles. The coefficients of t^i in h√D at infinity and in the signed h√D at zero must match for 1≤i≤2d−1. These homogeneous linear equations, with rational coefficients, determine h up to a scalar. Indeed their numerator y is fixed by the common middle terms, its top from infinity and its constant from zero. Its norm then has degree ≤2d and zero of order ≥2d at 0. If two solutions existed, canceling their value of h at 0 would force the norm divisible by t^(2d+1) and hence zero, contrary to nonsquare D.

The script uses full rank modulo 1000000007 to certify zero kernels, and computes exact rational nullspaces when needed. A previously found solution provides its powers at multiples of its degree, after verifying the precise polynomial norm. Rational normalization is allowed when the attained constant norm is a square in K. For rational constants this means squareclass 1 or 170. Galois descent tests the coefficients under t↦−119/t and √170↦−√170. Each of the resulting 202 rational signed expressions is tested exactly at points of the base conic; a nonsquare value of a regular function disproves a square identity. Only one survives, and a polynomial identity identifies it with (z−51)/50. Rows with nonzero modular rank deficit are never discarded without an exact nullspace or a previously verified spanning power.

## Rational sections at positive Pell values

This classification also applies to any rational section with integer X on infinitely many points of the positive integral sequence. Over K write X=A(t)/(t^j B(t)) in lowest terms with integral coefficients after fixed constant scaling and B(0)≠0. At each integral t=17L+6√170 M in this sequence, integrality of X implies the integral algebraic number B(t) divides A(t), up to a fixed scalar. Bézout for A,B now bounds the absolute norm of B(t) by a fixed nonzero constant. Yet t tends to positive infinity and its conjugate is −119/t; the norm divided by t^deg B tends to the nonzero product of the leading coefficient with the conjugate constant coefficient. Hence B is constant. X is Laurent and therefore regular on the affine conic. This last deduction assumes F(X) is a square in the function field. Isolated integer values of other rational expressions remain possible.

Run python conic.py to reproduce conic.json. The original six-input problem is open.
