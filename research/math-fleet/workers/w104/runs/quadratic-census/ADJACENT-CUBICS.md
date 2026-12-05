# Effective six-point exclusions for adjacent cubic support and higher weights

Suppose n is even and f(x)=x^(2^k+3) on GF(2^n), with k≥2. If n≥6k+2, then some derivative fiber has size at least six. This excludes growing non-antipodal cubic exponents as well as each fixed exponent for sufficiently large n.

The same argument applies without a binary-weight hypothesis. Write d≥7 for a positive integer congruent to 3 modulo 4 in the set M of Aubry, Herbaut and Voloch, D=d−1, and Q=2^n. A sufficient bound for a six-point fiber of x^d is

    √Q ≥ 10+2(D−5)(D−2)(D−4).

Their roots-of-unity test in Proposition 3.11 decides membership in M. Proposition 5.2(ii) includes all d=2^k+2^s+1 for k>s≥1, so in particular the adjacent case s=1. Their Theorems 5.3 and 5.5 prove the stronger value d−1 for each fixed eligible d once n is sufficiently large. Here we use only three pairs of roots to get an explicit field-size bound. [Aubry, Herbaut and Voloch, *Maximal differential uniformity polynomials*, Sections 3–5](https://arxiv.org/pdf/1708.01940)

## A regular splitting field

Put F=GF(Q) and H(X)=(X+1)^d+X^d, a separable polynomial of degree D. The symmetry under X↦X+1 gives H(X)=G(X²+X), with G∈GF(2)[Z] monic of degree D/2. More explicitly the same construction for increment α satisfies G_α(α²Z)=α^d G(Z), by homogeneity of a monomial and the formula (αX)²+α(αX)=α²(X²+X). Theorem 3.9 provides Morse increments for sufficiently large auxiliary fields when d∈M. Scaling by such a nonzero increment implies the particular G is Morse over the algebraic closure. For d=7 this also follows immediately from G(Z)=1+Z+Z³: the sole critical point is one, with nonzero second Hasse derivative there.

Let t be transcendental over F. Proposition 4.1 of the cited paper gives a regular splitting field for G(Z)−t. Proposition 4.6 gives regularity for the full splitting field Ω of H(X)−t if the Artin–Schreier equation x²+x=b₁/b₀ has a solution in F, where b₀ and b₁ are the leading and next coefficients of G. Both coefficients are binary and b₀=1. Even n ensures F contains GF(4), which solves that equation for either possible right side. Thus Ω/F(t) is regular in the sense that F is algebraically closed in Ω. In particular any intermediate function field is geometrically integral over F since F is perfect.

## A three-root curve

Choose generic roots x,y,z of H(X)−t from three different pairs under X↦X+1. There are D/2≥3 pairs since the generic fiber is separable. The intermediate field F(x,y,z) contains t=H(x), has transcendence degree one and has F as its full field of constants. Its affine image in three-space is therefore a geometrically irreducible curve over F.

To bound the genus, remove the compulsory diagonal components at the outset. Use the two polynomials

    K(X,Y)=(H(X)+H(Y))/((X+Y)(X+Y+1)),
    J(X,Y,Z)=(K(X,Z)+K(X,Y))/((Z+Y)(Z+Y+1)).

Because H(Y+1)=H(Y) and the two denominator factors are swapped by this translation, K is a polynomial invariant under Y↦Y+1. Thus J is also a polynomial. Their total degrees are A=D−2 and B=D−4; they are monic in Y and Z, respectively. Three generic representatives from different pairs satisfy both equations. Conversely, over a generic X, K has exactly the distinct roots of H(Y)=H(X) apart from X,X+1. With such a Y, J has exactly these roots apart from Y,Y+1. Every generic fiber of the two equations therefore consists of distinct points.

Work over the algebraic closure to estimate genus. Homogenize these two equations in projective three-space. At infinity, X=0 forces Y=0 and then Z=0 by their monic highest terms, so all points at infinity have X≠0. Setting X=1 leaves only finitely many Y,Z by the monic equations. On the affine chart, the equations are finite over the X-line. Thus their projective intersection has dimension one, is a complete intersection of degrees A,B, and has no component at infinity. Each component dominates the X-line because every fiber is finite. The generic separability just shown gives generic reducedness, and a complete intersection has no embedded components, hence the whole curve is reduced.

This projective complete intersection is connected and has arithmetic genus

    p_a=1+AB(A+B−4)/2=1+(D−5)(D−2)(D−4).

These standard complete-intersection formulas also follow from the Koszul resolution of the two homogeneous equations in projective three-space. Since the curve is reduced and connected, the normalization formula for arithmetic genus gives p_a at least the sum of the genera of its irreducible components. Indeed a singular point with r branches has delta invariant at least r−1, and connectedness forces the total branch count correction to be at least the number of components minus one. Our three-root component therefore has degree δ≤AB and normalization genus g≤p_a.

Hasse–Weil gives at least Q+1−2g√Q rational points on that normalization. Delete the hyperplane at infinity and the six affine collision hyperplanes X=Y, X=Y+1 and the analogous pairs X,Z and Y,Z. None contains this component by its choice of generic roots. Each cuts a divisor of degree δ, so their pullbacks remove at most 7δ points. A remaining rational point supplies three disjoint pairs and hence six equal derivatives.

If S=√Q≥2p_a+8, the lower bound is at least 8S+1>7δ. For d=2^k+3 put V=2^k≥4. Then p_a=1+(V−3)V(V−2) and δ≤V(V−2). At n≥6k+2 we have S≥2V³≥2p_a+8, proving the claimed field-size bound.

## The exponent seven at the endpoint

For d=7 and three chosen pairs there is a linear relation among x,y,z. The three associated roots U=x²+x, V=y²+y, W=z²+z of the monic cubic G(Z)−t have U+V+W=0. Thus x+y+z is binary, and the chosen component lies in one of the two planes Z=X+Y or Z=X+Y+1. Within this plane it also satisfies K(X,Y)=0. This polynomial is monic in Y of degree four and does not vanish identically on the plane. The three-root component has degree at most four and its normalization genus at most three. The same seven deleted hyperplanes remove at most 28 points. Thus Q+1−6√Q>28 whenever √Q≥16. This proves a six-point fiber in every even n≥8. At n=6, every x∈GF(8) outside 0,1 gives (x+1)^7+x^7=0, providing six distinct inputs. The sixth and all larger even dimensions are therefore covered for exponent seven. Since H has degree six, the resulting uniformity is exactly six throughout.

## A dimension-independent elementary screen

For this adjacent cubic one has the exact factorization

    H(x)+1=(x²+x+1)(x^(2^k)+x).

Thus in even dimension the full derivative fiber above one is the union of GF(2^g) and the two nonbinary elements of GF(4), with g=gcd(n,k). Its size is 2^g when g is even and 2^g+2 when g is odd. All choices with g≥3 are excluded even when k grows beyond the field-size threshold.
