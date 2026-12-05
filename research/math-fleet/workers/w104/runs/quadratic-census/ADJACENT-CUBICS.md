# Effective six-point exclusions for adjacent cubic support and higher weights

Suppose n is even and f(x)=x^(2^k+3) on GF(2^n), with k≥2. If n≥8k+4, then some derivative fiber has size at least six. This excludes growing non-antipodal cubic exponents as well as each fixed exponent for sufficiently large n.

The same argument applies without a binary-weight hypothesis. Write d≥7 for a positive integer congruent to 3 modulo 4 in the set M of Aubry, Herbaut and Voloch, D=d−1, and Q=2^n. A sufficient bound for a six-point fiber of x^d is

    √Q ≥ D⁴+8.

Their roots-of-unity test in Proposition 3.11 decides membership in M. Proposition 5.2(ii) includes all d=2^k+2^s+1 for k>s≥1, so in particular the adjacent case s=1. Their Theorems 5.3 and 5.5 prove the stronger value d−1 for each fixed eligible d once n is sufficiently large. Here we use only three pairs of roots to get an explicit field-size bound. [Aubry, Herbaut and Voloch, *Maximal differential uniformity polynomials*, Sections 3–5](https://arxiv.org/pdf/1708.01940)

## A regular splitting field

Put F=GF(Q) and H(X)=(X+1)^d+X^d, a separable polynomial of degree D. The symmetry under X↦X+1 gives H(X)=G(X²+X), with G∈GF(2)[Z] monic of degree D/2. More explicitly the same construction for increment α satisfies G_α(α²Z)=α^d G(Z), by homogeneity of a monomial and the formula (αX)²+α(αX)=α²(X²+X). Theorem 3.9 provides Morse increments for sufficiently large auxiliary fields when d∈M. Scaling by such a nonzero increment implies the particular G is Morse over the algebraic closure. For d=7 this also follows immediately from G(Z)=1+Z+Z³: the sole critical point is one, with nonzero second Hasse derivative there.

Let t be transcendental over F. Proposition 4.1 of the cited paper gives a regular splitting field for G(Z)−t. Proposition 4.6 gives regularity for the full splitting field Ω of H(X)−t if the Artin–Schreier equation x²+x=b₁/b₀ has a solution in F, where b₀ and b₁ are the leading and next coefficients of G. Both coefficients are binary and b₀=1. Even n ensures F contains GF(4), which solves that equation for either possible right side. Thus Ω/F(t) is regular in the sense that F is algebraically closed in Ω. In particular any intermediate function field is geometrically integral over F since F is perfect.

## A three-root curve

Choose generic roots x,y,z of H(X)−t from three different pairs under X↦X+1. There are D/2≥3 pairs since the generic fiber is separable. The intermediate field F(x,y,z) contains t=H(x), has transcendence degree one and has F as its full field of constants. Its affine image in three-space is therefore a geometrically irreducible curve over F. It is a component of H(X)=H(Y)=H(Z): these equations have dimension one, being finite over the X-line since H is monic. The projective curve has degree δ≤D² by Bézout. In fact the two degree-D homogenizations have only finitely many common points at infinity, given by X^D=Y^D=Z^D, so they have no common component of dimension two there either.

The normalization has genus at most (δ−1)(δ−2)/2, by the usual plane genus bound after generic birational plane projection over the algebraic closure. Hasse–Weil therefore gives at least Q+1−(δ−1)(δ−2)√Q rational points. Delete the hyperplane at infinity and the six affine collision hyperplanes X=Y, X=Y+1 and the analogous pairs X,Z and Y,Z. None contains this component by its choice of generic roots. Each hyperplane cuts a divisor of degree δ, so their pullbacks remove at most 7δ points of the normalization. A remaining rational point supplies three disjoint rational pairs, hence six equal derivatives.

If S=√Q≥D⁴+8, the lower bound exceeds 8S, which exceeds 7δ for D≥6. More generally for d=2^k+3, k≥3, one has D=2^k+2≤(5/4)2^k. For n≥8k+4 one has S≥4·2^(4k)>D⁴+8. For k=2 and n≥20, S≥1024 and D=6. Although 1024 < 6⁴+8, the exact genus bound with δ≤36 gives Q+1−(δ−1)(δ−2)√Q, which is still negative at this endpoint. Instead use the special fact below for k=2.

## The exponent seven at the endpoint

For d=7 and three chosen pairs there is a linear relation among x,y,z. The three associated roots U=x²+x, V=y²+y, W=z²+z of the monic cubic G(Z)−t have U+V+W=0. Thus x+y+z is binary, and the chosen component lies in one of the two planes Z=X+Y or Z=X+Y+1. Within this plane it also satisfies H(X)=H(Y). Consequently its degree is at most six: the latter equation is nonzero on the plane and has degree six. Its normalization has genus at most ten. The same seven deleted hyperplanes remove at most 42 points. Thus Q+1−20√Q>42 whenever √Q≥32. In particular the stated n≥20 bound holds for k=2 (indeed even n≥10 suffices).

## A dimension-independent elementary screen

For this adjacent cubic one has the exact factorization

    H(x)+1=(x²+x+1)(x^(2^k)+x).

Thus in even dimension the full derivative fiber above one is the union of GF(2^g) and the two nonbinary elements of GF(4), with g=gcd(n,k). Its size is 2^g when g is even and 2^g+2 when g is odd. All choices with g≥3 are excluded even when k grows beyond the field-size threshold.
