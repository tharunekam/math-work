# A finite-polynomial Wick calculus for permanent and cofactor comparisons

This route derives the W853 signed Wick identities, positivity transfers and homogeneous polynomial norm bounds using only multivariate polynomials, finite sums, one elementary limit and ordinary matrix Gram factorizations. It covers the coefficient-level stochastic-permanent and natural-cofactor calculations. Bounds on specific diagram contractions, spectral estimates and numerical interval certification are additional parts of the original proof.

## A positive functional on pointwise nonnegative polynomials

On polynomials in m complex coordinates g and their conjugates define the linear functional W on monomials by
```
W(g^α conjugate(g)^β) = 0                   if α ≠ β,
                       = ∏_i α_i!           if α = β.
```
For any fixed degree bound K choose a primitive qth root of unity with q>2K. Average over all arrays of independently and uniformly chosen qth roots ζ_ij for 1≤i≤m, 1≤j≤M, and evaluate the polynomial at G_i=M^(−1/2)Σ_j ζ_ij. Different coordinates factor exactly. Multiplying all phases in one coordinate by a common qth root implies the averaged monomial vanishes whenever that coordinate's holomorphic and antiholomorphic counts differ.

For matching univariate degree k the average equals
```
M^(−k) Σ_(r₁+…+r_M=k) binom(k;r₁,…,r_M)².
```
Expansion and finite root-of-unity orthogonality give this identity; the integer counts are <q. For M≥k retain the terms with k distinct slots to get the lower bound k!(M)_k/M^k. For the upper bound use binom(k;r)≤k! and sum the other multinomial factor to obtain k!. These bounds converge to the same number as M tends to infinity. Finite sums now show that W(f) is the limit of the finite evaluations for each polynomial f. Consequently W takes a real nonnegative value on any polynomial which is pointwise real and nonnegative on all of ℂ^m. This last property also transfers pointwise polynomial bounds whose difference lacks a provided sum-of-squares decomposition. If the evaluations concern a range of linear maps rather than all vectors, compose the claimed inequality with those linear maps.

## Crossed signed kernels and omitted sets

For linear forms U_i,V_j, let B_ij=Σ_s U_is conjugate(V_js). An expansion of monomials gives
```
W(∏_{i=1}^k U_i(g) conjugate(V_i(g))) = per(B).
```
For a pair of assigned coordinate words with histogram α on both sides, there are exactly ∏α_s! bijections of their positions matching identical coordinates. This is precisely the multiplicity in the permanent. No positivity or symmetry of B is required. In particular simultaneous unitary changes of all form vectors preserve W on the resulting polynomials.

When B is real symmetric and C±B are positive semidefinite, the symmetric block matrix with diagonal blocks C and off-diagonal blocks B is positive semidefinite by adding and subtracting the two block coordinates. Take a Gram factor of it. The first and second groups of resulting real forms have marginal Grams C and cross Gram B. This includes C=|B|. A common positive-semidefinite natural component may be supplied by a separate shared set of forms independent of the marked component. If C1=0 the associated coordinate-functions sum to zero as an exact polynomial, since their sum has zero squared Gram norm.

Let J_ij=1/n and S=J−B. For equal-size deletion sets I,J₀ of cardinality r and m=n−r, apply the crossing identity to the forms g₀/√n+U_i and g₀/√n−V_j, using one additional shared coordinate g₀. Independent scalar exponents force equal degrees on both sides. Write e_k^I for the elementary symmetric polynomial of the surviving forms. Then
```
per(S_{Iᶜ,J₀ᶜ})
 = Σ_(k=0)^m (−1)^k (m−k)! n^(−m+k)
               W(e_k^I(U) conjugate(e_k^{J₀}(V))).
```
Multiplication by n^n/n! gives exactly A_(r+k)=n^(r+k)/(n)_(r+k) on the kth term. The factor is indexed by r+k even when the omitted row and column sets overlap. For the full matrix r=0. Cauchy–Schwarz for W follows either by the explicit weighted coefficient inner product on holomorphic polynomials or by positivity of W(|p+sq|²) for complex scalars s.

As an immediate application, for positive-semidefinite C with eigenvalues λ_i and Z=C^(1/2)g, one has W(‖Z‖^(2k))=k!h_k(λ). Unitary invariance reduces this to expanding (Σ λ_i |g_i|²)^k. Thus a pointwise centered-ESP inequality |e_k(z)|²≤c_k binom(n,k)(‖z‖²/n)^k transfers directly to the coefficient bound c_k h_k(C) after the falling-factor multiplication. This recovers the orientation and all factorial factors in the high-degree estimate.

## The bivariate norm and finite Cauchy bounds

For a homogeneous holomorphic polynomial p=Σ_|α|=k p_α z^α set ‖p‖_k²=W(|p|²)/k!=Σ |p_α|²/binom(k;α). For homogeneous p,q of degrees k,l, weighted Cauchy–Schwarz for each coefficient of pq, followed by
```
Σ_(α+β=γ) binom(k;α) binom(l;β) = binom(k+l;γ),
```
gives ‖pq‖_(k+l)≤‖p‖_k ‖q‖_l. For two independent colors apply the same coefficient calculation with the product of both multinomial weights. Different bidegrees are orthogonal. These are precisely the multiplication and orthogonality facts required by the bivariate Newton decomposition. For real positive-semidefinite C, diagonalizing over the reals similarly gives the formal identity
```
W(|Σ_i Z_i²|^(2h))/(4^h (h!)²)
  = [t^h] ∏_j (1−λ_j²t)^(−1/2),
```
since each univariate moment contributes (2j)!/(4^j(j!)²). Thus the positive paired trace recurrence has a direct finite coefficient derivation.

For Cauchy coefficients of any univariate polynomial F of finite degree n take m>n. Exactly
```
[z^j]F(z) = R^(−j)/m · Σ_(ω^m=1) ω^(−j) F(Rω).
```
This gives the usual circle upper bound for each coefficient and, for R>1, the bound max|F(Rω)|/[R(R−1)] on the sum of absolute coefficients beyond first order. It also applies degree by degree to the polynomial remainders. This finite identity suffices for polynomial uses of the complex contour bound; subdivision of any remaining continuous parameter in the scalar envelopes has its own proof.

### Independent finite replay

Run `python3 -I check.py`. The code compares a subset permanent recurrence on the actual integer matrix nS to expansion and contraction of the independent holomorphic coefficients. It checks both endpoints of every omitted-row/column pair up to size two in orders three through seven for positive, indefinite and nonsymmetric crossed kernels. It also calculates the finite phase moments both from explicit words and from independent occupancy recursions. These tests supplement the general argument. The algebraic argument does not by itself certify nonpolynomial Gaussian event estimates in any other proof.
