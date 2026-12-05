# A primitive quartic construction for a 2q+2-site empty arc

For every sufficiently large prime power q there is a q-mark integer Sidon set in [1,(q−1)²−4]. We prove this by finding a translate of a quadratic Bose ruler of modulus q²−1 with at least 2q+2 consecutive empty sites. The result concerns full-cardinality crops of these finite-field rulers. The full two-sided estimate in Erdős 30 remains open.

## From a shorter gap to three forced interior points

Write F=F_q, E=F_{q²}, M=q²−1, x primitive in E, y=x^q, t=x+y and n=xy. The Bose set of exponents with Tr(x^j)=1 is Sidon of size q. Its translates give all phases z≠0 by replacing the condition with Tr(z x^j)=1. Any nonzero affine line of the quadratic F-plane has this form, after scaling the phase. The previously derived one-omission coefficient in bose-exceptional-curve.md gives at least 2q−1 empty sites provided
`G=t³−5nt+n+n² ≠ 0`. It applies for q>3.

Impose the symmetric quartic
`F(x,y)=nt²−n²−n−t=x³y+x²y²+xy³−xy−x−y=0`.
Suppose the longest empty arc has m sites, with 2q−1≤m≤2q+1. Rotating the adjacent occupied endpoints to exponents 0 and m+1 gives an affine line containing 1 and x^(m+1), but no x^j for 0<j<m+1. For k=0 or 1 the endpoint x^(2q+k) equals x^k y². If we choose a middle exponent aq+b, the determinant testing collinearity with 1 is
`(x^k y²−1)(y^b x^a−1)−(y^k x²−1)(x^b y^a−1)`.
For (k,a,b)=(0,1,2) and (1,0,2), expansion gives the same polynomial −(x−y)F(x,y). The corresponding middle exponents q+2 and 2 lie strictly between the endpoints. For the remaining endpoint exponent 2q+2, the three elements 1, x^(q+1)=n and x^(2q+2)=n² belong to F; they are distinct when q>3 since n has order q−1. Thus all three candidate maximal gaps are impossible. Deleting 2q+2 empty sites and rotating the first surviving site to 1 gives the stated integer Sidon set.

## The curve and its boundary

Use the two-dimensional torus T=Res_{E/F} G_m, whose F-rational points are E×. Over the algebraic closure K the two split coordinates x,y have Frobenius action (x,y)↦(y^q,x^q). The symmetric polynomial descends to this F-form, whose F-points have y=x^q. Let C denote its smooth projective geometric normalization; the descent and the map to the plane extend to C by uniqueness of the normalized completion.

On the torus put r=x/y and u=1/y. The quartic becomes
`(r+1)u³+r u²−r(r²+r+1)=0`.
As a cubic in u this is Eisenstein at r=0 over K[r] localized at (r). Its coefficients have no nonconstant common factor. This proves geometric irreducibility of the quartic over all characteristics, including 2 and 3. A plane quartic has geometric genus at most three.

Let P=[1:0:0] and Q=[0:1:0]. At P, in coordinates Y,U with X=1, the local equation is
`Y+Y²+Y³−YU²−(1+Y)U³=0`.
The Y-derivative is 1 there. Thus U is a uniformizer and Y has order 3, so the valuations of the affine coordinates (x,y) are (−1,2). At Q they are (2,−1). The affine coordinate axes meet the curve only at its smooth origin (the two derivatives there are −1). Let U₀ be C with the poles and zeros of x,y removed. There are at most five deleted geometric places: one above the smooth origin, and at most four above the line at infinity, counted on C by the degree-four pullback hyperplane divisor. This argument includes any splitting of singular plane points. The map U₀→T is defined on every remaining place, even when its image is a singular affine point.

## Geometrically connected Lang covers

For every prime ℓ|M the function x y^q is not an ℓth power in K(C). Its valuations at P,Q are −1+2q, 2−q. If both vanish modulo ℓ, then ℓ=3 and q≡−1 (mod 3). In this case x y^q differs from r=x/y by a cube. The cubic field extension K(C)/K(r) has degree 3 by Eisenstein. If r were a cube it would equal K(r^(1/3))/K(r). The latter extension is unramified at any nonzero finite r. Let ω be a primitive cube root of unity in K. The plane coordinates r=ω,u=0 are nonsingular: the r-derivative there is −ω(2ω+1)≠0, as the characteristic is not 3. The coefficient of u² there is ω≠0. The local equation therefore makes u a uniformizer and r−ω have order exactly 2, contradicting the proposed unramified extension. This also works in characteristic 2.

The Lang map Frob−1 on T is an étale cyclic cover with deck group T(F)=E×. In split coordinates it sends (v,w) to (w^q/v,v^q/w). Elimination gives v^M=x y^q. For each squarefree d|M, its quotient by the unique subgroup of order M/d has geometric function field obtained by adjoining a dth root of x y^q. The preceding prime-by-prime criterion and Kummer theory give a geometrically connected degree-d cover of C. The quotient is defined over F, because every deck transformation is rational and the subgroup is characteristic. The smooth completion C_d has genus g_d with 2g_d−2≤d(2g−2+5)≤9d by tame Riemann–Hurwitz. All possible ramification lies over the deleted places; d is coprime to the characteristic.

For s∈U₀(F), Frobenius on the Lang fiber over its image acts by translation by that image in E×. Hence in the quotient fiber it is translation on E×/(E×)^d. There are exactly d rational lifts when the image is a dth power, and zero otherwise. If A_d counts such s, Hasse–Weil on C_d and at most 5d deleted points give
`|A_d−q/d| ≤ (9+2/d)√q + 5+1/d ≤ 11√q+6.`

Möbius inversion now bounds the count of s with primitive image below by
`q φ(M)/M − 2^ω(M)(11√q+6)`. The resultant in n of F and G is
`t²(t−2)(t⁴−2t³−5t²−12t+2)`, nonzero in every characteristic. Thus G is not identically zero on the quartic. It has at most sixteen zeros on the normalization: its degree in x,y is at most four and the pole divisor is bounded by four times the degree-four hyperplane at infinity. Subtracting sixteen preserves a positive lower bound for sufficiently large q. Indeed 2^ω(M)=M^o(1) by bounding the finite set of small primes separately, and φ(M)/M≥2^(−ω(M)). The bound is uniform in the characteristic.

## Finite checks

The accompanying script computes in actual fields and enumerates every trace/norm pair on the quartic outside G=0 for the listed prime powers. For every primitive such pair it directly checks all three determinant identities at the prescribed exponents, constructs the q exponents of the affine line, and checks their maximum empty arc. The verifier specifies the base-field encoding used in the output. If no generator survives on this quartic, the script searches the full quadratic family. For q=4 the best such arc has length 7, below 2q+2. For q=7,8,9 the quartic has no permitted generator; their unrestricted best arcs have lengths 19,25,32. These finite exceptions to a method are consistent with the sufficiently-large assertion.

The short-gap input uses the existing quadratic Bose construction and the polynomial gap observation credited in grid-sharpness.md. The newly derived quartic, arithmetic sieve, and finite computations are mathematical research on the prize problem; the geometric argument in this file has not been compiled in Lean.
