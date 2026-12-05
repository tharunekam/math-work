# Sextic extensions with the conjugate inverse on the cubic ground field

Let Q=2^g, with g a positive even integer, q=Q³, and L=GF(Q⁶). Normalize the exponent to one modulo q+1. If its ground-field exponent modulo q−1 is either −Q or −Q², its differential uniformity is at least six. The obstruction holds for every even g. The two exponents are inverse permutations, since their residue products are Q³ on the ground group and one on the unit circle.

## A sextic witness from two binary traces

Write K=GF(Q³), E=GF(Q²) and k=GF(Q). Fix a primitive cube root ω in k and a noncube ℓ in k. In K take T³=ℓ, and choose the labeling of ω so that T^Q=ω T. This amounts to ω=ℓ^((Q−1)/3). The variables s and n below belong to k. The equation z²+s z+n=0 has its roots in E outside k precisely when s≠0 and Tr(n/s²)=1. Such z has relative trace s and norm n.

Let d be one on the unit circle and −Q on the ground group. Write N=N_{L/K}. Its squared power map on nonzero inputs has the expression
```
F(x)=x^(2d)=x²/(N(x) N(x)^Q)=x² N(x)^(Q²)/N_{L/k}(x).
```
Indeed the first two exponents agree on the relatively prime orders q−1 and q+1. For a=αT+βT² with α,β in k, put b=a^(Q²) and x=a+z. Then
```
F(a+z)=(a²+z²)(b²+s b+n)/D(n),
D(n)=N_{K/k}(a²+s a+n).
```
Write δ=s+1, and exclude s=0,1,ω,ω². The step z↦z+1 changes n to n+δ. If D(n+δ)=D(n), the numerator of F(x)+F(x+1), modulo E, equals δ a²+s b+b². Its two nonconstant coordinates vanish precisely when
```
(s+ω)ℓ β²=s ω² α,       (s+ω²)α²=s ω β.
```
Thus choose α,β by
```
α³=s³ω/[ℓ(s+ω)(s+ω²)²],       β=(s+ω²)α²/(sω).
```
For a²+s a=A T+B T² one has A=sδ α/(s+ω), B=δ α²/ω. The monic cubic D(n) has no quadratic term and has linear coefficient
```
S=ℓ A B=s⁴δ²/(s²+s+1)².
```
This follows by expanding the three conjugates or cubing A T+B T². Hence D(n)=D(n+δ) precisely when u=n/δ solves u²+u=1+S/δ². Set P=s²+s+1. This Artin–Schreier equation is soluble just when Tr(f)=0 for f=(s+1)/P, using absolute-trace invariance under squaring. For either possible u one has
```
Tr(n/s²)=Tr((1/s+1/s²)u)=Tr((u²+u)/s²)=Tr(h),
h=1/s+s/P.
```
Thus Tr(h)=1 provides z in E outside k. The cubic equation for α is soluble if θ³=ω(s+ω²)/[ℓ(s+ω)] is soluble, since the omitted factor is the cube of s/(s+ω²).

For these choices the derivative of the square F belongs to E, and so does that of x^d, since E is closed under square roots. Its three Q²-Frobenius conjugates yield one common derivative value. The three conjugates of x are distinct because a has degree three, and no conjugate can equal x+1, since the Q²-Frobenius has odd order three on L. Together with the increment-one partners this gives six distinct original inputs.

## Existence for every even g at least ten

Use the equation θ³=ω(s+ω²)/[ℓ(s+ω)] to parametrize s as a rational function on the projective θ-line. This is a degree-three map totally ramified at s=ω,ω², unramified elsewhere. Remove the geometric fibres over s=0,1,ω,ω²,∞. At most 11 geometric points are removed.

The Artin–Schreier double cover attached to f(s(θ)) has two geometric poles of odd order three, and hence genus three. Each of h(s(θ)) and (f+h)(s(θ)) has those two poles and also three simple poles over zero, hence genus six. Indeed f+h=1/s+1/P, so none of the poles cancels. For an Artin–Schreier double cover in characteristic two with odd pole orders m_i the genus is (Σ(m_i+1)−2)/2, by Riemann–Hurwitz. The odd poles also prove geometric connectedness. A rational pole is totally ramified and contributes one point. By the Hasse–Weil bound the complete nonpole sum of (−1)^Tr(G) has absolute value at most 2 genus(G) √Q. Restriction to our common domain changes each sum by at most 11.

Let C be the number of allowed rational θ satisfying Tr(f)=0 and Tr(h)=1. Summing (1+χ(f))(1−χ(h)), where χ(v)=(−1)^Tr(v), proves
```
4C ≥ Q+1−11−2(3+6+6)√Q−33 = Q−43−30√Q.
```
This is positive for Q≥1024. Thus every even g≥10 has a witness by the explicit construction above. The argument uses the usual Hasse–Weil curve bound and the Artin–Schreier genus formula. An exposition of the latter is Pries and Zhu, The p-rank stratification of Artin–Schreier curves, Section 2.

## The four smaller even exponents

The files degree12-binary.json, degree24-binary.json, degree36-binary.json and degree48-binary.json contain six original inputs for each of the two normalized exponents, for g=2,4,6,8 respectively. Their independent binary-polynomial replay checks irreducibility, the CRT projections, the six distinct inputs, all derivative equations, and the inverse exponent relation. The degree-36 certificate transports the existing original GF(2³⁶) residual with normalized pair (131071,32) into a binary polynomial basis and then into both requested orientations. The degree-12 certificate comes from direct enumeration. The degree-24 and degree-48 pairs use the construction above.

    python3 verify_binary.py degree12-binary.json degree24-binary.json degree36-binary.json degree48-binary.json

The complete dimension-96 application is recorded in DEGREE96.md. This universal result excludes the two indicated exponent classes for each even g. General exponents in GF(Q⁶) have additional possibilities.
