# All polynomial marks on the two-input family

Let s be an indeterminate, T=2s²−1 and V=2T−1. The three coefficients are T−1,V,2T²−1. For these polynomials the **only eventually positive N∈Q[s]** for which

    (1+(T−1)N)(1+VN)(1+(2T²−1)N)

is a square in Q(s) are N=1 and N=2T+1. They give positive integral marks on every integer s≥2. Their roots are 2T² and 4sT²V, respectively. N=0 also gives a square but is excluded by positivity. The theorem classifies polynomial identities, without bounding isolated integer fibers or rational functions with a denominator.

### Forcing the square classes

Write A=1+(T−1)N, B=1+VN, C=1+(2T²−1)N. All have positive leading coefficients for eventually positive N, and none is identically zero. Any common root of two factors has N nonzero there and requires equality of the corresponding coefficients. Consequently A and B can meet only at T=0, A and C only at T=0 or T=1/2, and B and C only at T=0 or T=1. Over Q[s], T and V are irreducible quadratics, and T−1=2(s−1)(s+1). Since the product is square, every odd prime factor of A or B must be one of its allowed common factors. We can write

    A=T^e V^f P²,     B=μ T^g (s−1)^h(s+1)^j Q²

with exponents zero or one and P,Q∈Q[s]. The square-class scalar in A has been absorbed using A(1)=T(1)=V(1)=1. The scalar μ is positive by the leading coefficients. The degree of A is even, so deg N and deg B are both even; hence h=j. At s=√3/2 one has B=1, T=1/2, s²−1=−1/4. Positivity rules out h=j=1. Therefore μ2^(-g) is a square in Q(√3). A positive rational square in this extension has square class 1 or 3 over Q, as follows by squaring p+q√3 and comparing the √3 coefficient. The leading coefficient of B thus has rational square class 1 or 3, because it is μ2^g times a square. On the other hand its leading coefficient is twice that of A, whose class is 2^e. This forces e=1 and μ2^(-g) to be a rational square. Rescale Q to obtain

    A=T V^f P²,    B=(2T)^g Q².

In particular N=1+T R for a polynomial R∈Q[s]. Reduction modulo T gives

    A/T ≡ 1−R,       B/T ≡ 2−R,       C/T ≡ −R.

The quotient ring Q[s]/(T) is the real quadratic field Q(√2), and V≡−1 there. If g=0 then B is square and divisible by T, so T²|B and R≡2. Hence A/T≡−1= (−1)^f P² modulo T, forcing f=1. If g=1, A and B both have odd T-multiplicity. The square-product hypothesis makes the multiplicity of T in C even, and C is divisible by T; thus T²|C and R≡0. Now A/T≡1=(−1)^f P² forces f=0. This proves f=1−g.

### A polynomial Pell lemma

For either of the two degree-four polynomials D used below, the equation Y²−D Z²=1 has an explicit solution (Y₀,2) with deg_s Y₀=2 and positive leading coefficient. Each D has positive square leading coefficient and is not a square polynomial. All its rational polynomial solutions have Y=±T_m(Y₀) for an integer m≥0, where T_m denotes the usual Chebyshev polynomial of the first kind.

To see this, take the square root of D with positive leading term in the Laurent series field Q((s⁻¹)). For each norm-one unit U=Y+Z√D with polynomial Y,Z, the degree at infinity is an integer, is additive under multiplication, and changes sign under inversion Y−Z√D. A unit of degree zero and its inverse both have degree zero, so Y, their half-sum, is constant; and Z, their half-difference divided by √D, is zero. Thus the degree-zero units are ±1. If a unit has positive degree then its half-sum with its inverse shows that its degree is exactly deg Y. A nonconstant solution satisfies deg Y=deg Z+2≥2 by comparing leading terms in its norm equation. The unit Y₀+2√D has degree two. The image is a subgroup of Z containing 2 and excluding 1, so equals 2Z. Every unit is therefore a signed integral power of the explicit one. Taking half the sum of a power and its inverse gives the Chebyshev formula, including m=0.

### The two resulting equations

The defining factors always satisfy V A−(T−1)B=T.

* If g=1, then A=T P² and B=2T Q², so V P²−(V−1)Q²=1. Set Y=2VP²−1 and Z=2PQ. Then Y²−V(V−1)Z²=1 with Y₀=2V−1, since Y₀²−4V(V−1)=1. The quartic D=V(V−1) has distinct roots in s. At T=1, V=1 and P²=1, so Y=1 and the Chebyshev sign is positive. Modulo T, R≡0 and P²≡1, so Y≡−3 and Y₀≡−3. It follows that T_m(−3)=−3. Since |T_m(3)| increases strictly with m≥0, this forces m=1. Thus P²=1 and N=(T−1)/(T−1)=1.

* If g=0, then A=T V P² and B=Q². T divides Q, so Q=T Q₁ with Q₁∈Q[s]. Now (VP)²−T(T−1)Q₁²=1 with Y=VP and Y₀=V, since V²−4T(T−1)=1. The quartic D=T(T−1) has distinct roots in s. Thus Y=±T_m(V). The factor V|Y forces m odd (including exclusion of m=0). Solving for N gives

      N=[T T_m(V)²/V−1]/(T−1).

  This is a polynomial in T: the odd polynomial T_m(V) is divisible by V, and at T=1 the numerator vanishes. Its degree in T is 2m−1. The entire radicand belongs to Q[T], and its square in Q(s) implies that C/(T V) is square there because A=T V P² and B=Q². But C/(T V) has odd degree 2m−1 at infinity in T, and cannot already be a square in Q(T). By the quadratic extension Q(s)=Q(T)(√(2(T+1))), it must equal 2(T+1) times a square in Q(T) (compare coefficients after squaring in the quadratic basis). At T=−1 the denominator T V is nonzero, so C(−1)=0 is necessary by odd valuation and polynomiality. As 2T²−1=1 there, this says N(−1)=−1. The formula for N gives T_m(−3)²=9, forcing m=1. This yields N=2T+1.

For completeness, T_0(3)=1, T_1(3)=3, and T_{m+1}(3)=6T_m(3)−T_{m−1}(3) gives strict growth inductively. Parity gives T_m(−3)=(−1)^m T_m(3). The two positive examples verify sufficiency directly.

A rational function N∈Q(s) with a nonconstant reduced denominator takes integer values at only finitely many integers s. Indeed divide it as H(s)+E(s), H∈Q[s], with E a nonzero proper rational function tending to zero. Values of H at integers lie in (1/d)Z for a fixed d. Once 0<|E(s)|<1/d the sum cannot be integral. It follows that among **rational square sections**, the same two marks are the only ones positive and integral at infinitely many positive integer parameters. This does not assert that a polynomial whose radicand is generically nonsquare cannot yield infinitely many square specializations.
