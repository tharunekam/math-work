# Four recurring inputs on the full conic, uniformly in the prescribed square

For every prescribed L=s² from the construction, exactly four rational functions X(v,w) on w²−mv²=m−1 give a positive integral input at infinitely many accepted Pell indices. They are L, h=(v²−1)/2, H=(w²−1)/2 and (c−3)/2. This allows odd powers of v and w and rational functions with arbitrary denominators. At s=2 it recovers the earlier Fibonacci–Pell classification. [Construction](SquareInputs.md) · [Classification in Q(h)](AllRationalFunctions.md) · [Earlier s=2 calculation](../fixed-one-two-pell-pencil/FourRecurringFibonacciPellInputs.md)

Continue to use k=2+2z/s, m=(z+s)/(z−s), c=k²h²+(k²+2k)h+2k+1. The two points at infinity on the conic are conjugate over Q, because m=(z+s)²/(s²+1) is nonsquare. Any recurring X must be regular on the affine conic. A finite pole would give a curve in the coordinates v,w,X with at least three deleted geometric points and only finitely many integral values by Siegel. Normalization preserves integrality outside finitely many primes by integral dependence. Similarly the double cover given by y²=(1+X)(1+2X)(1+cX) can have no finite odd-order zero for a recurring X. If it is geometrically disconnected there are none. Otherwise an unramified pair of infinities gives four deleted points, whereas ramification at the two infinities and any finite branch gives genus at least one by Riemann–Hurwitz. Ramification is the same at the conjugate infinities. Thus all finite zeros of the target have even order. A constant X already belongs to Q(h).

## A uniform pole bound

A nonconstant regular rational X has the same positive pole order n at both infinities. Over the algebraic closure use a torus parameter T=(w+√m v)/√(m−1), with those infinities at zero and infinity. Then X is Laurent, and c has pole order four at both ends. Put f=4X+3. In f²−1=D U² take D monic, squarefree in T, supported on the nonzero finite roots of (c−1)(c−2), and absorb the leading scalar into U over the algebraic closure. This support assertion follows because 1+X and 1+2X are coprime, and any odd zero of either must be canceled by 1+cX. The orders of f²−1 at both ends are even; D(0) is nonzero, its degree 2e is even and at most 16. U is Laurent with pole order n at zero and leading degree n−e at infinity.

Write a dot for T d/dT. The function S=ḟ/U has no poles on the affine torus by differentiating the norm equation and using gcd(f,U)=1 there. It has order zero at zero and degree e at infinity. Thus S is a polynomial and Dḟ²=S²(f²−1). At a nonzero finite zero of G=1+cX of order a, the identities f=3−4/c and ḟ=4ċ/c² hold to orders a and a−1 respectively. Hence J=2Dċ²−S²c²(c−1)(c−2) vanishes there to order at least a−1. At infinity the second term of J has degree 2e+16, larger than 2e+8 for the first. At zero its pole has order at most 16. Consequently J has at most 2e+32≤48 zeros on the torus, counted with multiplicity. On the other hand G has 2n+8 zeros on the torus and at most 16 distinct zeros of odd order, all lying over c=1 or 2. The sum of a−1 is at least (2n+8−16)/2=n−4. Thus n≤52.

## Integral coordinates and reduction

Use the rational slope r=(w−w₀)/(v−v₀) from (v₀,w₀)=(z,z+2s), put M=r²−m, v=v₀+(2mv₀−2w₀r)/M and w=w₀+r(v−v₀). The two infinities are M=0. Write h=h₀/M² and c=C/M⁴ with polynomial numerators. The point r=∞ has h=(z²−1)/2=s² and c>2; its reductions below also have c distinct from 1,2. The integer parameter k reduces modulo 17 to 5 or 16. Up to simultaneous sign these give (m,v₀,w₀)=(5,3,7) and (7,14,1). Both M are irreducible modulo 17.

Over Q one has f=F/Mⁿ, gcd(F,M)=1, and

    F²−δD U²=M^(2n),    deg F≤2n,    deg U≤2n−(deg D)/2.

Here D is a monic squarefree product from (C−M⁴)(C−2M⁴), δ is a rational square class, and U is polynomial. The degree of D is even since r=∞ is a finite point with no odd zero of f²−1. At c=1 the h-values are −1 and −2/k. At h=−1 the four points are v²=−1, w=±v. At h=−2/k they are v²=1/m, w=±mv. This gives four quadratic rational factors. At c=2 the h-value generates Q(√(3s²+1)) and vw=±z/√(s²+1). These two independent square classes have coprime positive representatives; the first is 13 modulo 16 and the second lies strictly between s² and (s+1)². Each point therefore has degree at least four and has equally many conjugates over either h-value.

All sixteen roots are distinct after reduction at 17, disjoint from M. At c=2 there are four irreducible quadratics, two over each of the h-values. A rational factor reduces with equal multiplicities over these two values: its resultant against h₀−hM² is a scalar times a power of c(h)−2, and its leading coefficient remains a unit since it is coprime to M. This gives the finite mask rule in the verifier. The four c=1 factors are checked directly against the equations for w/v above.

The norm equation splits at M because evaluating its leading pole gives δD a square in Q[r]/M=Q(√m). Since D is a unit at the roots of M after reduction, δ can be represented by a 17-unit, using that Q₁₇(√m) is unramified. For nonconstant D its reduction remains nonsquare in F₁₇(r). Consequently F,U are both 17-integral: clearing a common 17-denominator would otherwise give a nontrivial solution of F̄²=δ̄D̄Ū². For constant D a nonconstant norm-one function requires Q(√δ)=Q(√m). Indeed after adjoining √δ its divisor is supported at the two conjugate infinities, and a nonzero degree-zero divisor supported there requires both points to be rational over that field. Thus δ has the class of m, nonsquare modulo 17, and the same integral argument applies.

The pole order survives reduction. In the expansion at M, choose the square root of δD whose leading value equals ±F/U there. The residue belongs to Q(√m), is a unit at 17, and all Taylor coefficients are 17-integral by the square-root recursion using M and r²=m+M. Then f±(U/Mⁿ)√(δD) has order n on one sheet and order −n on the other, with product one. Reduction of the first series preserves vanishing to order at least n, so its inverse has pole order at least n, which the denominator actually bounds by n. If the reduced F were divisible by M then so would Ū be, contradicting that pole order.

## Two finite conic sieves

For nonconstant D, take δ=1 or 3 modulo 17, representing the two square classes. For each n through 52 and each splitting δD, compute S²≡δD mod M^(2n). Either choice of sign gives the same list of F after changing the sign of U. The exact norm equation forces F≡US mod M^(2n). The complete rational reconstruction with the degree bounds above is short. Apply extended Euclid to M^(2n),S until the first remainder R of degree ≤2n, with multiplier B so R≡BS. The preceding remainder has degree greater than 2n and deg B<2n. For any admissible F,U one has M^(2n) dividing FB−UR, whose degree is strictly less than 4n. Thus R,B are a common polynomial multiple of the coprime pair F,U. The determinant of the Euclidean transformations makes this multiple a divisor of M^(2n); if it were divisible by M, the other Bézout coefficient (R−BS)/M^(2n) would share that divisor with B, impossible. It remains to check the degree of B and the two scalar normalizations of the constant norm R²−δDB² divided by M^(2n).

The second reconstruction constructs directly the columns rʲS mod M^(2n) for 0≤j≤2n−deg D/2. Their coefficients above degree 2n form a matrix over F₁₇. Gaussian elimination gives the complete kernel. Both implementations recover the same normalized F, up to sign. In the constant nonsquare case, after adjoining d=√m the two factors of the norm are torus units. All F are real parts of (a+bd)(r−d)^(2n), for a²−mb²=1 over F₁₇. For every resulting x=X₀/Mⁿ the numerator

    (Mⁿ+X₀)(Mⁿ+2X₀)(M^(n+4)+C X₀)

must be a constant times a polynomial square, since r=∞ is affine and may not be a finite branch. The verifier checks this by exact coefficient comparison. Each residue has 94 nonconstant splitting discriminant choices and 2924 signed candidates in total. Only seven survive. The entries below give the square class of the nonconstant portion of D in Q(r), ignoring rational constant factors and squares.

| Pole order n | Rational D represented by the surviving masks | Survivors per residue |
|---:|---|---:|
| 2 | h+1 | 2 |
| 2 | h+2/k | 2 |
| 4 | c−1 | 1 |
| 4 | (c−1)(c−2) | 1 |
| 4 | constant | 1 |

## Lifting the surviving shapes

For fixed nonconstant D, at most two rational square classes of δ can split the place M. The quotient of any two such classes is a rational square in Q(√m), hence is 1 or m modulo rational squares. Their reductions have distinct square classes at 17. On the smooth double cover for δD, the two places above M each have degree two. A norm-one function with poles and zeros supported there and pole order n has divisor n times their difference, up to sign. Thus its trace f is unique up to sign whenever it exists: two units of the same divisor differ by a rational constant with square one. Inversion leaves the trace unchanged. Distinct characteristic-zero factors in D remain disjoint on reduction, so each surviving mask determines the indicated rational D.

* For D=h+1, the two functions 4h+3 and 4H+3 have discriminants f²−1 in the classes 8(h+1) and 8m(h+1), respectively. They exhaust both choices at n=2.
* For D=h+2/k replace h by h′=−1−2/k−h. Then 1+2h′=−W/m and 1+2(m(h′+1)−1)=−mV. The analogous traces have the two classes 8(h+2/k)/m and 8m²(h+2/k), exhausting both choices.
* For D=c−1 write C₀=−1/L, C₁=C₀−1. The traces (2c−1−Cᵢ)/(1−Cᵢ) have discriminants proportional to (c−1)(c−Cᵢ) by rational squares. Here c−C₁ is a polynomial square and c−C₀=(1+L)VW/L has the class of m. These two traces cover either possible class at n=4.
* For D=(c−1)(c−2), the trace 2c−3 gives the regular input (c−3)/2 and passes in both reductions. The sieve retains just one of the two unit classes in each, so the other characteristic-zero class cannot contribute.

All these traces lie in Q(h). In the constant case the pole order is four and, over the algebraic closure, f=(at+a⁻¹t⁻¹)/2 for t=T⁴, a≠0. The identity kh+(k+2)/2=(T²+T⁻²)/2 gives c=(t+t⁻¹+γ)/4 with γ=4C₁+2=−2−4/L. Since the first two factors of the target have no finite odd zero (f²−1 has constant class), 1+cX must have no finite odd zero either. Multiplying 1+cX by 32t² yields

    a t⁴+(γa−6)t³+(a+a⁻¹−6γ+32)t²+(γ/a−6)t+a⁻¹.

The map T↦T⁴ is unramified away from the two ends, and the quartic has nonzero constant and leading coefficients. It therefore must be a square up to a scalar. Writing it as (A t²+B t+C)² over the algebraic closure gives AC=ε=±1. Comparison of the cubic and linear coefficients gives a(εγ+6)=γ+6ε. Since γ differs from ±6, this forces a=ε. In particular f=±(t+t⁻¹)/2 belongs to Q(h).

Every recurring rational function on the conic has therefore returned to Q(h), where the previous classification completes the proof. Run the native verifier with `g++ -O3 -std=c++17 verify-full-conic.cpp -o verify-full-conic && ./verify-full-conic`. Both reconstructions and the exact expected survivors are checked on every run. [All rational functions in h](AllRationalFunctions.md)
