# A prime regular polygon admits at most two old spoke hits off the circle

Let ℓ≥5 be prime and let ζ be any primitive complex ℓ-th root of unity. Write H={ζⁱ : 0≤i<ℓ}. An old spoke hit of an observer P at site ζⁱ means |P−ζⁱ|=|1−ζᵃ| for some 1≤a<ℓ. If there are three distinct old-hit sites, then P is a vertex of H. In particular every P∉H has at most two old-hit sites. The maximum is exactly two even when P is required to be nonzero and off the unit circle.

## Integral polynomial for the observer

Multiply the whole diagram by a power of ζ to put one of its three sites at 1. The others are X=ζⁱ and Y=ζʲ with 0<i<j<ℓ. Put π=ζ−1, Sₐ=1+ζ+⋯+ζᵃ⁻¹, and Cₐ=(1−ζᵃ)(1−ζ⁻ᵃ)=−π² Sₐ² ζ⁻ᵃ. Let Cₐ,C_b,C_c be the assigned squared ranges at 1,X,Y respectively. Subtracting the first range equation from the second and third gives

    (X−1)(P/X−conj P)=C_b−Cₐ,
    (Y−1)(P/Y−conj P)=C_c−Cₐ.

Eliminating the conjugate gives

    P = XY/(Y−X) · ((C_b−Cₐ)/(X−1) − (C_c−Cₐ)/(Y−1)).

Every denominator cancels in ℤ[ζ]. More explicitly write Tₖ=−Sₖ²ζ⁻ᵏ. Then

    P = Y S_{j−i}⁻¹ · ((T_b−Tₐ) Sᵢ⁻¹ − (T_c−Tₐ) Sⱼ⁻¹).

For 0<k<ℓ choose s with ks≡1 modulo ℓ. The geometric sums give Sₖ · (1+ζᵏ+⋯+(ζᵏ)ˢ⁻¹)=(ζᵏˢ−1)/(ζ−1)=1. Thus each displayed inverse is an integral polynomial in ζ. The index order ensures the difference j−i is positive. We have proved P=f(ζ) for some f∈ℤ[X], and its conjugate is f(ζ⁻¹). The membership in the integral ring is a consequence of all three equations and their distinct sites. An arbitrary point in the plane is never silently assumed to be algebraic.

## Second-order congruence

For every one of the three site/exponent pairs (i,a), form the integer polynomial

    F(X)=(f(X)−Xⁱ)(f(X^{ℓ−1})−X^{ℓ−i})
             −(1−Xᵃ)(1−X^{ℓ−a}).

Allowing i=0 uses X^ℓ for the inverse of 1, which is valid at ζ and in the calculation below. The equality of squared ranges says F(ζ)=0, so the monic minimal polynomial Φℓ divides F in ℤ[X]. In characteristic ℓ we have Φℓ(1+T)=T^{ℓ−1}: use ((1+T)^ℓ−1)/T and the freshman's dream in the polynomial identity. Hence F(1+T)=0 modulo (ℓ,T³). Put u=f(1) modulo ℓ. Its constant term gives (u−1)²=0, therefore u=1 in the prime field.

Let r=f′(1) modulo ℓ; take its representative in {0,…,ℓ−1}. For every given hit the four factors of F(1+T) have constant term zero. Their linear coefficients are r−i, −r+i, −a and a respectively. The coefficient of T² now gives (r−i)²=a² modulo ℓ. Since ℤ/ℓ is a field, r−i≡a or r−i≡−a modulo ℓ. Consequently the genuine complex vertex ζʳ has the same prescribed range to ζⁱ as P. The single common integer r works simultaneously for all three sites.

Three distinct points on a circle are noncollinear. Two planar points having the same distances to all three coincide: subtracting the three range equations twice gives two independent real linear equations for their difference. Thus P=ζʳ after the chosen rotation, and still P∈H in the original diagram.

## Sharpness

Take P=1+ζ−ζ². Its spoke at 1 is of length |1−ζ| and its spoke at ζ is of length |1−ζ²|. This P cannot be zero. The equation ζ²=1+ζ and its conjugate, after multiplication by ζ², would give 1=ζ+ζ², hence 2ζ=0. Nor is P on the unit circle. The midpoint of the chord from 1 to ζ is nonzero. If P and ζ² were also unit points, their sum 1+ζ would give the same chord midpoint, which determines its unordered endpoints uniquely on a circle. This would make ζ² equal to 1 or ζ. Both are impossible for ℓ≥5.

## Independent exact check

The attached program first enumerates split-plane points in a prime field under a normalized old hit at vertex 1, explicitly omitting only the center and the unit conic. It records the other two site indices and the three actual chord labels, preserving their order. Each later split prime reconstructs the unique allowed observer from those two differences and tests membership in the old-radius circle and the two exclusions. A real three-hit pattern off the circle must survive every such test by CyclotomicPhysicalSpokes.physical_outsider. These checks give an independent finite verification for all primes from 5 to 109 and also for the displayed seven composite orders. They use no floating-point distances. An empty intersection is checked in every row; the seven composite examples constitute finite additional results only.

The new prime-order proof is a mathematical proof using integral polynomials and trilateration. The previously staged general split-prime proof and finite stock jobs remain a separate verification path. The uniform theorem has no stock-kernel receipt at this checkpoint.

The prime cyclotomic identities used above are standard. Mathlib exposes the prime-power ideal calculation and its integral divisibility criterion in [Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/NumberField/Cyclotomic/Ideal.html). The proof here uses only the prime cyclotomic polynomial modulo ℓ, so no local field or class-number theory is needed.
