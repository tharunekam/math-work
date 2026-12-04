# Regular polygon cores whose order is coprime to 30

**Proposition.** Suppose m≥7 and gcd(m,30)=1. Every real planar set S containing all vertices of a regular m-gon, with no three collinear points and m≤|S|≤2m+1, determines at least floor(|S|/2) positive distances.

This follows from the proof in `prime_core.md` with the modifications below. In particular, the relevant order may have arbitrarily many prime factors or repeated prime powers. Put ζ=exp(2πi/m), h=(m−1)/2, K=Q(ζ+ζ⁻¹) and L=Q(ζ). All nonzero exponents i below are taken modulo m. The angular cosine and chord notation Tᵢ, aᵢ remains as in the prime-order proof. The squared chord sum is m, and the cosine sum from j=0 through h is 1 in the Tⱼ normalization, by the same geometric series.

**The positivity restriction for a matched cyclotomic radius.** Let Cⱼ(r)=aᵢ with r∈K, and let N be the multiplicative order of ζⁱ. Then N≥7. Let M be the order of ζʲ. We claim M divides N. Choose a Galois automorphism ζ↦ζˢ₀ taking ζⁱ to exp(2πi/N). It exists by lifting the inverse of i/gcd(m,i) modulo N to a unit modulo m. As before, positivity of the square discriminant at every embedding fixing this chosen image requires

$$|\sin(2\pi sj/m)|\leq2\sin(\pi/N)$$

for every unit s modulo m that agrees with s₀ modulo N.

If M fails to divide N, choose a prime ℓ with a larger exponent in M than N. Put H=lcm(M,N). Among the ℓ residues modulo H of the form s=s₀+uH/ℓ, 0≤u<ℓ, every one agrees with s₀ modulo N. At all primes other than ℓ dividing H these residues are units; at ℓ all are units if ℓ² divides H, and precisely one fails otherwise. Each surviving unit modulo H lifts to a unit modulo m. The resulting arguments of ζˢʲ form a grid with spacing 2π/ℓ and at most one point missing: the ratio between consecutive terms has order ℓ since M divides H and the ℓ-adic valuations of M and H agree. Modulo π the full grid has spacing π/ℓ since ℓ is odd. Even with one omission the nearest direction to π/2 is at most π/ℓ away. Some surviving s therefore satisfies

$$|\sin(2\pi sj/m)|\geq\cos(\pi/\ell)\geq\cos(\pi/7)>2\sin(\pi/7)\geq2\sin(\pi/N).$$

The strict inequality follows from π<22/7, sin x≤x and cos x≥1−x²/2: at x=22/49, 1−x²/2>2x. This contradicts the required positivity.

Write g=gcd(m,i), so m=gN. Since M divides N, g divides j as well. With i′=i/g invertible modulo N and j′=j/g, the prime-proof sine monotonicity argument applies at modulus N and gives 2j′≡0,±i′,±2i′ modulo N. Multiplying by g gives 2j≡0,±i,±2i modulo m. Since m is coprime to 6, adjoining i=√(−1) or √(−3) increases the degree of L by two as before. Consequently the only admissible matched cyclotomic radius is r=Tᵢ−1, with a unique match. Noncyclotomic radii have at most one match by the original difference-quotient argument.

**The two remaining uses of primality.** If Tᵢ+Tₖ=2 with i,k nonzero, send ζⁱ by an automorphism to exp(2πi (N−1)/(2N)), possible since (N−1)/2 is coprime to N. Then the first summand becomes −2cos(π/N)<0 and the real second summand is at most 2, a contradiction. This replaces the minimal-polynomial coefficient argument used at prime order.

For the diameter contradiction at the end, the same automorphism sends r=Tᵢ−1 to r*=−2cos(π/N)−1<−2. It permutes the entire original chord set and the Tⱼ values. The original squared chord aₕ=2+2cos(π/m)>3 remains available in this permuted set. Thus (r*)²aₕ still exceeds every value in A∪C(r*). The arguments for equality of signed radii and for the last noncyclotomic radius carry over with p replaced by m, proving the proposition. This extends the regular-core subcase and leaves configurations with arbitrary point sets open.
