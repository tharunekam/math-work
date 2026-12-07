# The s=5 variable-order obstruction through k=2·10⁴⁸

Let ℓ be an odd prime with k=32ℓ≤2·10⁴⁸ and N=k⁴+1 composite. Then ℓ∤φ(N) except when ℓ=3. At ℓ=3 one has N=84934657=41·137·15121, and 3^(N−1) and 3^(2²⁰) have respective residues 31618012 and 47736916 modulo N.

Consequently, at every prime ℓ in this range with composite N, including ℓ=2, the base-3 Fermat congruence holds if and only if N divides 3^(2²⁰)−1. For every ℓ other than 3 the fixed-exponent equivalence holds for every integer base. This removes the factor ℓ from the order constraint; actual divisibility by the fixed integer is a separate question.

## Reduction to nine or more odd recurrence terms

The preceding depth certificate establishes the following inputs. They are proved in w864-s5-depth-bound.md, w864-s5-turn-rows.cpp and w864-s5-turn-check.py. Write K=16ℓ. If p|N and p≡1 (mod ℓ), the compound Jacobi law gives p≡1 (mod 16). When p≡1 (mod 32) both proper factors are 1 modulo 32ℓ. The ordinary two-factor classification excludes this case outright; a short specialization of that existing W864 result appears below. When p≡17 (mod 32), sort the pair p,N/p as 1+Kx,1+Ky, with x≤y positive and odd. The only case ℓ|x is (ℓ,p)=(3,15121).

In the primitive case ℓ∤x, set t=(x+y)/K and A₀=K,A₁=x,Aⱼ₊₁=tAⱼ−16Aⱼ₋₁. We have t≥145 and x<K, as well as t<1+16K/x. Every first sign change through A₈ has already been excluded. Thus A₀,…,A₈ are positive and the first identity below shows that the successive ratios strictly decrease:

    Aⱼ²−Aⱼ₋₁Aⱼ₊₁=t·16^(j−1),
    1≤A₈<K(x/K)^8<K(16/(t−1))^8.

For a chosen upper bound H on K, this gives the strict integer bound (t−1)^8<16^8 H. The local conditions require t≡1 (mod 24); all prime factors of t are 1 (mod 4), of t−8 are 1 or 7 (mod 8), and of t+8 are 1 or 3 (mod 8). With H=10⁴⁸ the largest possible t is 16,000,000 and 50,595 t pass all filters.

## Finite enumeration of primitive norms

Put q=8ℓ=K/2, z=(y−x)/2 and D=t²−64. Then z²−Dq²=t. Also gcd(z,q)=1 because z=qt−x and x is odd and coprime to ℓ. Since t≥145, the integer D lies strictly between (t−1)² and t². A positive solution satisfies

    |z/q−√D| = t/[(z/q+√D)q²] < 1/q².

For consecutive simple continued-fraction convergents Pⱼ/Qⱼ of √D choose j with Qⱼ≤q<Qⱼ₊₁. The determinant is an integer of absolute value less than two:

    |zQⱼ−Pⱼq| ≤ Qⱼ|z−q√D| + q|Qⱼ√D−Pⱼ|
               < Qⱼ/q+q/Qⱼ₊₁ < 2.

If it vanishes then z/q=Pⱼ/Qⱼ, by primitivity. Otherwise the adjacent integral convergents form a basis of determinant ±1, and

    (z,q)=h(Pⱼ,Qⱼ) ± (Pⱼ₋₁,Qⱼ₋₁)

for some integer h. Substitution into z²−Dq²=t gives a quadratic in h with integer coefficients. The direct-convergent checker solves this quadratic for both signs using exact integer square roots. It compares the candidate denominator against Qⱼ, Qⱼ₊₁ and H/2, and verifies the norm identity directly. Each t requires finitely many convergents because their denominators grow without bound.

The second implementation works with the complete quotients of √D and the mixed-norm identity from the W864 denominator proof in odd-denominator-pell.md. It independently sieves t using its index modulo each small prime, visits the positive intermediate convergents and next full convergents, and reconstructs z from q by an integer square test. To check completeness of the positive multipliers, write eⱼ=Qⱼ√D−Pⱼ. If the previous-basis coefficient is −1, then Qⱼ(q√D−z)−q eⱼ is a determinant of magnitude 1 with the same sign as eⱼ. It follows that q|q√D−z|=(q/Qⱼ)(1+q|eⱼ|)>1. This contradicts the displayed approximation bound.

For each norm solution with q≡8 (mod 16), ℓ=q/8≥3, and z<qt, both programs reconstruct x=qt−z, y=qt+z and verify the original factor identity. They certify compositeness of ℓ or of both candidate divisors 1+2qx,1+2qy using an explicit strong probable-prime-test failure. Such a failure proves that its input is composite. No probable-prime outcome certifies a surviving prime. The factor identity accounts for either possible order of p and N/p.

## Results and reproduction

| H=K maximum | Eligible t | Primitive norm solutions | Relevant odd-ℓ factor pairs | Certified composite ℓ | Both candidate divisors certified composite | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|
| 10¹⁴ | 9 | 9 | 3 | 2 | 1 | 0 |
| 10³² | 815 | 50 | 30 | 28 | 2 | 0 |
| 10⁴⁸ | 50595 | 119 | 71 | 68 | 3 | 0 |

The two programs hash every primitive norm triple (t,z,q), sorted by t,z,q, using ASCII decimal fields with comma separators and a final newline per triple. Their largest-range JSON receipts agree on the complete-set SHA-256 digest 797183bc6fe39fb516093dc8da6bcd35479c4102b5b8d30fe8107e1a3b7b32fe. A third independent calculation at H=10¹⁴ tests the sign-change equation directly instead of using continued fractions. At first sign change write Aⱼ=a>0, Aⱼ₊₁=−b<0. Then

    (2b+ta)² = (t²−64)a²+4t·16^j,
    a < H(16/(t−1))^j.

It performs 1,706,826 exact square tests at j≥8. Only (t,j,a,b)=(169,8,15635,249637) yields an integral reconstructed factor pair with K within range, and it gives no prime obstruction.

    python w864-s5-height-cf.py 1000000000000000000000000000000000000000000000000
    python w864-s5-height-complete.py 1000000000000000000000000000000000000000000000000
    python w864-s5-large-height.py 100000000000000

These scripts require only the Python standard library. The last command also reads the supplied depth checker. 

## The ordinary pair at v₂(k)=5

This is the specialization of the existing W864 one-odd-prime classification to k=32ℓ, with its Vieta reduction supplied here for completeness. Suppose (1+kX)(1+kY)=k⁴+1 with 0<X≤Y. Then X<k and, for an integer T≥1, X²+k²=T(1+kX). More generally take a>b>0 with a²+b²=T(1+ab). The other integral root c=Tb−a=(b²−T)/a is nonnegative: if c≤−1 then T≥a+b², yet (a+b²)(1+ab)>a²+b². Also c<b, and (b,c) satisfies the same equation. Descent reaches c=0, giving T=g² at the positive predecessor g. The possibility g=1 gives T=1, impossible already for a=k≥32 because a²+b²−ab≥3a²/4. Thus g≥2, and reversing the recurrence gives k=gUₙ for some n≥2, where U₀=0, U₁=1, Uⱼ₊₂=g²Uⱼ₊₁−Uⱼ.

If g is odd, then g=ℓ since g≥2 and g divides 32ℓ. The recurrence modulo 2 shows 3|n because Uₙ must be even. The identity Uᵢ₊ⱼ=UᵢUⱼ₊₁−Uᵢ₋₁Uⱼ gives U_d|Uₙ for d|n. Thus U₃=g⁴−1 divides Uₙ=32, impossible because odd g≥3. Hence g is even.

If n has an odd divisor d=2m+1≥3, the same identity gives U_d=(Uₘ₊₁−Uₘ)(Uₘ₊₁+Uₘ). The adjacent U terms are coprime and of opposite parity, so these two factors are odd coprime integers. They both exceed one because g²≥4 and the positive U terms grow by at least a factor of three. They would give two different odd prime factors of k. Thus n=2ʳ with r≥1.

Write g=2ᵃv with v odd. The doubling identities U₂ₘ=UₘVₘ and V₂ₘ=Vₘ²−2, with V₁=g², follow from the recurrence (equivalently from its two reciprocal characteristic roots). Every V indexed by 2,4,8,… is 2 modulo 4. Thus v₂(k)=3a+r−1. Its given value 5 forces a=1 and r=3. Then V₂=g⁴−2 and V₄=V₂²−2 both divide U₈. They have gcd 2 and their odd parts both exceed one, again giving two different odd primes in k. This contradiction rules out the ordinary pair.
