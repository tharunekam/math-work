# A finite exclusion for the prime obstruction at k=32ℓ

Let ℓ be an odd prime and p≡17 (mod 32) a prime divisor of N=(32ℓ)^4+1 with p≡1 (mod ℓ). Either (ℓ,p)=(3,15121), or both

    ℓ > 2,690,420,          p > 205,891,132,094,649.

The argument tests bounded recurrence depth across all heights. The proof of the cutoff uses exact integer enumeration over 324 rows.

## The smaller shifted factor and its parameter

Set K=16ℓ. The proper factors p and N/p are both 1 modulo K and 17 modulo 32. Sort them as 1+Kx≤1+Ky. Then x,y are positive odd integers, and x<4K. Expanding the product gives

    x+y=Kt,     xy=16K²−t,     x²+16K²=t(1+Kx).

Here t is a positive integer, t≡1 (mod 8) and t≥9: the discriminant (y−x)²=K²(t²−64)+4t is negative for t=1.

If ℓ|x, then ℓ|y. Write x=ℓu,y=ℓv. The equation becomes u+v=16ℓ²(4096−uv), so uv≤4095 and u+v≤uv+1≤4096. It follows that ℓ≤16 and u≤63. Exact enumeration gives just (ℓ,u,v)=(3,39,105). The factors are 5617 and 15121, and only 15121 is prime.

Now assume ℓ∤x. Thus gcd(x,4K)=1. Every prime divisor of t is 1 modulo 4 since t divides x²+(4K)² and the two squares are coprime. Put z=(y−x)/2. Then

    z²−64ℓ²(t²−64)=t.

For every prime r|t−8, the residue 8 is a nonzero square modulo r. Thus r is 1 or 7 modulo 8. For every r|t+8 the residue −8 is a nonzero square, giving r≡1 or 3 (mod 8). In particular t≡1 (mod 3): 3 can divide neither t nor t−8. Consequently t≡1 (mod 24). Testing these necessary conditions for 9≤t<145 leaves t=25 alone.

For t=25 one has (z−5)(z+5)=35904ℓ². Here ℓ∤5 because t≡x² (mod ℓ). Thus the two positive factors cannot both be divisible by ℓ, and precisely one can be written hℓ² while the other equals g, where gh=35904 and hℓ²=g±10. Testing all divisors gives the sole square candidate (g,h,ℓ)=(374,96,2). This excludes t=25 for odd ℓ, and the primitive case therefore has t≥145.

## The integral recurrence

Define A₀=K,A₁=x, and Aⱼ₊₁=tAⱼ−16Aⱼ₋₁. The terms Aⱼ for j≥1 are odd. The initial factor equation and induction give

    Aⱼ²−Aⱼ₋₁Aⱼ₊₁ = t·16^(j−1),
    Aⱼ₊₁²+16Aⱼ² = t(AⱼAⱼ₊₁+16^j).

For the first identity, the left side at the next index is 16 times its current value. The second follows by eliminating Aⱼ₊₂ from the first identity at index j+1.

Since t=(x²+16K²)/(1+Kx)<x/K+16K/x and x<4K, one has x<K: the expression r+16/r decreases on 1≤r≤4 and is at most 17 there. Thus K/x>(t−1)/16≥9. As long as Aᵢ>0 the ratios of successive terms strictly decrease, by the first identity. If every term stayed positive, Aₙ≤K(x/K)^n would eventually be below 1. Consequently a first negative term exists.

At that first change of sign write Aⱼ=a>0 and Aⱼ₊₁=−b<0. These odd integers satisfy

    ab<16^j,     t=(b²+16a²)/(16^j−ab).

For j=1,…,7 the C++ enumerator tests every positive odd a,b in this region and retains exactly the integral t≥25 with t≡1 (mod 24). All 324 rows are provided. No unsigned integer overflow can occur: M=16^j≤2^28, a,b<M and b²+16a²<17·2^56<2^64. The loop subtracts 2a from M−ab only when the result is strictly positive.

The Python checker reverses each row using Aᵢ₋₁=(tAᵢ−Aᵢ₊₁)/16, retaining integer candidates with K=16ℓ, odd ℓ≥3, and checking the original product. For every such case it certifies either ℓ composite or both positive factors composite. Its strong Miller–Rabin witnesses to compositeness are conclusive: an odd prime's powers cannot fail the strong test. The checker uses no probable-prime outcome as a proof of primality. This excludes j≤7.

For j≥8, all A₁,…,A₈ are positive. The decreasing ratios imply 1≤A₈<K(x/K)^8<K/9^8, hence K>9^8 and ℓ>9^8/16. They also give x>K^(7/8) and p≥1+Kx>9^15. These are the stated thresholds.

## Consequence under the existing Vieta bound

For composite N, if ℓ|φ(N) then some p|N satisfies p≡1 (mod ℓ). The compound quadratic law gives p≡1 (mod 16). If p≡1 (mod 32) then both p and N/p are 1 modulo 32ℓ. The existing shifted-factor bound ℓ^7≤(32ℓ)^4 gives ℓ^3≤2^20, so ℓ≤101. The 17 modulo 32 case is covered above. Exact factoring for ℓ≤101 finds only ℓ=3 as an odd prime with composite N and unequal order bounds gcd(λ(N),N−1) and gcd(λ(N),2^20). At ℓ=3 base 3 fails both congruences, with residues 31618012 and 47736916 respectively. The order bounds agree at ℓ=2.

Therefore, for every prime ℓ≤2,690,420 with composite N, base 3 satisfies 3^(N−1)≡1 (mod N) exactly when 3^(2^20)≡1 (mod N). Except for ℓ=3, this equivalence in the range holds for every base. No global statement for ℓ beyond that range is needed in this deduction.

## Reproduction

    g++ -O3 -std=c++17 w864-s5-turn-rows.cpp -o w864-s5-turn-rows
    ./w864-s5-turn-rows 7 > w864-s5-turn-rows.txt
    python w864-s5-turn-check.py
