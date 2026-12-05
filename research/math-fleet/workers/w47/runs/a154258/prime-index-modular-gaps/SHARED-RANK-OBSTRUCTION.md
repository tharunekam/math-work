# Fixed Fibonacci targets and exact simultaneous rank obstructions

Let F_j denote the Fibonacci numbers and L_j the Lucas numbers, with L₀=2 and L_j=F_(j−1)+F_(j+1) for j>0. Fix b≥0 and consider the targets

    n_k=F_(12k)+F_b².

A candidate coming from ordinary index s and squared index t has residual

    D(s,t)=F_(12k)−F_s + F_b²−F_t².

This note gives an exact fixed-row sparsity theorem and an asymptotic count of genuinely composite positive odd residuals in a two-index rectangle. All counts of the grid refer to index pairs. A shared factor means that one prime divides both displayed differences separately. Additional divisibility caused by their sum is possible.

## The prime ranks and the Lucas factor

For each prime ℓ≥7, choose any prime rℓ|Fℓ and any prime Rℓ|Lℓ. Both numbers exceed one and gcd(Fℓ,Lℓ)=1. They are odd. The Fibonacci zero ranks of rℓ and Rℓ are exactly ℓ and 2ℓ respectively, by strong divisibility and F_(2ℓ)=Fℓ Lℓ. More generally every prime dividing F_(2ℓ) is of precisely one of these two rank types.

A rank-ℓ prime divides F_m exactly when ℓ|m, and never divides L_m. Indeed a prime dividing L_m divides F_(2m), which forces ℓ|m, hence it also divides F_m. This contradicts gcd(F_m,L_m)|2. A rank-2ℓ prime divides F_m exactly when 2ℓ|m, and divides L_m exactly when ℓ|m and m is odd. These follow by the same identity and coprimality. In particular no prime from either type ever divides an even-index Lucas number.

## An exact fixed-row obstruction

Take t=b and s=4+12j with 0≤j<k. Put h=3(k−j)−1 and g=3(k+j)+1. Then

    D(s,b)=F_(2h) L_(2g).

This is the standard Fibonacci difference identity. Its two factors exceed one since h≥2. Every one of these residuals is odd and composite. For any selection of one prime divisor of F_(2ℓ) for each prime index ℓ≥7, that selected prime divides this residual if and only if ℓ divides h. The Lucas factor contributes none and the Fibonacci factor contributes both rank types at once.

Consequently the residual avoids the entire selected set **exactly when h=2^u 5^w**: h is positive and never divisible by 3. Because h≡2 mod 3, the condition is u+w odd. As j ranges it parametrizes all integers 2≤h≤3k−1 in that residue class. Thus the exact count of survivors is the number of nonnegative lattice points satisfying

    u log 2 + w log 5 ≤ log(3k−1),     u+w odd.

Its asymptotic is (log k)²/(4 log 2 log 5)+O(log k). For each w the parity condition changes the count of eligible u from one half of the unfiltered row length by O(1), and summing the linear row lengths gives the stated triangle area and O(log k) boundary error. For 0≤j≤k/2, the permitted h lie in an interval of bounded multiplicative width, hence there are only O(log k) survivors: each w permits O(1) powers of 2. This restricted half-row has shifts F_s=O(√F_(12k)) for k growing. The fixed-row loss therefore persists for positive odd residuals near the target itself.

## The two-index common-factor criterion

Write v=12k. For even s<v set w=(v−s)/2 and u=(v+s)/2. The ordinary difference has the exact factorizations

    F_v−F_s=F_w L_u       if s≡0 mod 4,
    F_v−F_s=F_u L_w       if s≡2 mod 4.

For instance, F_w L_u=F_(u+w)+(−1)^u F_(w−u) and F_(−m)=(−1)^(m+1)F_m give the first identity when w is even. The second follows from F_u L_w=F_(u+w)+(−1)^w F_(u−w) when w is odd. When b≡t mod 2, also

    |F_b²−F_t²|=F_|b−t| F_(b+t).

The last identity follows from F_(x+y)F_(x−y)=F_x²−(−1)^(x−y)F_y² for x≥y, with x=max(b,t). Both indices on the right are even. Hence both rank types in block ℓ divide the squared difference iff t≡b or t≡−b mod ℓ. This includes t=b, for which the difference is zero.

If s≡0 mod 4, u and w are even. The even-index Lucas factor has no prime from any of these blocks. Thus either rank type divides F_v−F_s iff s≡v mod ℓ. If s≡2 mod 4, u and w are odd: rℓ divides the ordinary difference iff s≡−v mod ℓ, whereas Rℓ divides it iff s≡v mod ℓ. The two congruences coincide for ℓ|k. These are equivalences for the actual chosen primes, and use only their rank types. A genuine common divisor exists in block ℓ precisely when both the relevant ordinary-index condition and the squared-index condition hold. In the special progression s=4+12j it is equivalent to ℓ dividing gcd(3(k−j)−1, t²−b²).

## Exact asymptotic proportion in the full rectangle

Let the full rectangle be 0≤s≤6k and 2≤t≤3k. Retain the pairs giving an odd D(s,t). Among those pairs, count a hit only when s is even, t≡b mod 2, and some chosen rℓ or Rℓ is a common divisor of the two individual differences. Define ν_z(ℓ)=1 if ℓ|z and 2 otherwise, with ν₀=1. Put

    P₀(b)=1−∏_(ℓ prime ≥7) (1−ν_b(ℓ)/ℓ²),
    P₂(k,b)=1−∏_(ℓ prime ≥7) (1−ν_k(ℓ)ν_b(ℓ)/ℓ²).

The proportion of ALL odd candidate pairs in the full rectangle that are hit by this specified common-factor test is

    (P₀(b)+P₂(k,b))/8 + o(1).

The varying k in P₂ is intentional. Its finitely many local factors may depend on the prime divisors of k; the error tends to zero without restricting that factorization.

For a fixed finite set of rank primes and for fixed classes mod 12 of s and mod 6 of t, the Chinese remainder theorem on the two independent coordinates gives the local products exactly in a complete periodic rectangle. For s≡0 mod 4 there is one ordinary class and ν_b squared classes, while for s≡2 mod 4 there are ν_k ordinary classes and ν_b squared classes. The box discrepancy for any fixed cutoff is o(k²), uniformly in all translations of its local classes. For a rank prime ℓ>Y to hit, it divides one of v±s and thus ℓ≤18k. At most 4(6k/ℓ+2)(3k/ℓ+2) pairs in the full box can hit a given ℓ. Summing and dividing by k² gives O(Σ_(m>Y)m^(−2)+(log k)/k), by bounding the linear remainder with the harmonic sum and the constant remainder with O(k). This permits Y→∞ and is also uniform in the cutoff-dependent translations.

It remains to account for global parity. A Fibonacci value is even exactly for indices divisible by 3. In the full rectangle the proportion with odd D(s,t) is β_b+o(1), with β_b=4/9 for 3|b and 5/9 otherwise. Each specified class s≡0 or 2 mod 4 together with t≡b mod 2 contributes β_b/8+o(1) of the entire rectangle, since those index parity conditions are independent of mod 3. Dividing the two disjoint common-factor counts by the full odd count gives the factor 1/8 in the formula.

Every hit supplies an actual proper divisor. All these residuals are ≥F_(12k)−F_(6k)−F_(3k)²=F_(12k)−O(√F_(12k)) for fixed b. In the 0 mod 4 case a common factor divides F_w with w≤6k; in the 2 mod 4 case it divides F_u or L_w with u≤9k, w≤6k. These factors are smaller than the residual for all sufficiently large k. Thus the displayed fraction is a rigorous lower bound for composite odd candidates near n_k. The local products both stay positive since ν_z≤2 and Σ_{m≥7}4/m²<1. The shared-divisor argument therefore leaves a positive proportion of candidate pairs, including within its tested index classes. This construction establishes no counterexample to the Sun representation conjecture.

## Exact replay

Run `node shared-rank-grid.mjs` and compare `shared-rank-grid-results.json`. The verifier tests 218,192 exact rank-prime/pair combinations using actual Fibonacci and Lucas integers, checking the two differences separately, both rank types and the proper composite divisor. It counts the entire odd rectangle in four additional examples. For k=521, b=5 the count is 97,320 forced composites among 2,712,847 odd pairs (0.035874). The finite Euler product through rank 50,000 predicts 0.035866. The fixed-row smooth classification is independently enumerated through k=1,000,000, where 57 indices avoid all selected rank primes, of which four lie in j≤k/2. Even these 57 integers are composite by the explicit product identity.
