# Binary exponents of arbitrary unitary perfect integers

Let n be unitary perfect with v₂(n)=2m, where m is odd. Let R be the sum of the **full exponents** of all repeated odd prime factors of n. Write Ω(m) for the number of prime factors counted with multiplicity, and ω(m) for the number of distinct prime factors. Then

    Ω(m) ≤ 2R+2,                  2^(ω(m)−1) ≤ R+3   when m>1.

A sharper implication uses the verified Mersenne catalogue. If Ω(m)>R+1, then

* n has **two Mersenne prime divisors absent from the December 5, 2026 catalogue**, whose exponents are twin primes;
* its largest odd prime divisor exceeds 2^84,267,107; and
* **v₂(n) ≥ 3,550,472,576,807,618**.

There is no fixed repeated prime in these statements. They extend the zero-charge analysis previously established for 53. They are mathematical research claims, with the finite arithmetic replayed independently and the complete graph argument awaiting Lean verification.

## Counting charges without squarefreeness of the binary seed

Factor U=4ᵐ+1 as the product of C_d=Φ_(2d)(4) over d dividing m. Call a simple odd prime ordinary. Any ordinary prime in U divides exactly one C_d to exponent one, since the identity σ*(n)=2n gives exactly one copy in the entire product of unitary numerators. Assign these ordinary roots to d. Under each such root p place its ordinary children, the odd ordinary prime divisors of p+1, and continue. Each child is smaller and has a unique supplier. The resulting sets S_d are disjoint. Ordinary primes supplied by repeated-prime numerators can be left outside these sets.

Charge each d once for every copy of a repeated odd prime in C_d and once for every copy of such a prime in p+1 for p in S_d. Distinct C_d are allowed to share repeated primes. Summing all the charges counts at most R, by taking the corresponding odd valuations in σ*(n)=2n. All of this remains valid when 3 or 5 is itself repeated.

If a part is uncharged, C_d is squarefree and entirely ordinary. Every odd divisor prime of each p+1 is ordinary and lies in the same part. Cancellation gives W(S_d)=2^K/C_d, where W(S)=∏_(p∈S)(1+1/p) and K=Σ_(p∈S)v₂(p+1). Since the product of all unitary abundancy factors equals 2 and its binary factor exceeds one, W(S_d)<2.

## The terminal calculations are local

For d=qʲ with odd prime q and j≥1 set s=q^(j−1), X=4ˢ. The normalized factor C_d/X^(q−1)=(1+X^(−q))/(1+X^(−1)) lies strictly between 4/5 and 1. Its product with W(S_d) is an integer power of 2 in (1/2,2), hence equals 1. Consequently all ordinary primes in S_d exceed X and the product gap is (1−X^(1−q))/(X+1).

The chosen-path estimate in [the least-terminal proof](MERSENNE-TERMINAL.md) applies verbatim to an uncharged part. Its least terminal r is a Mersenne prime, r=2ᵘ−1 with u odd, and the reciprocal sum is at most 8/[3(2ᵘ−2)]. For all q≥3 and X≥4 the product gap is at least 15/[16(X+1)], so

    X < 2ᵘ ≤ 2 + (128/45)(X+1) < 8X.

As X=2^(2s) and u is odd, u=2s+1. All uncharged first-power parts therefore contain 7, and at most one can occur.

All primes of S_d are 1 modulo 3. Indeed, if p≡2 modulo 3, then 3 divides the numerator p+1. A repeated 3 would be charged, while a simple 3 would be a child in the part and would have to exceed X. If 3 did not divide n the unitary identity itself would rule out such a numerator. This establishes locally the residue condition previously obtained from the fixed-53 core. No ordinary prime in an uncharged repeated part can have a small odd sibling below X.

For q≥11 and j≥2 these facts give all seven ordinary primes from [the twin-terminal](TWIN-MERSENNE.md) and [further supplier](FIFTH-SUPPLIER.md) arguments. In particular 2s+1 and 2s+3 are distinct prime exponents of actual Mersenne prime factors, and q≡29 modulo 30 with j even. In this general setting the excluded alternative 32X−25 is excluded as an ordinary prime vertex in the selected part. Other repeated components need not have numerator 32X−24.

For q=5, each C_(5^j) is divisible by 5 because X≡−1 modulo 5 and its alternating polynomial has five terms. If 5 divides m, C₁ and C₅ therefore force 5² to divide U. Each of these 5-power parts has direct repeated charge. For q=7 and j≥2 the proposed exponent 2s+1 is a multiple of 3 larger than 3. For q=3,j=2 the factor C₉=4033 contains 37<X=64, impossible in a free part. For q=3 and j≥3, X≥4⁹, so the first half of the twin-terminal argument forces the exponent 2s+3, a multiple of 3 larger than 3. This part of the argument only uses the forbidden parent 8X−7 and the terminal spacing; it precedes the step involving 3∤s. Thus every free repeated part must have q≥11.

## The multiplicity bounds

When q≠3 and j−1 is positive and even, s≡1 modulo 3, so such a part is charged. All repeated levels of q=3 are also charged. For a base with multiplicity b and c charged levels, this gives b≤2c when its first level is charged, and b≤2c+2 otherwise. There is at most one free first level. Summing proves Ω(m)≤2R+2.

For a squarefree index d with odd support size, Möbius inversion gives
C_d/4^φ(d)=(4/5) times a product of (1+4^(−h)) to exponents ±1 over odd h≥3. The geometric sum of 4^(−h) over these h is 1/60. All such products are between 59/60 and 60/59, since products of (1−x) are at least 1−Σx and 1+x≤1/(1−x). The normalized factor lies in (1/2,48/59]. In a free part its product with W is again a dyadic number in (1/2,2), hence W≥59/48. Four disjoint free parts of this type would give ordinary weight at least (59/48)⁴>2. At most three are free. Among the 2^(ω(m)−1) odd-support squarefree indices, each remaining index pays a charge. This proves the distinct-prime bound.

## The numerical alternative

If Ω(m)>R+1, a repeated level must be free, since the number of paid levels is at most R and at most one free first level exists. The [GIMPS catalogue and cutoff calculation](FORCED-SUPPLIER-PAIR.md) forces s≥S=42,133,553. Beyond the verified range the sole recorded Mersenne exponent as of the snapshot is 136,279,841, which is 41 modulo 60. Our exponents are 59 and 1 modulo 60, since s≡29 modulo 30. Thus neither prime has appeared in that catalogue. The obligatory larger parent 4X−3 exceeds 2^84,267,107. [GIMPS verified range](https://www.mersenne.org/report_milestones/) · [GIMPS list of primes](https://www.mersenne.org/primes/)

Put k=j−1, a positive odd integer. Since m is a multiple of q^(k+1), it suffices to exclude q^(k+1)<S². When k=1 this follows from q=s≥S. For k≥3, primality, q≡29 modulo 30, s≥S and q^(k+1)<S² leave exactly 107 possibilities. There are 98 with k=3, six with k=5, two with k=7 and one with k=9. In each one a proper divisor at most 4493 divides one of 2s+1, 2s+3 or the seven forced ordinary primes. The modular checks use 4ˢ modulo the asserted divisor and never need to construct the actual large candidates. Run `python3 verify_higher_power_exclusions.py` against the accompanying certificate. This gives v₂(n)=2m≥2S² as claimed.

The earlier global simple-prime path approach is due to Graham. Maciejewski discusses source kernels and bounded parameter boxes for unitary perfect numbers. Here the repeated multiplicities are assigned across all cyclotomic parts, and the bounds concern the factorization of the binary half-exponent. [Graham](https://www.fq.math.ca/Scanned/27-4/graham.pdf) · [Maciejewski](https://arxiv.org/abs/2605.20475)
