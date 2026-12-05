# A divisor-count criterion for 200 billion ordinary prime factors

Let n be an even unitary perfect number with v₂(n)=a=2m and m odd. Let R be the total multiplicity of the repeated odd prime factors of n. If **τ(m)>R+2**, then n has at least **200,000,000,002 distinct odd prime factors occurring to exponent one**. Its largest odd prime exceeds 2^400000000003, and n>2^(a+6·10²²).

More generally, these conclusions hold as soon as one odd-support free component at d|m has a non-squarefree index. In that case s=d/rad(d)≥10¹¹, and both 2^(2s+1)−1 and 2^(2s+3)−1 are ordinary primes of n. Equivalently, τ(m)≤R+2 throughout the range m/rad(m)<10¹¹. These implications give restrictions on possible counterexamples; they leave open the existence of any further unitary perfect number.

## Obtaining the component and its size parameter

At most R components can be charged. In the [general divisor budget](GENERAL-DIVISOR-BUDGET.md), d=1 and all nontrivial even-support indices together have at most one free component. Odd-support squarefree indices all require the same ordinary terminal 7, which can be used by only one component. If τ(m)>R+2, another free component therefore exists at an odd-support index d with s>1.

The [second-terminal bound](SECOND-TERMINAL-GAP.md) proves the stated twin Mersenne requirement, the thirty necessary prime forms and 161280|s+1. The [unrestricted progression replay](verify_odd_support_progression.py) checks every integer 161280i−1 below 10¹¹. Among the 620,039 positive candidates, 18,282 have both required prime exponents, and each of these has a proper factor at most 739 in one of its thirty required prime forms. The [independent replay](replay_odd_support_progression.cpp) tests both exponents by trial division and checks each modular proper-factor certificate. Hence s≥10¹¹. Also s divides m/rad(m), and every prime divisor of s is at least 11 because s≡−1 modulo 161280.

## Carrying the forest weights for arbitrary odd support

Let L=2s, X=2ᴸ, u=1/X, H the normalized cyclotomic factor and W=1/H. From the Möbius estimate and its first correction in the [second-terminal proof](SECOND-TERMINAL-GAP.md) we have W<1+u and T=(1−H)/u≥1−u/(1−u²). For each ordinary vertex v, its full subtree still satisfies vW(Tᵥ)=2^Kᵥ by cancellation. Set hᵥ=Kᵥ−L≥1, U=∑2^(−hᵥ). Expansion of the product gives U<1.

The [identity using independently marked vertices](DYADIC-SUBTREE-TAIL.md) holds for any such rooted forest: mark v with probability 1/(v+1) and let Z count the marked vertices that have no marked strict descendants. Then u(U−T)=E[(Z−1)₊]. Its derivation uses only the subtree identities and W=1/H, independent of the factorization of d. With the two full chains (2X−1,4X−3) and (8X−1,16X−3), the two-chain bound from that proof gives

    (9/64)u ≤ U−T ≤ (9/64+W²/16)u.

The lower bound for T gives (T−1+u)/u≥−u²/(1−u²), and H>1/(1+u) gives (T−1+u)/u<u. Since X≥32, we obtain

    1/8 < 9/64−1/1023 ≤ (U−1+u)/u
        < 1/32+9/64+(33/32)²/16 < 1/4.

Thus after carrying duplicate exponents, the finite dyadic expansion of U contains places 1,…,L, followed by L+3 and at least one place ≥L+4. Carrying can only decrease the number of terms, the sum of their exponents, and the number of terms above any fixed threshold. In the original forest we therefore have N≥L+2 and ∑hᵥ≥L(L+1)/2+2L+7, with at least one original hᵥ≥L+4.

Finally v=2^(L+hᵥ)/W(Tᵥ)>2^hᵥ(X−1). This gives a prime >2^(2L+3). The full product of these distinct odd divisors of n also gives

    n > 2ᵃ [2ᴸ/(1+u)]^(L+2) · 2^[L(L+1)/2+2L+7]
      > 2^[a+(3L²+9L)/2+6].

Here (1+u)^(L+2)<2 for L≥5 by the binomial expansion and (L+2)/2ᴸ≤1/2. Substituting L≥2·10¹¹ proves the stated bounds. Under the stronger hypothesis Ω(m)>R+1, the [prime-power cutoff](HUNDRED-BILLION-CUTOFF.md) separately gives a≥2·10²² and hence n>2^(8·10²²). The full statements are written proofs supported by exact finite replays. Their Lean formalizations are incomplete.

## Several components and the twin Mersenne exponent conjecture

The [squarefree odd-support classification](SQUAREFREE-ODD-SUPPORT.md) leaves only the index d=3 as a possible free odd-support squarefree component. Let η be 1 if this free component occurs and 0 otherwise, and put

    k = max(0, τ(m)−R−1−η).

Then at least k distinct free components have odd support and non-squarefree index. Their parameters s are distinct, since equal s would require the same ordinary least terminal. Each produces the twin Mersenne exponent pair (2s+1,2s+3). The [first-missing-vertex proof](PERIODIC-FIRST-MISSING.md) gives 645120 dividing s+1, and the unrestricted cutoff gives s≥10¹¹. These two facts together give s≥100000051199.

Write s₀=100000051199 and P=645120. Sorting any k of the components gives sᵢ≥s₀+iP for 0≤i<k. The components have disjoint ordinary vertices. Applying the per-component count and product proofs above therefore gives

    number of ordinary odd prime factors ≥ k(2s₀+2)+P k(k−1),

and for k≥1,

    log₂(n) > a + ∑_{0≤i<k} [6(s₀+iP)² + 9(s₀+iP) + 6].

In particular, one excess component forces at least 200,000,102,400 ordinary odd prime factors. In the logarithmic bound the factor 2ᵃ is included just once, since the subproducts being multiplied here contain only odd primes.

Liang Li's [twin Mersenne exponent conjecture](https://mathoverflow.net/questions/403391/twin-mersenne-exponent-conjecture) asserts in particular that the largest such pair is (17,19). That assertion would imply τ(m)≤R+1+η for every n in this binary-valuation class. Unconditionally, any counterexample to that divisor bound produces a pair above 200 billion, and unbounded τ(m)−R across such integers would imply infinitely many distinct twin Mersenne exponent pairs. The implications above leave the twin Mersenne conjecture open.
