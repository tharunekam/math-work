# Linearly many distinct prime divisors near every input

For every fixed b>0 there is a constant c_b>0 such that, for every sufficiently large integer n, there are at least c_b log n **distinct admissible residuals** n−F_s−F_t², with F_s+F_t²≤exp(b√log n), to which one can assign **pairwise distinct prime divisors** exceeding c_b log n log log n. The residuals are odd, s,t≥2, and at least one Fibonacci number is odd. The conclusion holds for every input of each parity, independently of any conjecture about prime representations. This also works with a prescribed set of c_b log n forbidden primes after shrinking c_b.

More generally take K≥12 and K²≤log₂ n. Use s∈[2,K+1] and t∈[K+3,2K+2]. Retain s≡1 mod 3 and t≡0 mod 3 for even n or t≡1 mod 3 for odd n. This makes the residual odd and the original odd-term condition true. There are m≥⌊K/3⌋²≥K²/16 pairs. They yield distinct shifts: linear Fibonacci values increase, and consecutive square levels are separated by more than the largest linear summand because t>max(s) and F_{t+1}²−F_t²>F_t. All shifts are ≤2^(5K), and n−x≥n/2 in this range.

## Uniform control of the prime factors in an arbitrary set

For 0<ε≤1/2 and ANY J≤(εK/8192)² distinct odd primes S, at least m/2 of the distinct residuals r=n−x satisfy
$$
r_S:=\prod_{p\in S}p^{v_p(r)}\le n^\varepsilon.
$$
For each p∈S discard one index x_p maximizing v_p(n−x). This discards at most J shifts in total. If p divides any other residual r, then p^{v_p(r)} also divides (n−x_p), hence the nonzero difference x−x_p. It follows that v_p(r)log₂p≤5K, including ties.

Write T_p for the exact Fibonacci-pair period. For fixed t, the equation F_s=n−F_t² mod p covers at most four s per period: at fixed x=F_s and each parity of s, Cassini gives at most two possible next coordinates. Thus the p-divisible pairs in the K-by-K rectangle have size at most 4K(K/T_p+1). This estimate also bounds the restricted subgrid. Meanwhile the **reciprocal periods of an arbitrary J distinct primes** satisfy Σ_{p∈S}1/T_p≤2√J. For fixed t the primes of period t divide F_t, so there are at most t of them because F_t≤2^t. Up to R=⌊√J⌋ their total reciprocal-period weight is at most R; the remaining primes contribute at most J/(R+1). For J=0 the assertion is immediate.

Summing all surviving small-prime contributions and dividing by the original m gives at most
$$
320(2K\sqrt{J}+J) < \tfrac14\varepsilon K^2 \le \tfrac14\varepsilon\log_2 n.
$$
Markov discards at most m/4 extra shifts for which log₂ r_S>ε log₂ n. Since J≤m/4, at least m/2 shifts remain. Each of these has a divisor coprime to S at least n^{1−ε}/2.

## Obtaining the large, distinct divisors

Fix ε=1/2 and let J₀=⌊(εK/8192)²⌋. Reserve the first ⌊J₀/3⌋ odd primes, and, if desired, another ⌊J₀/3⌋ arbitrarily specified primes. At each of ⌊J₀/3⌋ steps adjoin the earlier selected primes to the forbidden set. At least m/2 residuals still have a cofactor >1 outside this set, and fewer than m/2 shifts have been used. Choose a new shift and one such prime divisor. The assigned primes are distinct, and their minimum is ≫K² log K by the elementary upper bound π(x)≪x/log x. The constants are absolute for this parametrization. This holds for each K tending to infinity under K²≤log₂ n.

Finally choose K=⌊c√log n⌋ with any fixed positive c small enough that K²≤log₂ n and 5K log 2≤b√log n. The result follows. Taking smaller K also gives a matched family of size ≫(log R)² for shifts ≤R whenever log R≤c√log n. The entire argument uses elementary arithmetic and the Fibonacci-pair period; the earlier finite 35-slot exclusion and the analytic estimates for actual primes are independent of this proof. In particular these divisors are allowed to be proper divisors of their matched residuals.
