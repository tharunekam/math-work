# Explicit elementary gain for n versus floor(n/log n) points

All logarithms without subscripts are natural. This ordinary proof gives entirely numerical finite bounds for the unequal planar construction studied in this packet. The two colors have the exact sizes specified below.

Write L=log log n. If L≥14 log 2, there exist disjoint planar sets with n and floor(n/log n) points whose total number of cross distances is at most

7373 exp(−[log(9/5)/√(14 log 2)] √L) n/√log n.

If L≥256 the same minimum also satisfies the following asymptotically stronger bound

7373 exp(−[log(9/5)/34] L/log(2L)) n/√log n.

The bounds concern the larger-color scale. The supplied sets do not have two equal cardinalities. The uniform estimates below use no prime number theorem in progressions.

## A finite supply of split primes

For even N≥8 put P_N=∏_{j=1}^N(j²+1). The last N/2 terms are at least (N/2)², so log₂ P_N≥N(log₂ N−1). The 2-adic valuation of P_N is at most N because odd squares are 1 modulo 4. Every odd prime divisor p is 1 modulo 4, since −1 is a square modulo p.

For an odd such prime the congruence z²=−1 modulo p^a has at most two roots. Given a root u, p does not divide 2u, so p^a | (z−u)(z+u) forces z=u or z=−u modulo p^a. Each root progression contributes at most N/p^a+1 indices through N, and p^a≤N²+1 whenever it occurs. Consequently

v_p(P_N) log₂p ≤ 2N log₂p/(p−1)+2 log₂(N²+1).                                      (1)

For k≥1 take N=2^(4k+2). Independently p≤2^(p−1) and N²+1≤2^N, so (1) is at most 4N. If K is the number of distinct odd prime divisors of P_N, then N(log₂N−1)≤N+4NK. Hence K≥k, and each chosen p is at most N²+1≤2^(8k+5).

A second elementary argument makes the cutoff polynomial in k. Put Y=2k and N=Y^16. Suppose there are fewer than k distinct odd prime divisors. For p≤Y, one has v_p(Y!)≥floor(Y/p)≥Y/(2p), hence

Σ_{p≤Y} log₂p/(p−1) ≤ 2 Σ_{p≤Y} log₂p/p ≤ (4/Y)log₂(Y!) ≤ 4 log₂Y.

For p>Y, the function log₂p/(p−1) is decreasing and k/(Y−1)≤1, giving an additional sum at most log₂Y. Monotonicity follows from log p≥1−1/p, or differentiation. In (1) the sum of the first terms is therefore at most 10N log₂Y. The remaining terms total at most 2k log₂(N²+1)≤66k log₂Y≤N log₂Y, since Y^16≥66k for k≥1. Including the prime 2 gives log₂P_N≤N+11N log₂Y. But the lower bound gives log₂P_N≥N(16log₂Y−1), a contradiction for Y≥2. We can consequently choose k distinct primes p≡1 modulo 4, each p≤N²+1≤(2k)^33.

For either choice define M=∏p, F=∏(2p−1), H=F−1. Because F≥2 and all chosen p≥5,

H/M ≥ (1/2)∏(2−1/p) ≥ (9/5)^k/2.

The first choice gives H≤2^(8k²+6k)≤2^(14k²), while the second gives H≤(2k)^(34k).

## An explicit upper bound for represented integers

Let f(n)=1 if the positive integer n is a sum of two integer squares and zero otherwise. Write S(x)=1+Σ_{1≤n≤x}f(n), including zero. We claim S(x)≤128x/√log x for all real x≥2.

The two-squares theorem makes f multiplicative: split primes and 2 have arbitrary exponents and inert primes p≡3 mod4 have even exponents. For real s>1 absolute convergence gives

F(s)^2 = ζ(s)L(s,χ₄)(1−2^(−s))^(−1) ∏_{p≡3 mod4}(1−p^(−2s))^(−1),   F(s)=Σ f(n)n^(−s).

The alternating series for L(s,χ₄) lies in (0,1]. The dyadic factor is at most 2. The last product is at most ζ(2s)≤2 by integral comparison, as is ζ(s)≤1+1/(s−1). Hence F(s)≤2√(1+1/(s−1)). At s=1+1/log x this bounds Σ_{n≤x}f(n)/n by 2e√(1+log x).

Define λ_f(p^j)=log p for split primes and 2. For inert primes it equals 2log p at positive even j, zero at odd j. It is zero away from prime powers. Prime-by-prime multiplication, or logarithmic differentiation of the absolutely convergent series, gives f(n)log n=Σ_{d|n}λ_f(d)f(n/d). Also λ_f(d)≤2Λ(d).

For all y≥1 the dyadic binomial estimate gives ψ(y)=Σ_{d≤y}Λ(d)≤4(log 2)y. Indeed, ψ(2m)−ψ(m)≤log binom(2m,m)≤2m log 2: each prime power in (m,2m] contributes one in the factorial valuation difference and all other valuation contributions are nonnegative. Iteration gives ψ(2^r)≤2^(r+1)log 2; dominate y by the next power of two.

It follows that Σ_{n≤x}f(n)log n≤2Σ_{m≤x}f(m)ψ(x/m)≤16e(log 2)x√(1+log x). The at most √x integers below √x contribute at most √x to the unweighted sum. Above that threshold log n≥log x/2. Thus

S(x) ≤ 1+√x +32e(log 2)x√(1+log x)/log x.

For x≥e use log x≤x, √(1+log x)≤√(2log x), e<3, log 2<3/4 and √2<3/2 to obtain the stated constant 128 (the resulting coefficient is ≤110). For 2≤x<e there are at most three represented nonnegative integers, which also satisfies the bound. The Euler factor comparison is the same one used in JaviSoto's credited upstream analytic proof. This version gives explicit, coarse constants. [Upstream grid bound at the pinned audit snapshot](https://github.com/lefttosolve2/open-math-agents/blob/34253ebb47f20630816c968afa2d3cb49ca5b6c6/proofs/Erdos661.erdos_661.variants.grid_upper_bound.lean)

## Realizing the two prescribed sizes

For each chosen p the equation a²+b²=0 modulo p describes two distinct lines of p points meeting at the origin. CRT therefore gives exactly F pairs modulo M. In each M-by-M coordinate tile take all H norm-zero residues except the origin in the large color, and only the origin in the small color. Use T-by-T tiles with T=floor(√floor(n/H))+1. This gives HT² and T² distinct points, disjoint by residues. The squared cross distances are multiples of M and at most 2M²T². Dividing by M preserves representability as a sum of two squares since no p≡3 mod4 divides M. Hence the actual complete cross-distance count is ≤S(X) for X=2MT².

If 1≤H≤log n, then H²≤n because log n≤√n for n≥1. We have n≤HT²≤4n: the lower bound follows from floor(n/H)<T²; for the upper bound floor(n/H)≥1 implies T≤2√floor(n/H). Thus we may retain any n of the larger color and floor(n/log n) of the smaller. Since H≤floor(n/H)<T² and M≥1, we get n≤HT²≤T⁴≤X², so √log n≤2√log X. Also HX≤8Mn and X≥2. Combining the bounds,

|cross distances| ≤ 2048(M/H)n/√log n ≤ 4096(5/9)^k n/√log n.                             (2)

For the first result choose k=floor(√(L/(14log 2))). Then k≥1 and H≤exp L=log n, and its floor costs at most a factor 9/5 in (2). For the second choose k=floor(L/(34log(2L))). For L≥256 this is at least one (the function is increasing and the inequality holds at 256), k≤L and 34k log(2k)≤L. Thus H≤log n again. The same floor loss gives 4096·9/5<7373. These are bounds on palettes of explicitly specified integer configurations and remain valid under every trimming of the required sizes. The constants in this ordinary note have not been kernel-checked.
