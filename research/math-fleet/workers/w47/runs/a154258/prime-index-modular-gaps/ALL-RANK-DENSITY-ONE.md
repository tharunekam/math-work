# A density-one sieve containing two prime factors at every prime Fibonacci rank

For each prime ℓ≥7, let rℓ=P(Fℓ) and Rℓ=P(Lℓ), where P is the largest prime factor. These are distinct primes, of Fibonacci zero ranks ℓ and 2ℓ respectively. All the selected primes across different indices are distinct. Unlike a sparse selection of rank indices, this set B contains both rank types for EVERY prime index ℓ≥7.

For every function f(n)>0 tending to zero, the set of integers n with the following two properties has natural density one. At least f(n)(log n)² distinct positive odd integers of the form n−F_s−F_t², all lying in [n−O(√n),n], are divisible by no member of B. At least f(n)log n such integers admit mutually distinct ordinary indices and mutually distinct squared indices. Absolute factors in the bounds may be absorbed by applying the assertion to a constant multiple of f. The assertion does not require the surviving integers to be prime.

## The tail over the two actual prime factors

Put φ=(1+√5)/2 and ψ=(1−√5)/2. Stewart's Theorem 1 concerns the largest prime factor of the homogeneous cyclotomic value Φ_m(φ,ψ). The hypotheses hold since (φ+ψ)²=1, φψ=−1, and φ/ψ is not a root of unity. For an odd prime ℓ,

    Φ_ℓ(φ,ψ) = (φ^ℓ−ψ^ℓ)/(φ−ψ) = Fℓ,
    Φ_(2ℓ)(φ,ψ) = (φ^ℓ+ψ^ℓ)/(φ+ψ) = Lℓ.

Stewart's bound P(Φ_m)>m exp(log m/(104 log log m)) for sufficiently large m implies that the tail

    T(Y) = Σ_(prime ℓ>Y) (1/rℓ + 1/Rℓ)

is O_A((log Y)^(−A)) for every fixed A>0. In fact for any A, at sufficiently large m the exponential factor exceeds (log m)^(A+2). Sum the resulting majorant 1/(m(log m)^(A+2)) even over all integers m>Y. In particular the reciprocal series over B converges. Consequently #{q∈B:q≤X}=o(X): split at any fixed cutoff Q and bound the contribution beyond Q by XΣ_(q>Q)1/q.

Source: C. L. Stewart, “On divisors of Lucas and Lehmer numbers,” *Acta Mathematica* **211** (2013), 291–314, Theorem 1, equation (7), [DOI 10.1007/s11511-013-0105-y](https://doi.org/10.1007/s11511-013-0105-y).

## Pointwise lower bound from small-rank primes

Fix a dyadic target interval N≤n<2N and K=floor(log₂ N/24). For each t=2,…,K choose a=3 or 4 according to n mod 2 and the parity of F_t, so that all candidates using floor(K/2)≤j<K and s=a+12j are odd. Every such residual is positive and at least n−17√n for large N. The rectangle separation in `SHORT-RANK-SIEVE-WINDOWS.md` makes the numerical residuals distinct for different (s,t).

For each ℓ≤Y, each of rℓ,Rℓ excludes at most two j modulo ℓ for a fixed t and target, by the rank and Cassini argument. With both primes present, at least ℓ−4 local classes remain. The rank periods ℓ are pairwise coprime, so with Y fixed every row has at least

    J c(Y) − ∏_(7≤ℓ≤Y) ℓ,     c(Y)=∏_(7≤ℓ≤Y) (1−4/ℓ),

survivors after sieving the small-rank primes, where J=K−floor(K/2). These are prime-index products. The finite-period error is uniform in n,t and the parity choice. For fixed Y the finite-error term is eventually less than c(Y)J/2.

It suffices that c(Y) has a reciprocal-polylogarithmic lower bound. Mertens' theorem gives c(Y) ≫ (log Y)^(−4). Even an elementary weaker bound suffices: for σ=1+1/log Y, one has Σ_(p≤Y)1/p≤eΣ_p p^(−σ)≤e log ζ(σ)≤e log(1+log Y). The expansion −log(1−4/p)=4/p+O(1/p²) for p≥7 gives c(Y) ≫ (1+log Y)^(−4e). The tail T(Y) divided by c(Y) therefore tends to zero.

## Averaging only the large-rank losses

For each square index t and each possible ordinary start a, the shifts h=F_(a+12j)+F_t² are fixed over all target n of a given parity in [N,2N). For any selected prime q from a rank beyond Y, the number of n in the interval with q|(n−h) is at most N/q+1, also if one simply ignores the restriction to that input parity. All residuals here lie in (0,2N], so only q≤2N can contribute. Summing over the O(K²) potential j,t,a gives the following upper bound on the total number of large-rank losses over the entire interval:

    O(K² N [T(Y)+#{q∈B:q≤2N}/N]).

The second term in the square brackets tends to zero. Markov's inequality therefore shows that the upper limiting proportion of targets losing more than a fixed constant times c(Y)K² candidates is at most C T(Y)/c(Y). On all other targets there remain at least c₁ c(Y)K² distinct completely sieved candidates, for an absolute c₁>0. Their bipartite graph on ordinary and squared indices has at most O(K) neighbors per vertex. A maximal greedy matching selects at least the edge count divided by twice the maximum degree, hence at least c₂ c(Y)K disjoint witnesses.

Given ε>0, first choose Y so large that C T(Y)/c(Y)<ε. For this fixed cutoff, the positive constants c₁ c(Y), c₂ c(Y) are independent of N and all finite-prefix errors become negligible as N grows. This yields simultaneous per-target quadratic and linear lower bounds except on a proportion at most ε in the large dyadic intervals. For any f(n)→0, the thresholds involving f are eventually smaller than those fixed bounds, with the change from K to log n absorbed into the constants. Letting ε decrease to zero proves the claim on dyadic intervals. The same proof works for every N, not just powers of two. Decomposing [1,X] into the translated intervals [X/2^(j+1),X/2^j] and discarding a small initial segment gives natural density one.

In contrast the explicit sequence F_(12k)+F_b² from `SHARED-RANK-OBSTRUCTION.md` has only O((log k)²) single-row survivors for the fixed square index b and ordinary class 4 modulo 12, even when both prime types are excluded. These exceptional inputs occupy zero natural density and concern one row. The full two-index positive-density, near-n prime-representation problem remains separate.
