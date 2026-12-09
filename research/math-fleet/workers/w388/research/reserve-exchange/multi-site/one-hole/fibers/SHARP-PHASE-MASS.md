# Admissible-set counts, the extremal tuple size, and the least CRT probability

For H consecutive integer sites let K=ρ*(H) be the maximum cardinality of a prime-admissible set, and let A_d(H) count such sets of size d. Let μ_z(D) be the probability that D is the **exact** survivor set under independent uniform forbidden rows for primes through z. This equals the frequency of the pattern in one period of the primorial. Logs in exponent estimates are natural.

## Finite counting from the Hensley–Richards cutoff

Put P(y)=∏_{q≤y}q over primes, and let Y(y) be the longest fully covered interval length for these primes. Choose y≤w with P(y)≤w and H≤wY(y). Then every set left after selecting one forbidden row per prime through w is already admissible. This is the cutoff of Hensley and Richards, *Primes in intervals* (1974), Lemma 5*, restated in Gordon and Rodemich, *Dense Admissible Sets*, Lemma 1. The following elementary counting version also records how many classes are available.

Normalize the interval to [0,H). For p>w put K'=ceil(H/p)≤Y(y) and take forbidden residues ρ_q covering all integers 0≤j<K'. Write b_q for the actual old rows. Every representative a∈[0,p) satisfying a≡b_q−pρ_q (mod q) for all q≤y has no old survivor in a+pℤ. Indeed every possible a+jp has 0≤j<K' and is deleted by an appropriate small row. CRT supplies at least floor(p/P(y)) such representatives. The argument also covers intervals translated before assigning the old rows.

Every admissible D is contained in one of the P(w) surviving stocks through w, since at least one small class is available at each prime. Each such stock is admissible and has size at most K. There are at most P(w) choices through w. This proves, simultaneously for all 0≤d≤K,

    binom(K,d) ≤ A_d(H) ≤ P(w) binom(K,d).

A largest admissible set supplies the lower bound. Every inclusion-maximal admissible set is itself one of the low-prime stocks, so there are at most P(w) such maximal sets. For every t≥0 the weighted sum of t^{|D|} over admissible D lies between (1+t)^K and P(w)(1+t)^K. Also 2^K≤Σ A_d(H)≤P(w)2^K.

Take y=floor((log H)/2) and w=max(P(y),ceil(H/Y(y))). The classical Y(y)/y→∞ and θ(y)∼y give log P(w)=o(H/log H). The covering estimate of Ford, Green, Konyagin, Maynard and Tao gives log P(w)≪H log₃H/(log H log₂H log₄H), with log_j the j-fold natural logarithm and H sufficiently large. The prime construction and the upper sieve give K≍H/log H. Thus log₂ Σ A_d(H)=K+o(K). At fixed density d/K the cardinal layers have logarithm log binom(K,d)+o(K) uniformly. Choosing all admissible sets with equal probability yields |D|/K→1/2 in probability, since the binomial tails away from 1/2 are exponentially small and P(w)=exp(o(K)). For fixed t>0 the size under probability proportional to t^{|D|} instead concentrates at tK/(1+t).

## Initial protection costs subexponentially many phases

Uniformly over admissible D, minus the log probability that D survives all rows through H is o(K). Indeed for s=|D| the old probability is ∏(1−ν_p(D)/p). Write L=log H and fix ε>0. For p≤εH/L, the cost is at most θ(εH/L) because there is at least one free phase. Let s≤C₀H/L uniformly by the large sieve and fix C>2C₀. Above CH/L the summand is at most 2s/p. The reciprocal prime sum from CH/L to H is o(1), hence this costs o(K).

In the middle band, every length ceil(H/p) is ≤2L/ε. The fact Y(y)/y→∞ allows one choice y=o(L) with Y(y)≥2L/ε. One explicit justification is that the least such y is at most δL eventually for every fixed δ>0. Then P(y)=exp(o(L))=o(p) uniformly in the band. Using any choices of small classes missing D, the CRT count above gives at least floor(p/P(y)) free p-classes. The negative log price is at most log(2P(y))=o(L) per prime. There are O_C(H/L²) middle primes. Sum and let ε decrease to zero.

One may quantify the saving using the same published FGKMT lower bound. Set G=log₂H·log₄H/log₃H. Discard the trivial price for p≤w₀=C₁H/(LG) at cost O(w₀). For w₀<p≤CH/L choose y=ceil(cH/(pG)), with c sufficiently large for Y(y)≥ceil(H/p) and C₁ sufficiently large after c to ensure y≤L/4. The log scales of y between constant multiples of L/G and L agree uniformly with those of L. Hence P(y)≤H^{1/3} and the per-prime price is O(H/(pG)). The middle reciprocal sum is O(log(2G)/L) by Chebyshev on dyadic bands. Above CH/L, the sum of prime reciprocals is O(log L/L) by Chebyshev on dyadic bands. The total protection cost is

    O(H log(2G)/(L G) + H log L/L²).

## The polynomial tail and minimax phase mass

Set z=H^{A+o(1)} with fixed A>1, α=1/A, and θ=∏_{H<p≤z}(1−1/p)=α+o(1). For any fixed old phase and any specified d out of its T survivors, uniformly

    μ_tail(exact specified subset) = θ^d (1−θ)^{T−d} exp(O_A(T²/H)).

This coarse full-stock bound suffices because T≤K=O(H/log H). W388's earlier *LabelledLifetimes.md* proves a finer relative expansion at the birthday scale and *BernoulliFactors.md* treats the count distribution. Here is a self-contained comparison. In the auxiliary independent process every living label dies independently with probability 1/p at row p. Conditional on the exact final pattern, the B=T−d first death labels are iid on the prime rows, with probabilities θ_{<p}/[p(1−θ)]. Their maximum is O_A(1/H). Requiring distinct labels costs at most O_A(B²/H) in negative log, by exposing them successively. On any such history, when j sites are alive a no-death step has true-to-independent ratio (1−j/p)/(1−1/p)^j; a named death has ratio (1−1/p)^{−(j−1)}. The former has absolute log O(j²/p²), summed O(T²/H); the latter has absolute log O(T/H) on at most B rows. These two elementary likelihood bounds yield the display. True simultaneous deaths are impossible since p>H, so summing over the distinct histories is exact.

Combine the uniform protection cost with T≤K. For every admissible D of size d,

    μ_z(D) ≥ exp(−o(K)) α^d (1−α)^{K−d}.

At A=2 the least mass over all admissible D is 2^{−K+o(K)}: no distribution can assign all 2^K subsets of a largest admissible set more than 2^{−K}. For every fixed A≥2 the least mass is A^{−K+o(K)}. The lower bound now follows since α≤1/2. For the reverse pick a maximal-cardinality D. Its large-prime survival probability is ∏(1−K/p)≤θ^K, by 1−K/p≤(1−1/p)^K. Initial protection already forces the old stock to equal D because that stock is admissible and cannot exceed K.

More generally, let d/K→δ with 0<δ<1. At z=H^{1/δ+o(1)} the least μ_z(D) among all d-element admissible patterns is exp(−K h(δ)+o(K)), for h(δ)=−δ log δ−(1−δ)log(1−δ). Use the previous lower bound with α=δ. The exact-cardinality family contains all binom(K,d) distinct subsets of a maximizing stock, so its least mass is at most 1/binom(K,d). All statements refer to random CRT translates. The unknown asymptotic constant, if any, in ρ*(H) is not evaluated here.

## Literature and checks

Hensley and Richards supply the stopping principle. The FGKMT lower bound supplies the explicit iterated-log rate. Gordon and Rodemich identify the maximum size as ρ*(H) and review its classical bounds. Raso and Venturi, arXiv:2609.08528, compare prime-admissible pattern counts with the survivor count for a different model having rows for every integer, and give an exact inclusion-exclusion formula in that model. Engelsma's tables count admissible tuples of fixed size with smallest member normalized to zero. We count all labelled subsets of a stated interval. No priority assertion is made for the counting consequences.

The arithmetic replay tests every small CRT phase for y=3,5,7 and every larger prime through H at H=P(y)Y(y). It makes 52,014 phase–prime comparisons; 7,830 of these have p≤the number of sites already surviving the small rows, where cardinality alone does not settle the test. The independent subset enumeration checks all cardinal layers and maximal-set bounds in H=2,…,24. At H=24 there are 1,275 admissible subsets, K=7, and 52 inclusion-maximal sets. The proofs above concern all H; the numerical checks use exact finite arithmetic. W383 independently reviewed the small/middle/large protection split and the first-death probability comparison.

The companion Lean source states the underlying progression exclusion for arbitrary finite pairwise coprime positive moduli, with the CRT class computed from the actual target and quotient-cover rows. Its stock acceptance is tracked separately from the paper estimates.

References: D. Hensley and I. Richards, [*Primes in intervals*](https://doi.org/10.4064/aa-25-4-375-391), Acta Arith. 25 (1974); D. M. Gordon and G. Rodemich, [*Dense Admissible Sets*](https://citeseerx.ist.psu.edu/document?doi=544010145f843904442c585e99f3057c93bee2b3&repid=rep1&type=pdf), Lemma 1; K. Ford, B. Green, S. Konyagin, J. Maynard and T. Tao, [*Long gaps between primes*](https://arxiv.org/abs/1412.5029); M. Raso and D. Venturi, [arXiv:2609.08528](https://arxiv.org/abs/2609.08528).
