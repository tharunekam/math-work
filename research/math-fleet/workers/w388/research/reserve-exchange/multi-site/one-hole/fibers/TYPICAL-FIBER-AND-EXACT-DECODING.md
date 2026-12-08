# Typical fiber size and failure of exact phase recovery

For the sieve on H labelled sites write L=log H, J=log L, and let F(D) be the number of distinct full CRT phase vectors producing the observed word D. Every input phase through cutoff X has the same probability, so F(D)=P(X)Pr(D), exactly. Here P(X) is the product of all primes through X.

## Typical information at the critical scale

For X∼c HJ/L², define κ=e^(−γ)/c and let r=∫₀¹min(1,κ/s)ds as in [SHANNON-TRANSITION.md](SHANNON-TRANSITION.md). Then, under a uniform CRT phase,

    −log Pr(D)/X → r in probability,
    log F(D)/X → 1−r in probability.

For κ≥1, the information random variable is always at most log P(X)=(1+o(1))X and its expectation is (1+o(1))X by the Shannon theorem. For κ<1, use the optimizing old cutoff tX with t=κ fixed. Let U, D denote its old stock and the final stock. By the elementary interval variance bound in the companion paper, |U| is concentrated relatively about H V(tX), and |U|−|D| is concentrated relatively about H(V(tX)−V(X)). Indeed its variance is at most twice the sum of the two stock variances, hence O(H/L), whereas the squared mean has order H²/L⁴. This needs no independence from one cutoff to the next.

At each of the P(tX) early phases, the words in this high-probability event arise by deleting at most (1+o(1))H(V(tX)−V(X)) labelled sites from at most (1+o(1))HV(tX) sites. Counting subsets with the binomial entropy bound gives a typical family of size at most exp((r+o(1))X), by the same two terms as the optimized upper bound. The mass of family members with negative log probability exceeding (r+η)X is exponentially small for every fixed η>0. Since negative log probability divided by X is uniformly bounded by log P(X)/X and its mean tends to r, the lower tail also tends to zero. The exact equal-mass input formula gives the fiber assertion.

## A distinct threshold for exact phase recovery

Already at X∼4H/L², with probability tending to one the true observed word comes from at least exp(X^δ) phases, for some absolute δ>0. This ambiguity persists at all larger cutoffs under continuation with the same independently sampled rows. In fact at every X∼c HJ/L² with fixed c>0,

    F(D) ≥ exp(X^(1−o(1))) with probability tending to one.

The exponent notation means that for each fixed η>0 one has F(D)≥exp(X^(1−η)) with probability tending to one, equivalently a sufficiently slow diagonal choice of η→0. For c≤e^(−γ) this coexists with log F(D)=o_p(X) and nearly all input entropy is retained. Thus an observation can have full leading Shannon information while admitting an enormous number of phase vectors.

### Counting empty bins before the final primes

Initially suppose X∼cH/L²; write k=e^(−γ)/c. Take constants a∈(0,1), τ∈(0,1), put z=X^a and y=(1−τ)X. Let T_z denote the old stock through z. It is (1+o_p(1))HV(z) by the same second-moment estimate. Condition on an early phase satisfying this bound. For every p∈(y,X], partition the old sites by their residue modulo p and let U_p be the number of these residue bins empty after the independent rows z<q≤y have run. Every one of those prime rows hits at most one of the j sites in a given class, because their quotient-index diameter is at most H/p=O(L²)<z, and p≠q.

Put θ=V(y)/V(z)→a. Uniformly for every early phase, every such class and every possible j=O(L²), its conditional probability of being empty after those middle rows is (1+o(1))(1−θ)^j. The upper bound follows from the distinct-label recursion in PHASE-DECODING.md. Here the relative lower bound matters. Give the j labels independent survival hazards 1/q, with potential hits independent across labels and primes. Conditional on all independent labels dying, each first-death prime has individual mass ≤1/[q(1−θ)]. Two deaths coincide with probability at most O(j²∑_{q>z}q⁻²/(1−θ)²)=o(1). At any collision-free first-death history with i labels still alive, the actual-to-independent ratio is (1−i/q)/(1−1/q)^i at a no-death step, at least exp(−Cj²/q²), and (1−1/q)^(1−i)≥1 at a single specified death. Summing these disjoint histories loses a relative o(1), since ∑_{q>z}q⁻²=O(1/z). This also handles j=0 exactly.

Jensen's inequality over the p bins gives

    E[U_p | early] ≥ (1−o(1)) p (1−θ)^(T_z/p).

For y<p≤X this lower bound is at least X^(1−ρ₀−o(1)), with

    ρ₀ = k (−log(1−a)) / (a(1−τ)).

Changing the chosen class at one middle q changes U_p by at most 2 ceil(H/q), since only that many original observation sites change their status. The sum of the squared bounds is O(H²/z+X). Bounded differences implies that, if ρ₀<ρ<a/2, with probability tending to one U_p≥X^(1−ρ) simultaneously for every y<p≤X. Indeed the quadratic exponent for a deviation by half the conditional mean exceeds X^(a−2ρ−o(1)), more than enough for the union over all those p. The early-stock event itself already has probability tending to one.

After this entire old stock through y has been fixed, each genuine upper row independently chooses an already empty class with probability U_p/p≥X^(−ρ). Chernoff's inequality now gives at least X^(1−ρ−o(1)) such invisible rows with probability tending to one. Each of these rows can independently be reassigned to any of its U_p empty classes, leaving the old stock, all other upper rows, and hence the final output exactly as before. Distinct alternatives give distinct full CRT phases.

For sufficiently small fixed τ this proof works whenever

    e^(−γ)/c < a² / (−2 log(1−a)).

Taking a=2/3 and c=4 satisfies the strict inequality, since e^(−γ)/4≈0.1404 and 2/(9 log 3)≈0.2023. This is a sufficient constant for nonuniqueness. At X∼c HJ/L² the factor k in ρ₀ is replaced by (e^(−γ)/c+o(1))/J, tending to zero. Every fixed ρ>0 smaller than a/2 is then allowed, proving the asserted growing fiber. Additional primes can preserve any already witnessed ambiguity by imposing the same new rows on both equal words. The preceding high-probability uniqueness through H/L^(2+ε) and the present failure by 4H/L² determine the logarithmic exponent of exact reconstruction; the sharp constant and any secondary factors remain open.

## Finite check

[check-hidden-rows.cjs](check-hidden-rows.cjs) enumerates entire CRT cycles, computes the empty old bins, and compares the product of their sizes across the true invisible rows against the exact final fiber size. The largest certified product in these 36 tests was 1,485 alternative assignments, and four distinct rows can vary simultaneously. All 390,600 phase experiments passed; the total empty-class counts also agree exactly with the observed number of times each independently chosen high row entered an empty class. [Full output](hidden-rows-replay.json).

The probability arguments here are manuscript results. W383 independently reviewed the relative first-death comparison, the bounded-difference normalization, the margin at c=4, and the simultaneous exchange after conditioning on the complete old stock.
