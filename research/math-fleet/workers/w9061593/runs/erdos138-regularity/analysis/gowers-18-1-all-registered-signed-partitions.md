# All registered k≥6 on paper from Gowers's indicator partition theorem

This proves the actual signed analytic H1 in publication-options/after-four-file/signed-partition, on the four-file source at 7def0ab427ac865bd3b0d20ca2334b6d915de985. The proof uses a published theorem, with an explicit indicator-rounding argument because the registered object is balanced only on its supported origin interval. The published theorem has not been established in this worker's Lean kernel. The existing signed selection and density increment then apply without a further analytic hypothesis on paper.

## Source and normalization

W. T. Gowers, *A new proof of Szemerédi's theorem*, Geometric and Functional Analysis 11 (2001), 465–588, Theorem 18.1, pp. 583–585; see also Lemma 3.1 and Lemma 5.13. [Original paper, Section 18](https://www.cs.umd.edu/users/gasarch/TOPICS/vdw/sz-thm-gowers-proof.pdf#page=119).

Use the following weaker version of the published statement. A true set A in the prime cyclic group of order p, whose real balanced function f_A=1_A−|A|/p has normalized order-s cube statistic greater than α (0<α≤1/2), has an AP partition with at most p^(1−γ) parts and total absolute f_A sums at least γp, where γ=α^(2^(2^(s+9))). The degree in the paper is s−1. Real functions eliminate all alternating conjugations, and replacing each increment by its negative preserves the statistic. To allow even a reading which gives just modular APs, use Lemma 5.13: refine into at most 4p^(1−γ/2) ordinary, nonwrapping integer APs. The triangle inequality preserves the same total discrepancy. We use this more conservative bound throughout.

## Uniform numerical room at the exact registered finite inputs

Fix k≥6, s=max(2, if k odd then k−2 else k−1), m=2^s, η=1/(4096(k+1)^3 2^k), B=2^(k+7), θ=2^(−2^(3B)). Write p=P+1; the registered assumptions include 2M<p≤4M and M^θ≥θ^(−2). Define α=(η/8)^m and γ as above. Then
\[
 0<\theta<2^{-64},\quad m\le\theta^{-1},\quad 1/2>\alpha\ge\gamma\ge\theta^{1/16}\ge 64\theta .
\]
Indeed log₂(1/α)=m(15+k+3log₂(k+1)), and its binary logarithm plus 4 is at most B (use log₂(k+1)≤k and 15+4k≤2^(k+1) for k≥6). Since 2^(s+9)≤2B, log₂log₂(1/γ)≤3B−4. Exponentiating gives the displayed bound. Also p^θ≥θ^(−2) and √(log p)≤θ^(−1/2)p^(θ/2) because θ log p≤exp(θ log p). In particular
\[
 \sqrt{\log p}\,p^{-\gamma/4}\le\theta^{15/2},\qquad
 \sqrt{(\log p)/p}\le\theta^{15/2}.
\]
For the first inequality, γ/4−θ/2≥4θ; for the second, (1−θ)/2≥4θ. Natural logarithms occur in the concentration estimates.

## Simultaneous, genuine balanced-indicator rounding

Let I=[1,M], let δ be the original red density there, and set F=1_red−δ on I and zero elsewhere. Thus |F|≤1, its global mean is exactly zero, and its normalized cube statistic C_s(F)≥η^m. Choose independent g(x)∈{−1,1} with mean F(x), which is possible even when F(x)=±1. On any cube with distinct vertices, the expected product of all m signs equals the corresponding F product. For each pair of corners, coincidence is one nontrivial linear equation in the increments with a coefficient ±1, of probability 1/p. Hence E C_s(g)≥η^m−m²/p, using that products have absolute value at most one.

For each nonempty ordinary AP Q, and also the whole group, Hoeffding gives
\[
 \Pr\big(|\sum_Q(g-F)|>6\sqrt{|Q|\log p}\big)\le 2p^{-18}.
\]
There are at most p³ ordinary APs (start, positive step, length; use step 1 for singleton). Allowing a redundant whole-group test gives a union-failure probability ≤4p^(−15). Since |C_s(g)|≤1, some good outcome satisfies C_s(g)≥η^m/2. For clarity, m²/p≤θ⁶ using p≥p^(4θ)≥θ^(−8), and 4p^(−15)≤4θ⁸; their sum is <α/2≤η^m/2. On this outcome the mean μ of g satisfies |μ|≤6√(log p/p) because F has mean zero. Take the actual set A={x:g(x)=1}; f_A=(g−μ)/2. Both g/2 and f_A have modulus ≤1. Telescoping the m factors on every cube yields
\[
 C_s(f_A)\ge 2^{-m}C_s(g)-m|\mu|/2
 \ge (\eta/2)^m/2-3\theta^{13/2}>\alpha .
\]
The last inequality uses (η/2)^m=4^m α, α≥64θ and m≥1. Thus the *set* hypothesis of the published theorem holds, strictly, for this one outcome. The same outcome controls the discrepancy on every AP that the theorem may select afterwards. No extension of the published statement from sets to arbitrary bounded functions is needed.

## Return its ordinary AP partition to the actual integer interval

Apply the source theorem and, if necessary, its proper-progression refinement to obtain c≤4p^(1−γ/2) ordinary APs Q. By Cauchy–Schwarz, their aggregate rounding error is at most 6√(pc log p), and empirical recentering adds at most p|μ|. Consequently,
\[
 \sum_Q|\sum_Q F|\ \ge 2\gamma p-6\sqrt{pc\log p}-p|\mu|
 \ \ge(2\gamma-18\theta^{15/2})p\ \ge\gamma p .
\]
The probability estimate used only nonwrapping ordinary APs after refinement. If the representation convention for the prime group is [1,p], identify the class zero with p; on [1,M] the physical values are identical. Intersect the integer progressions with [1,M]. Their nonempty intersections are disjoint ordinary APs covering every original index, and all F sums are unchanged. Reverse any negative steps. For each resulting progression split its first integer a into a singleton (represented by base a−1, step 1); any nonempty tail has sites a+tq, 1≤t≤m_cell. Singletons are handled once. This gives at most 8p^(1−γ/2) nonempty registered cells, with explicit positive steps, nonnegative bases, and a genuine bijection of their indexed sites onto I. Splitting can only increase total absolute discrepancy. Since γp≥6θM, the exact large-discrepancy clause follows.

Cells shorter than θM^θ have combined length at most
\[
 8p^{1-\gamma/2}\theta M^\theta
 \le 32\theta M^{1-\gamma/2+\theta}
 \le \theta M .
\]
Indeed γ/2−θ≥θ, and M^θ≥θ^(−2)≥32. The counted red discrepancy of each cell is precisely its F sum. This proves both analytic inequalities in the unmodified signed child, for every registered input including the finite reserve boundary and k≥8. Combined with its elementary signed selection this also proves the higher-order original positive increment for all k≥6 on paper. The implementation status of the two-file signed reduction, its published analytic input, and the original four-file PR remain distinct.
