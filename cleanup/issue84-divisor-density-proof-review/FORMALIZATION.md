# Formalizing the A071324 median question

The exact goal is the existence of a real number c for which the positive integers n satisfying χ(n)/n > c have natural density 1/2. The OEIS question gives approximately 0.726 as an empirical observation and does not require a numerical bound or uniqueness. The adjacent file `A071324Statement.lean` expresses the original decreasing-divisor definition in ℤ and counts the strict inequality on [1,N]. It defines a proposition and contains no declaration proving it. At the time of this assessment the file had not been compiled, and the public site's cached problem response said there was no registered ID under `oeis-a071324`. [Original question](https://oeis.org/A071324)

## A finite proof that avoids constructing a random integer

Write A(n)=χ(n)/n for n≥1. In increasing divisor order it is the alternating sum of reciprocals, starting with +1. Let A_Y restrict this sum to divisors at most Y, for an integer Y≥2. The decreasing-reciprocal alternating remainder gives |A−A_Y|≤1/Y uniformly. The function A_Y is periodic on the positive integers, with lcm(1,…,Y) a period. Pairing the terms also gives 1/2≤A≤1.

For an integer set E let u(E) be the limsup of its fractions in [1,N]. For a fixed real t set η=inf_{ε>0} u({n : |A(n)−t|<ε}). To prove η=0, suppose η>0 and set

    B_Y = {n : |A_Y(n)−t| ≤ 2/Y}.

This periodic set has natural density. The open bands of radii 1/Y and 4/Y sandwich it, so d(B_Y)≥η and d(B_Y)→η. The following argument removes a fixed positive proportion of good residue classes inside B_Y while staying a definite, possibly Y-dependent, distance away from t.

**Elementary prime bound.** For N≥2,
\[
 \sum_{p\le N}\frac{\log p}{p}\le 2\log N.
\]
Indeed, each integer n≥1 satisfies ∑_{p|n}log p≤log n because the product of its distinct prime factors divides n. Sum this over n≤N. The contribution of a prime p is floor(N/p) log p, and floor(N/p)≥N/(2p) since N/p≥1.

Let S_Y(n)=∏_{p≤Y}p^{v_p(n)}. Its mean logarithm over [1,N] is at most ∑_{p≤Y}log p/(p−1)≤4 log Y, uniformly in N. To see the first bound, expand v_p into the sum of the indicators of p^e|n and use floor(N/p^e)/N≤p^(−e). Choose a fixed integer C with 4/C<η/2. The upper density of S_Y(n)>Y^C is at most 4/C. Each specified value S≤Y^C of S_Y defines a periodic cell: it fixes the valuation at each prime ≤Y, including zero, by a congruence test modulo p^{v_p(S)+1}. On this cell A_Y is determined. Consequently B_Y contains good cells of total density at least η−4/C.

**Finite prime shell.** Set U=Y^{C+1}. Let V be the first integer beyond U with ∑_{U<p≤V}1/p≥1/2. Divergence of the prime reciprocal series supplies this cutoff, and the first jump makes this shell sum at most 1. Set Z=32V. The preceding prime bound gives ∑_{Y<p≤U}1/p≤2(C+1); the final interval ∑_{V<p≤Z}1/p≤32 follows even when all integers there are counted. Thus ∑_{Y<p≤Z}1/p≤2(C+1)+33. The inequality log(1−x)≥−2x on [0,1/2] gives
\[
 b=\prod_{Y<p\le Z}(1-1/p)\ge \exp[-2(2(C+1)+33)].
\]
Within each small-prime cell, the alternatives “no shell prime divides n” and “exactly one shell prime p divides n, with U<p≤V and v_p(n)=1” retain respective proportions b and b∑_{U<p≤V}1/p≥b/2. These are finite Chinese-remainder counts. At a chosen p the count ratio of valuation 1 to valuation 0 is exactly 1/p. Thus either alternative removes at least a fixed fraction c₀>0, independent of Y, from the chosen cell.

**Uniform separation.** All divisibility tests through Z agree with S in the first alternative, and with Sp in the second. In each case |A(n)−A(S or Sp)|≤2/Z. Because p>S, the positive divisors of Sp in increasing order come in two ordered blocks, the divisors of S and p times those divisors. Thus |A(Sp)−A(S)|=A(S)/p≥1/(2V). Put g=1/(2V). If |A(S)−t|≥g/2 choose the first alternative. Otherwise choose the second for all eligible p. Since 2/Z=g/8, every chosen integer has |A(n)−t|≥3g/8.

The union E_Y of the chosen shell alternatives inside the good cells in B_Y is a finite union of periodic sets. Its density is at least c₀(η−4/C). For any ε<min(1/Y,g/4), the ε-band about t lies in B_Y minus E_Y. Taking upper densities gives η≤d(B_Y)−c₀(η−4/C), contradicting d(B_Y)→η. No stochastic independence beyond finite CRT enters this proof.

For every t, the symmetric difference between {A>t} and its periodic approximation {A_Y>t} is contained in {|A−t|<2/Y}. Its upper density tends to zero, so the former set has a natural density F(t). For nearby u and t, the symmetric difference of the two strict threshold sets lies in an arbitrarily narrow band about t. Hence F is continuous. Since F(0)=1 and F(2)=0, the intermediate value theorem supplies the required real c. This proves the ordinary mathematical assertion on paper.

## Dependencies checked at the exact Mathlib revision

The previously successful hosted environment runs Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The following names were read from source files at that revision. The Lean statements corresponding to the application-specific bridges below still have to be written and proved.

| Needed operation | Available source | Work specific to this result |
| --- | --- | --- |
| Sorted divisors, division involution | `Nat.divisors`, `Nat.mem_divisors`, `Finset.sort`, `Finset.pairwise_sort`, `Finset.mem_sort`, `Finset.map_sort`. [Divisors](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Divisors.lean) and [finset sorting](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Sort.lean) | Compare the sorted lists under d↦n/d for positive n. Prove reciprocal order, the truncation bound, and the ordered-block identity for p>S. A finite antitone-list induction gives the required alternating bound without constructing a series. |
| Period averages | `Nat.filter_Ico_card_eq_of_periodic` for one block, `Function.Periodic.map_mod_nat`. [Pinned periodic counting](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Periodic.lean) | Split [1,N] into full periods and a remainder smaller than the period. Connect this density to the file's fraction; prove finite disjoint additivity, monotonicity of upper density, and convergence from periodic approximations bounded in upper density. |
| Coprime residue counts | `Nat.chineseRemainderOfFinset` and `Nat.chineseRemainderOfFinset_lt_prod`. [Pinned CRT](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/ChineseRemainder.lean) | Count allowed tuples of residues for several coprime prime powers, then translate to relative densities for a periodic cell. Selecting valuation one requires testing p². |
| Prime shell selection | `Nat.Primes.not_summable_one_div` proves divergence and `one_half_le_sum_primes_ge_one_div` already gives a finite tail of mass ≥1/2. [Pinned prime reciprocal sum](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/SumPrimeReciprocals.lean) | Choose the least cutoff and bound the overshoot; prove the elementary log-prime bound above and the averaging/Markov inequalities for S_Y. The pinned `Chebyshev.theta_le_log4_mul_x` is available if desired. [Pinned Chebyshev](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean) |
| Atomlessness and median | Real limsup, infimum and IVT are part of `import Mathlib`. | Prove the finite band-removal argument with explicit quantifiers. Define F from the two-sided natural density at each threshold, bound its modulus at each t by narrow-band upper densities, and apply IVT. |

The original probabilistic proof is a second option. The pin supplies `ProbabilityTheory.geometricMeasure` and `geometricMeasure_real_singleton` (using success probability 1−1/p), independent evaluation under `iIndepFun_infinitePi`, and `MeasureTheory.Integrable.tendsto_eLpNorm_condExp` for a filtration generating the sigma-algebra of the integrable real function. It also supplies `tendsto_iff_forall_lipschitz_integral_tendsto` and `ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto` for weak convergence. Using these still requires constructing the valuation model, identifying cylinder laws with integer densities, proving measurability, and controlling individual level sets. I found no packaged result in the inspected sources performing those steps for this function. The prime-number-theorem module `Mathlib.NumberTheory.LSeries.WeakPNT` listed by more recent documentation is absent from the pinned umbrella import list. No Mertens asymptotic or PNT is needed by the finite proof. [Geometric law](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Distributions/Geometric.lean), [product independence](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Independence/InfinitePi.lean), [conditional expectations](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Martingale/Convergence.lean), [weak convergence](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Portmanteau.lean)

## Implementation assessment

A kernel proof appears practical as a dedicated formalization project. No missing deep theorem has been identified in the finite route. The main work is assembling exact finite divisor order, exact CRT counts on prime-power cells, upper-density estimates and their quantitative composition. The initial target file alone has no proof body and is insufficient for a root checker. For verification, compile the divisor-order/truncation lemmas first, the independent density/CRT lemmas second, then the concentration argument and the full theorem with an axiom audit. The present assessment records no such completed run.
