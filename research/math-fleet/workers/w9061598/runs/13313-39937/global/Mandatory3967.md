# A mandatory new simple prime in the simultaneous valuation-six branch

The target remains the uniform bound for the exponent of two in @ApolloLaboratory’s registered H1. The following argument derives the stronger fixed divisor 3967. It combines the cardinality and unitary-product inputs with the separately developed F8/P62 support lemmas of worker W9061598. The two core arithmetic modules, the recorded deterministic finite envelope, and the remaining binding steps have separate verification status in the adjoining receipts.

## The lower bound

Write k=|S|, a=v₂(n), and U for the set of simple odd prime divisors outside the seven fixed divisors 3,5,7,19,31,223,607. All seven are simple by the 5815 floor. If W_U=∏(1+1/q), the exact unitary-perfect equation divided by n is

    W_U = (4196191/4194304) / ((1+2⁻ᵃ) ∏_{z∈S}(1+z⁻ᵉᶻ)).

Here e_z≥2 and z≥5815. The assumptions imply a≥48. For positive q, the elementary union bound gives 1−1/W_U ≤ Σ_{q∈U} 1/(q+1) ≤ Σ_{q∈U}1/q. Consequently that harmonic sum exceeds 449/10⁶. Using the unrounded expression gives 0.00044922058253. In particular U is nonempty.

The unique factor 3 in n already comes from 5+1, so every q∈U is 1 modulo 3. Similarly 5,7,19 are already supplied by 19+1,223+1,607+1. No q∈U can include 3,5,7,19 in q+1. The only available small simple factors are 31,223,607. Every odd prime factor of q+1 divides n.

## Partition into paths

For each q∈U that has a factor p∈U of q+1, assign one such p as its parent. Since n contains p with exponent one, its occurrence in the unitary product can belong to at most one q. Thus each vertex has at most one child and at most one assigned parent. Every edge p to q has q≥2p−1>p. The finite graph is a disjoint union of paths. A root has no U factor in q+1.

If every q≥l, child reciprocals sum to at most l/(2l−1) times the reciprocals of all U. In particular a path beginning at a known prime p has total at most (2p−1)/(p(p−1)). The same bound applies to every descendant subtree here because the assignment leaves only a path.

A root containing 31,223 or 607 in its successor can be charged to one of these three simple primes; each charge occurs at most once. All other roots have q+1=2ᵛm with m a product of repeated primes, repetitions permitted. The condition q≡1 modulo 3 fixes the parity of v for each m. In any such class restricted to q≥l, the first reciprocal is ≤1/l and successive possible arguments increase at least fourfold, so total reciprocal mass is ≤4/(3l). For expressions summed without a threshold, use 1/q ≤ (1+1/l)/(2ᵛm); the dyadic multipliers for a fixed odd m sum to 2/3 if m≡1 modulo 3, and to 1/3 if m≡2 modulo 3.

As a coarse check, zero or one repeated factor gives at most k+1≤17 families. For degree at least two, let ρ=16/5815. The ordered tuples of repeated factors bound the reciprocal sum of all unordered products by ρ²/(1−ρ), an upper bound allowing repeated factors. Thus if every q≥125000, all roots contribute at most 3/l+4·17/(3l)+(1+1/l)ρ²/(1−ρ). After the path factor (2l−1)/(l−1), the total is less than 426/10⁶. This contradicts the lower bound and proves that some unlisted simple prime is below 125000.

## A sharper fixed-prime argument

Assume 3967 is absent. The registered small floor, the checked strong-induction window and the immediate restriction below 5815 show that all q∈U are ≥3968; write T=3968 and C=2²⁶. Distinguish the two marked repeated primes A={13313,39937}. Put s=Σ_{a∈A}1/a and

    u_k = ((2101/2097)/[f_k(13313) f_k(39937)]−1)/(k+3),
    f_k(z)=(z+1)/(z−k−2).

Expansion of the registered product gives Σ_{z∈S outside A}1/z ≤ u_k. Every such z is at least the integer floor in CardinalityFloor.lean.

For the roots with a small factor, enumerate q=2ᵛ d m−1 below C, with d a nontrivial divisor of 31·223·607 and m∈{1,13313,39937}. If instead a root charged to small factor r includes an unknown repeated prime, then q≥2r·floor(k)−1. Two marked repeated factors already give q≥2·13313²−1>C. The contribution for each r is bounded by the maximum of its enumerated path masses and the geometric path bound beyond min(C,2r·floor(k)−1). Counting a candidate that uses two small factors in both maxima only enlarges the estimate.

For the roots without small factors, enumerate q=2ᵛm−1 below C for m∈{1,13313,39937}, and add all enumerated path masses. The three corresponding unenumerated tails have combined root reciprocal sum at most 4/C. Products made only of A with degree ≥2 contribute root mass at most (1+1/T)(2/3)s²/(1−s). For products involving an unknown repeated prime, subtract the known-only ordered word sums from all ordered word sums. The resulting reciprocal bound is u_k/[(1−s−u_k)(1−s)]. Using dyadic coefficient ≤2/3 yields the last generic root term. For each unenumerated root sum multiply by the uniform path bound (2T−1)/(T−1).

At cardinality five, the worker’s F8/P62 theorem implies that the three unknown repeats are 1238926361552897, the fourth witness r≡2 modulo 3, and P62. The first two have residue 2 modulo 3, and P62 is greater than 10⁶⁰. The singleton-degree part of the unknown root term therefore costs only u_k/3+1/(3 P62); the higher-degree remainder still carries coefficient 2/3. This use of the F8/P62 result is explicit. The worker’s independent result excludes cardinality four.

For the finitely many known roots, a sharper path bound replaces the coarse factor of two. A child of p∈U is 2mp−1. If m<31, its only possible prime factor is two: every odd factor of m divides n, and any odd prime below 31 that divides n is already saturated. Hence m is a power of two. The residue modulo 3 leaves only m=1,4,16 in this range, producing 2p−1,8p−1,32p−1. In all other cases the child is at least 62p−1. For four successive levels take the maximum of the refined bounds for these three possible children, and the ordinary geometric bound from 62p−1. Every skipped integer in these three positions or the root lists has an explicit checked proper divisor. Counting a composite as a possible prime could only increase the upper bound.

The reproducible enumerator uses upward rounding to units of 10⁻¹⁵ for all explicit path masses and exact fractions for the infinite geometric tails. At k=5 the total upper bound is below 389.036/10⁶ using the explicit fifth-prime result. At k=6 it is below 445.677/10⁶. Every higher cardinality gives a smaller upper bound, reaching 296.452/10⁶ at size 16. These all contradict the uniform 449/10⁶ lower bound. Thus 3967 divides n and is simple, since 3967<5815. It consumes 31 via 3967+1=128·31. Adjoining it to the fixed prefix narrows the harmonic budget for all remaining simple primes to a lower bound of 197.254/10⁶ and a product surplus below 197.767/10⁶.

The arithmetic certificates and the mathematical forest counting proof above are separate. A canonical Lean declaration deriving the final mandatory-divisor statement from the full H1 hypotheses is still needed; the worker’s final exponent assertion remains open.
