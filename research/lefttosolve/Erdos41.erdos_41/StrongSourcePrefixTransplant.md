# Prefix transplantation from a source with stronger sum uniqueness

Let h≥2 and H≥h be integers. Let P be an m-site B_h subset of [0,M] and let A be a finite or infinite B_H set of nonnegative integers. Repetitions are permitted in the definition of B_h. For every integer B≥0 put

    L=(m+1)^max(0,2h−H−1)+(m+1)^(2h−2)/(B+1).

There is a positive rational stretch λ≤C_h L, an integer offset hM+h<r≤hM+C_h L, and a subset T⊆A with |A∖T|≤B for which

    P ∪ {r+⌊λt⌋ : t∈T}

is B_h and has P as its initial segment. The constant depends only on h. In particular, when H=h one can reach λ=O_h((m+1)^(h−1)) with B≤(m+1)^(h−1) deletions. For H>h each additional order of source uniqueness reduces the first exponent until it reaches zero. For H≥2h−1 a separate integral conclusion gives exactly λ=1, r=hM+1, after at most C_h(m+1)^(2h−2) deletions.

## Uniqueness after all possible cancellations

Fix j,k and an integer K. In a representation of K as the sum of j old source terms minus the sum of k source terms, cancel common sites with multiplicity. The resulting two multisets U,V have disjoint supports. Compare them with U′,V′ obtained from another representation of the same type and target. If j+k≤H, the equal sums U+V′ and U′+V each have the same cardinality, at most j+k. Source B_H implies equality of these two multisets. Taking the signed coordinate difference and using disjointness proves U=U′ and V=V′. This conclusion allows the two originally common submultisets to have different sizes. For nonempty A, uniqueness up to order H follows by padding both sides with the same fixed site. The empty source is immediate.

Thus one site deletion kills every representation of a fixed type and target whenever the reduced pair is nonempty. This holds whenever j≠k, even for K=0, by the difference in the two cardinalities. It also holds when j=k and K≠0.

## Choice of stretch

Set b=⌊B/2⌋ and choose an integer Q≥10h sufficiently large compared with L, with a constant depending only on h. If two h-term representations have t tail summands on each side, with 1≤t<h, let Δ be the difference of their two old (h−t)-sums. A harmful equality requires a nonzero integer signed source sum K with |Δ−λK|≤t. Indeed K=0 implies the two source multisets are equal by B_h, so their rounded multisets agree and the old multisets agree as well. Also Δ=0 is harmless since λ>2h. Interchange the two sides so that Δ>0.

For each positive Δ the set of λ∈[Q,2Q] at distance at most t from this resonance has length O_h(1), independently of Δ. For each feasible positive integer K its interval has length ≤2t/K. If K₀ is the smallest feasible K, the largest is at most 2K₀+1, since (Δ−t)/(2Q)≤K≤(Δ+t)/Q and 2t<Q. The resulting harmonic sum is uniformly bounded.

For 2t>H, discard all resonant λ. The number of old parameter pairs at this t is at most (m+1)^(2h−2t)≤(m+1)^(2h−H−1). For 2t≤H, count each resonant old pair as one bad parameter. The integral of their total count over λ is O_h((m+1)^(2h−2)). Hence the set where this total is greater than b has length O_h((m+1)^(2h−2)/(b+1)). Choose Q with a sufficiently large constant so that the discarded sets together occupy less than Q. A rational λ is available because every bad set is a finite union of intervals with rational endpoints. For each of the at most b remaining dangerous old pairs, λ>2h allows at most one integer target K. Remove one site from its unique nonempty reduced pair if the target is represented. This costs at most b deletions.

## Choice of offset

For positive unequal tail counts j<k≤h, write U,V for the old sums of orders h−j and h−k. A harmful equality requires

    dist((k−j)r−(U−V), λℤ)≤h.

Among Q consecutive integer offsets immediately above hM+h there are O_h(1) possible r for each (j,k,U,V). The tested interval for (k−j)r has length at most hQ and the lattice spacing is λ≥Q. Each of the O_h(1) relevant lattice points has a neighborhood meeting only O_h(1) possible integer offsets. If j+k>H, discard every resulting offset. Such choices have total count O_h((m+1)^(2h−H−1)). Otherwise charge each resonant tuple once. All these lower orders together involve O_h((m+1)^(2h−3)) tuples since j+k≥3. There are O_h((m+1)^(2h−3)/(B−b+1)) offsets that receive more than B−b charges. Both exclusions fit within Q after setting its h-dependent constant. At the selected offset, there is at most one integral signed target for every charged tuple. Delete one site of its reduced source pair whenever represented. This costs at most B−b additional sites.

The separation r>hM rules out a comparison with zero tail terms on precisely one side. Pure old sums use P's B_h property. With all h terms from the tail, floor errors smaller than h and λ>2h imply exact unrounded sum equality. The preceding cases exhaust every remaining equality.

## An unscaled cofinite copy

Suppose H≥2h−1. Set λ=1 and r=hM+1. Every mixed comparison with positive tail counts other than the pure h-versus-h case has j+k≤2h−1, except equal pure counts already covered by B_h. At this integral stretch and fixed offset, each choice of old multisets and tail counts specifies the exact signed source target, with no rounding ambiguity. Throw out one site from each realized nonempty reduced pair. Equal tail counts and target zero are harmless. The total number of choices is O_h((m+1)^(2h−2)), since both tail counts are positive. The remaining set has the required B_h property. Alternatively, with r=0 first remove the finite set A∩[0,hM] and repeat the same argument. Thus every B_H source with H≥2h−1 can acquire any prescribed finite B_h prefix by a finite change and **no global motion of its remaining sites**.

For a source satisfying a_i≤D i^β, the rounded construction has b_(m+i)≤hM+C_h L+C_h LD(i+B)^β at all available tail ranks. This is a finite-prefix structural statement. The question whether an infinite cubic B₃ source exists remains open here.

The preceding lower-order argument and the explicit h=3 deletion budget are in [RoundedGraftDeletionBudget.md](RoundedGraftDeletionBudget.md). The reusable signed uniqueness statement is in [SignedCoreUniqueness.lean](finite-packing/SignedCoreUniqueness.lean).
