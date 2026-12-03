# Audit and hereditary consequences of the primitive-height inequality

The distinct positive pairs, support S, cardinalities n,k and finite sum S_n use the definitions in `../construction/NONLINEAR.md`. Its polynomial-height obstruction passes an independent argument check. Independent details and stronger necessary conditions follow. None removes the height dependence of the general bound.

For each supporting prime p put

    L_p(A)=max_{a≠b ∈ A} v_p((a+b)/gcd(a,b)) log p.

In the proof of the height bound, cancellation in a pair with unequal p-adic orders is zero. For equal p-adic orders first divide them out. The remaining gcd is a p-unit, so positive contribution at depth j implies j log p≤L_p(A). Per fixed j the total signed excess is ≤n/2 by opposite-residue orbit counts. For the self-opposite residues modulo 2 the depth-one counts agree exactly. Thus the proof yields the finite estimate

    S_n < (n/2)∑_{p∈S} L_p(A) + kn log(2n).                 (1)

A missing odd p has at most one vertex congruent to zero and can occupy only one member of each opposite pair of nonzero residue classes. For p<2n−1, at least n−(p+1)/2 equal-residue pairs follow from the elementary bound binom(x,2)≥x−1 for x≥1. Every such pair contributes at least one to v_p(|a−b|). Ignoring higher missing-prime depths only weakens the inequality in the required direction. The prime-number-theorem coefficient S_n~n² is obtained by expanding S_n=(n−1/2)θ(2n)−(1/2)∑_{p≤2n}p log p+o(n²).

Let T consist of t distinct primes in S. For odd p∈T, partition the vertices by the sign of their p-free unit modulo p, using the first or second half of the nonzero residues. Retain a larger class. If two retained vertices have equal p-adic orders, their p-free units cannot be opposite modulo p. If their orders differ their normalized sum is also a p-unit. Thus L_p of this subset is zero. For 2∈T use the two classes of odd units modulo 4: equal valuation now gives excess exactly one, and unequal valuation gives zero, so L_2≤log 2. Do this for each p∈T. This yields B⊂A with m=|B|≥n/2^t and the asserted bound for every selected prime. If m≥2 and T contains the t largest L_p of A, with t<k, (1) gives

    S_m < (m/2)[(k−t)L_(t+1)(A) + log 2] + km log(2m),

where L_(j) is the jth largest L_p. Hence in any sequence with n→∞ and k=o(n/log n), every fixed-order statistic L_(j)(A)/log n tends to infinity. The known lower bound k→∞ ensures this is eventually defined. The inequality holds with log 2 omitted unless 2∈T. Consequently growth of arbitrarily few fixed exceptional primes cannot account for the required heights.

Likewise, given fixed C>0, t≥0 and any t excluded supporting primes, every subset A' containing at least n/2 vertices has some pair (a,b) and some other prime p supporting it with p^{v_p((a+b)/gcd(a,b))}>n^C, once n is sufficiently large under the little-o hypothesis. Indeed collapse the t colors in A' to obtain a further B of size ≥n/2^{t+1}. If every prime outside T had cutoff ≤n^C on A', applying (1) to B would give S_m=o(m²), contradicting S_m~m². It follows, by greedy deletion of two endpoints and exclusion of the chosen prime at each step, that for every fixed t one can find t vertex-disjoint pairs with t different prime witnesses satisfying that strict bound. With no constraint on repeated primes, the graph of pairs with primitive height exceeding n^C has independence <⌊n/2⌋; a maximal matching covers at least n−⌊n/2⌋+1 vertices.

The periodic coefficient corollary checked in the parent notes follows from the original estimate with log H≤(1+o(1))log n for a fixed modulus and density. This lower bound is uniform as a statement about each fixed coefficient, although the integer cutoff for the asymptotic may depend on the modulus.
