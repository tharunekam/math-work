# An interval test using forced collisions, and its shallow-sieve limit

After fixing residue choices for the small primes, let S be the remaining sites in [1,H]. For each remaining prime p, C(p,r) is the subset of S congruent to r mod p. Fix a forest F on these primes. For an assignment of one residue per prime write Cₚ for its chosen row. The union has cardinality at most

    Σₚ |Cₚ| − Σ_{pq ∈ F} |Cₚ ∩ C_q|.

A site hit k > 0 times contributes k minus the number of forest edges among those k primes. The induced graph is a forest, so this is at least 1. Sites hit zero times contribute zero. The same bound holds with arbitrary nonnegative weights on the sites. In rooted form, the sum counts each root row and the sites in each child row outside its parent's row. The accompanying Lean lemma forest_capacity states this finite inequality.

If the maximum of this expression over all row choices is less than |S|, every assignment leaves a hole. For a single forest edge pq, this replaces the sum of the two separate capacities by the maximum of |C(p,r) ∪ C(q,s)| over r,s, keeping the other capacities as before.

At H=40 and x=23 there are 30 choices for the rows mod 2, 3, 5. The singleton capacity sum certifies holes in 26 cases. A single edge between 11 and 17 certifies holes in all four remaining cases. For example, the profile (0,0,2) leaves the sites 1,5,11,13,19,23,25,29,31,35. The only two-site rows modulo 11 are {1,23} and {13,35}; the only two-site row modulo 17 is {1,35}. Thus the joint capacity is 3. The remaining singleton capacities for 7,13,19,23 are 2,2,1,1. At most nine of the ten sites can be covered. The command `python verify_forest.py` checks all 30 profiles. This rederives the known finite upper bound Y(23) ≤ 39.

## Restriction at a shallow cutoff

Give each remaining prime p an independent uniform residue. Let L = Σ 1/p. For every site the expected forest score is L − Σ_{pq ∈ F} 1/(pq). Root the components and orient the edges towards their children. If every remaining prime exceeds z > 1, charge each edge to its child to obtain

    Σ_{pq ∈ F} 1/(pq) ≤ (1/z) Σₚ 1/p.

Consequently the maximum score of any fixed forest, even one chosen after seeing S and the weights, is at least |S| L(1−1/z) for unit weights, or the same factor times the total site weight. When L(1−1/z) ≥ 1 the maximized forest bound cannot certify a hole. This obstruction includes every pairing of primes and every choice of a single tree optimized for the observed survivor sites. It does not cover choosing the forest individually for each full assignment before maximizing over assignments, since that changes the order of minimization and maximization.

By the prime reciprocal asymptotic, for fixed 0 < α < 1 the primes between xᵅ and x have reciprocal sum tending to log(1/α). Hence for every fixed α < 1/e, all sufficiently large x are obstructed for all survivor sets at that cutoff and all fixed forests. At deeper cutoffs even the existence of sites remaining after the first sieve still needs proof at the conjectured scale.
