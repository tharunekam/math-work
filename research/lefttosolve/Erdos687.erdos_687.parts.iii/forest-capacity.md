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

By the prime reciprocal asymptotic, for fixed 0 < α < 1 the primes between xᵅ and x have reciprocal sum tending to log(1/α). Hence for every fixed α < 1/e, all sufficiently large x are obstructed for all survivor sets at that cutoff and all fixed forests. When 1/e ≤ α < (1+ε)/2 the lower-bound linear sieve still supplies small-prime survivors. Bounding how many the remaining primes can cover is a separate condition. For α ≥ (1+ε)/2 the stated choice of level no longer gives a sieve parameter greater than 2.

## Choosing a forest after seeing all residues

The interval geometry supplies a separate obstruction even to this stronger version. Write r for the number of remaining primes. For any assignment, CRT confines the intersection of a p-row and a q-row to one residue modulo pq, hence its size is at most H/(pq)+1. Every forest therefore deducts at most HL/z + r. By independent uniform residues, some assignment attains total singleton occupancy at least |S|L. For this assignment even the best forest produces score at least |S|L − HL/z − r. Thus the strict inequality |S|(L−1) > HL/z + r prevents certification by assignment-dependent forests as well.

For H asymptotic to x^(1+ε) with fixed ε>0 and fixed α<1/e, the cardinality condition holds uniformly for survivor sets from the sieve through z=xᵅ. Indeed the dimension-one lower-bound linear sieve through z, at level D=H/(log H)^4, has s=log(D)/log(z) tending to (1+ε)/α>2. The divisor-count remainder is at most one per d by CRT. The linear sieve and Mertens' formula then give |S| ≫ H/log x uniformly in the small-prime choices. Here L tends to log(1/α)>1, r=O(x/log x), and H/z is o(H/log x). The finite bound is elementary; this asymptotic application uses the standard lower-bound linear sieve (e.g. Terence Tao, “254A, Supplement 5: The linear sieve and Chen’s theorem”, Theorem 2, https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/).

A sufficient condition for the target would require, at H on the conjectured scale, a cutoff such that every small-prime profile has maximum over remaining assignments of the minimum forest score strictly below |S|. No such estimate is established here, and the obstruction shows it is false uniformly at these shallow cutoffs.
