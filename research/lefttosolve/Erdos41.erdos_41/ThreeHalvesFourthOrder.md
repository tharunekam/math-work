# The sharp B₄ starting exponent for floor((3/2)^n) is 21

Write λ=3/2 and v_n=floor(λ^n). For every nonnegative m, the set {v_n:n≥m} has unique unordered four-term sums, with repetitions, exactly when m≥21.

At m=20 there is a counterexample with index lists (20,23,25,34) and (26,26,31,33). Their value lists are (3325,11222,25251,970739) and (37876,37876,287626,647159), both summing to 1010537. Their multisets differ, so the same example excludes every smaller m.

Suppose there were a nontrivial collision on the tail starting at 21. Cancel common indices from the two sides, leaving equal positive and negative term counts, at most four each. The floor errors are individually in [0,1), so the signed sum S of the corresponding raw powers satisfies |S|<4. The polynomial coefficient argument of `RationalPowerOrder.md` gives S≠0: any nonzero balanced polynomial vanishing at 3/2 must have positive coefficient sum at least 5.

For a zero-subsum-free signed list of at most eight terms, let N be the greatest exponent. The integer recursion from `ThreeHalvesPowerTail.md` gives

    |S| ≥ (2975970728093 / 1969541804367222465762) λ^N.

The displayed constant times λ^54 exceeds 4, so N≤53. For completeness, the recursion begins with normalized sum 1 at gap 0 and seven terms left. At a node with normalized partial sum u, current gap d and l terms left, all subsequent gaps at least j give total remaining magnitude at most l(2/3)^j. Once twice this amount is ≤|u|, use |u|/2 as a lower bound. At smaller next gaps branch over both signs, skipping subtrees with an exact zero partial sum. This covers every zero-subsum-free list, includes early stops, and uses only comparisons of integers after clearing denominators. It visits 131211 nodes and reaches gap 45.

It remains to consider a signed list containing a nonempty exact zero subsum. Its positive and negative exponent supports are disjoint after cancellation. The subsum supplies a nonzero integer polynomial vanishing at 3/2. After removing the initial power of X, the constant coefficient is divisible by 3 and the leading coefficient by 2, by clearing denominators and reducing separately modulo 3 and 2. The two coefficients occur at distinct indices, since a nonzero monomial cannot vanish. Thus the subsum uses at least five terms. Remove it; the remaining list is nonempty since S≠0 and has at most three terms. It is zero-subsum-free by the same minimum-five observation. The independent three-term recursion gives normalized separation ≥1/54. Its maximal exponent is at least 21, whereas already λ^14/54>4. This contradicts |S|<4.

Every possible collision on this tail is therefore reduced to exponents 21,…,53. There are 33 values in this window and binom(36,4)=58905 unordered quadruples. `node verify_three_halves_b4.mjs` checks their pairwise-distinct sums using exact integer exponentiation, division and addition. The result, including both separation certificates and the explicit failure at exponent 20, is recorded in `receipts/three-halves-b4-sharp.json`. This proof combines the written inequalities with native exact computation; its finite enumeration is separate from the pinned B₃ kernel proof.
