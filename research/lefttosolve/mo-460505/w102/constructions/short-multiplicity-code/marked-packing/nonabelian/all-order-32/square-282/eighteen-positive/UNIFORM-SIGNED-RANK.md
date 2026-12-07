# A uniform incidence proof of full signed rank

The thirteen weight-one points and five weight-four points in the regular ternary histogram (13,0,21,5) span all seven vector dimensions. The following proof does not need a classification of their host layouts, an isotropic-space enumeration, or the position of the pivot.

Suppose a projective hyperplane H contains these eighteen signed points. Call them lights and maxima respectively. Let t be the number of the 21 weight-three points (heavies) inside H and p the number of nonpivot host planes contained in H. The nonpivot positive marks form a cap; each nonpivot host contains exactly four of them. An exterior host meets H in at most a projective line, hence in at most two positive marks.

For a nonpivot host P, write l, k, h for its counts of lights, maxima and *interior* heavies. Then

    l(k+h) ≤ l + 2 [P lies in H].

For an interior host, k+h=4−l and this reduces to l(4−l)≤l+2 for 0≤l≤4. For an exterior host, l+k+h≤2, so either l=0 or k+h≤1.

The sum of l over all hosts is 39. The left side counts two kinds of joined pairs, each exactly once by unique pair ownership. First, every maximum has 36 nonpivot neighbours among 38 other marks, so at least eleven of the thirteen lights are its neighbours. There are at least 55 maximum–light edges. Second, an interior heavy has 27 neighbours. At most five can be maxima and at most twenty other heavies, leaving at least two lights. There are at least 2t interior heavy–light edges. Thus

    55+2t ≤ 39+2p,      so p ≥ t+8.

Write q for the internal pivot-host count and e for the indicator of the pivot lying in H. The exact weight of H is 33+3t+12e; the hyperplane identity gives p+q=t+3+4e≤t+7. This contradicts the preceding inequality and proves the full-rank assertion.

The earlier six-full saturation proof still supplies its detailed degree and dense-cap information in rank seven. The finite seven- and eight-full subcase exclusions independently agree with the stronger uniform conclusion. The registered theorem and rank-seven realizability remain open.

## A cut for any projective flat

For any flat U, take any subset L of r interior positive nonpivot marks. Write B for the remaining interior positive nonpivot marks and p_U for the number of nonpivot host planes contained in U. Apply the same per-host bound with l the number of marks in L and k+h the number in B. It yields

    E(L,B) ≤ 3 sum_{y in L} w(y) + 2p_U.

If n is the total number of positive nonpivot marks, a point x misses n−1−9w(x) of the others. Thus the left side is at least the greater of the following two quantities:

    sum_{x in B} max(0, r−(n−1−9w(x))),
    sum_{y in L} max(0, |B|−(n−1−9w(y))).

At fixed r, to maximize the first lower bound minus the weight cost, choose the r lowest weights as L. For the second lower bound, choose the r largest individual scores max(0, |B|−(n−1−9w))−3w. These two sorts suffice to optimize the bound over every subset size; no particular coordinates are required.

For (13,0,21,5), 931 count profiles (pivot indicator, number of interior lights, maxima and heavies) pass the hyperplane weight identity with a nonnegative total of contained hosts and weight at most 75. The subset bound alone excludes 93 of those profiles, including every one of the 26 profiles in that list with all eighteen signed marks. The complete integer witnesses are in subset-cut-profiles.json. They concern compatibility with the listed weight tests and need not represent physically realizable sections.

Run `node verify-subset-cuts.mjs` to regenerate the entire profile list. The stock Lean module formalizes the per-host inequality, its sum, the two degree bounds and the resulting uniform contradiction from the incidence and weight hypotheses.
