# A signed rank derivative from the two rotation and shear tests

Let Q=SL₂(ℤ/n)/{±I} with s,t,t⁻¹, n≥5. For any r≥3 write X=L_r and Y=L_(r−1) for the true one-root word spheres. A point x∈X is rotation-blocked if xs∉Y. For such x write

    C(x) = { y=x t^e ∈Y : e=±1 and ys∉X }.

Let c_i count the blocked x with |C(x)|=i, i=0,1,2. Let w count y∈Y with ys∉X such that neither of yt,yt⁻¹ is a rotation-blocked point of X. Then at every radius,

    h_(r−1) − h_r = w+c₂−c₀.

For the actual signed group put e_i=g_i−2h_i, the usual pure-translation correction computed from the split signed lifts. It follows that

    g_(r−1) − g_r = 2(w+c₂−c₀)+e_(r−1)−e_r.

In particular one can drop the nonnegative w and obtain a test needing only the current forced children, their two-step right marks, and signed pure-translation data. A rebound with e_(r−1)≥e_r requires more fully obstructed blocked points than the combined untouched and doubly available points, unless one is asking only about equality.

To prove the identity, first reserve the distinct y=xs for every rotation-admitting x∈X. The sets C(x) lie off those reserved y. These sets are pairwise disjoint by the older geodesic braid in geometry/terminal-translation-predecessors.md (5b9f38b5e036e723c78fc72a326946e99a21fdfa). Here is the cancellation argument. If y t and y t⁻¹ both have distance r, a shortest spelling of y cannot end in either shear, since one child would then have distance at most r−2. It therefore ends in s. The preceding letter exists for r≥3 and must be t^e for some sign e. In the child y t^e the final three marks t^e s t^e can be changed to s t^(-e) s. This supplies a shortest spelling ending in rotation and rules out the simultaneous blocking of the two children. Thus all reserved y and all C(x) account for precisely |X|+c₂−c₀ sites, with the remaining sites exactly those counted by w. This is a quantitative repackaging of the earlier disjointness lemma with an explicit complementary two-mark test.

## Physical original terminal and nonterminal checks

In eight preexisting W248 terminal files (listed by the companion inventory), the original signed terminal support is available at 157 odd levels n≥5, with maximum sampled n=993. The 1,950 paired top projective points are exactly the true projective top X when any such point exists: every other signed sign above a true projective top also has the signed terminal height. Only 112 are rotation-blocked. Among these, 68 have two available shears and no obstruction, 30 have only one inward shear and it is available, and 14 have two inward shears of which one is available. Thus c₀=0 at all 157 levels, and choosing only genuine right predecessors matches the entire paired projective top directly. The original signed comparison must in addition account for unpaired terminal signs.

For finite terminal-to-signed use, compute the residual signs explicitly. If X is the set with both signs at D and Y its projective exterior, some y∈Y could have *one* sign at D in general, in which case each such lift removes one available signed predecessor from the projected count. Thus the safe actual deficit allowance is twice the number b of split terminals: the proposed signed enough condition is 2(c₂−c₀)≥2b. One b pays those additional sources and a second pays potentially occupied signed targets. With the two-sided Y membership from the actual support one can instead deduct just those split signs actually inside the chosen target set. In this finite census none of the selected projective targets has a split terminal sign. The conservative 2b test succeeds at 147 of 157 levels and the actual target allowance succeeds at 149. The eight remaining levels are 49,81,87,89,249,333,659,973, each with two split signs and zero double-clean surplus; the original comparison there is known by separate means. The paired projective matching itself is independent of these signed exceptions.

An independent full original BFS at every odd n=5,7,…,59, including all rotations of both signs, checks the signed inequality at every r≥3 using its literal e correction. Out of 153 actual comparisons past the first global peak, the sufficient test c₂−c₀ with the signed correction, even omitting w entirely, proves 76. These include 48 of the 125 strictly nonterminal positions, and 22 of these 48 allow c₀>0. The general local identity is an equality and does not itself prove where its sign changes. Earlier genuine examples of failed inward Hall matchings are consistent with this calculation. The complete registered conjecture remains open.
