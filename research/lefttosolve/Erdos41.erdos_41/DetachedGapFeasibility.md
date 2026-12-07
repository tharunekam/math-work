# Exact feasibility of prescribed detached gaps over a B_h seed

Let h≥2 and F be a finite B_h set of integers. For each R≥0 write E_R(F) for the differences of two old sums of the same length at most R; the empty comparison includes zero. For nonempty F this is precisely RF−RF, by padding. Given positive integers d₁,…,d_k, the following are equivalent.

1. One B_h extension contains each as the gap of a dedicated fresh pair, with all 2k endpoints distinct and outside F.
2. For every nonzero integer vector m with ℓ=Σ_i |m_i|≤h, the number Σ_i m_i d_i is absent from E_(h−ℓ)(F).
3. Each pair can be placed with center y_i chosen successively, all sufficiently large relative to earlier choices, using the specified endpoints y_i,y_i+d_i. Each center may be taken in an independently specified unbounded subset of the positive integers.

Necessity comes directly from a violated test: compare |m_i| copies of the lower or upper endpoints on each side with the order prescribed by its sign. The old sums witnessing E fill the difference. The resulting unequal multisets are all supported on the extension and use at most h summands on either side. Padding a common vertex promotes the equality to order h. Since dedicated pairs are disjoint, a nonzero coordinate of m makes the multisets unequal.

For sufficiency choose centers separated on successive scales, with every center exceeding, for example, 10h times the sum of all earlier centers, the old absolute maximum, all input gaps and 1. In any h-sum equality comparing integer coefficients at the largest center first shows that the same total multiplicity j_i of that pair occurs on the two sides, for every i. Canceling those center contributions leaves a signed displacement Σm_i d_i, with |m_i|≤j_i. If m is nonzero, the corresponding old difference is in E_(h−Σj_i)(F)⊂E_(h−Σ|m_i|)(F), contrary to the test. Otherwise each individual endpoint has the same multiplicity on the two sides and old uniqueness applies. The choices exclude accidental endpoint overlaps as well.

In particular, if d is not already a positive site difference of F, some B_h extension contains a pair at gap d if and only if
```
m d ∉ E_(h−m)(F)  for all 1≤m<h.
```
The necessity remains valid even if the pair in the extension uses one old endpoint: the other endpoint is fresh and cannot cancel against the old witness. Sufficiency supplies two completely fresh endpoints, at every sufficiently distant location. If d already occurs in F, existence without detached endpoints is automatic, whereas a second fresh pair at the same gap is impossible. For h=3 and nonempty F the two tests are d∉2F−2F and 2d∉F−F. In particular a missed proper four-site discrepancy by itself is insufficient to guarantee feasibility of the corresponding gap.


Finite feasibility need not extend to an infinite prescribed list, even in the target order h=3. Take an empty seed and list every positive odd gap exactly once. Every finite sublist passes the vector test: an odd number of odd signed contributions cannot vanish, and two can cancel only when the positive gaps coincide. Nevertheless an infinite B₃ row cannot allocate disjoint dedicated pairs to all these gaps. Each pair has one even and one odd endpoint. Take the even endpoint of one pair and the odd endpoint of a different pair. Their positive odd gap must already have a dedicated pair; uniqueness of oriented positive site differences on a B₂ set forces that pair to consist of these same two endpoints, contradicting disjoint dedication. This is a concrete failure of compactness when no bounds on the centers are imposed.
