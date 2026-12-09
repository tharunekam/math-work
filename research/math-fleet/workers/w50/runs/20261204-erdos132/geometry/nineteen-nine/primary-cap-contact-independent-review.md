# Independent review of the nonconsecutive contact-cap exclusion

The proposed contact pair is A,C. Let V be a diameter mate of A, distinct from C, with VC at most L. Let B be a second diameter mate of V, distinct from A,C. Suppose B and V occupy opposite strict hull arcs cut by chord AC.

Normalize the proposed outsider center to the origin and scale L to one. Choose A=(c,s) and C=(c,-s), with c²+s²=1 and s>0. The bound AC≤D≤√2L gives s≤c.

If V lies in x≥c, the diameter inequality VA≥AC and the unit-disk bound allow CircleCapOrder.cap_farthest_endpoint. That theorem forces V=C. Hence V lies in x<c. Strict hull separation places B in x>c, so B=(c+p,s-q) with p>0. The two equal diameter spokes VA=VB>L and the short spoke VC≤L now satisfy CircleCapOrder.long_pair_short_third_impossible. This proves the exclusion for opposite hull arcs.

A separate enumeration rebuilt the12-vertex diameter graphs from immutable source d6006d9bc19c9d93cf6b292b1117e40456db3552. It tested all66 unordered contact pairs in each of the40 retained forests and recorded an explicit quadruple for every rejection. All10 eleven-edge trees retain exactly two allowed pairs without a common diameter mate, {0,1} and {6,7}. Their complete allowed-pair counts agree with bcabb74fbdfab093e6a758c6556d950333727f62.

For the outsider count, partition the seven outsiders into C with two contacts sharing a diameter mate, A with the other two-contact pairs, and B with at most one contact. C is internally isolated. Each internal neighbor of A has degree one. Thus A–A edges form a matching, A–B edges consume distinct B vertices, and the remaining B–B edges number at most the remaining B vertices. The internal edge count is at most |B|+floor(|A|/2). Adding the cross edges gives at most14+floor(|A|/2). The uniqueness theorem and the cap enumeration give |A|≤2, so this is at most15. Since L occurs at least20 times, at least five old pairs have length L.

The scalar geometric lemmas, the uniqueness theorem and the complete finite-set assembly remain subject to native Lean verification.
