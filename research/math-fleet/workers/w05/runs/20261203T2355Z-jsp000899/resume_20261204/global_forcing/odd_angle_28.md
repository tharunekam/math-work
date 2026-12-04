# A 28-label certificate for the doubled-angle circle theorem

Every general-position [doubled-angle redrawing](odd_angle_doubling.md) on at least 28 sites contains a monochromatic seven-clique. Consequently every general-position rational-angle configuration on at least 28 sites lies on a circle with possibly its center, using [dyadic descent](rational_angle_924.md) and [Fu's circle bound](rational_angle_circles.md). The global half-distance bound follows for this family, and also for totally positive unit squared palettes via [the CM criterion](cm_unit_directions.md).

Restrict to N=28 labels and assume there is no monochromatic seven-clique. For an edge let r≤s be its endpoint degrees in its own color, let c be the sorted tuple of component sizes of its same-color common-neighbor graph, and let k=sum(c). That graph is a disjoint union of cliques, each of size at most four. If there are more than three components they must all be singletons, with at most six of them [by the five-vertex exclusion](odd_angle_54.md). If c contains four then k≤6 [by the four-anchor line bound](odd_angle_42.md). The common-neighbor intersection size obeys max(0,r+s−N)≤k<min(r,s) by set intersection at the endpoints. For t=4,5,6 write m_t for the number of entries of c equal to t−2, which counts the maximal monochromatic t-cliques on that edge. All maximality and degree conditions here use the restricted 28-label set.

For a maximal monochromatic t-clique H with t≥4, every exterior site sees at most two members in its color by the induced complete-graph-minus-an-edge exclusion. Let d_H(x) be that number for x outside H, and let d(v) be the degree in the color of H for v inside H. On summing k_e over the edges of H, the internal contribution is binom(t,2)(t−2), while each exterior site adds binom(d_H(x),2). Since the latter is at most 1 and at most d_H(x)/2, respectively, summation over all such H gives the two inequalities

    sum_e m_t(e) [ k_e−(t−2)−(N−t)/binom(t,2) ] ≤ 0,
    sum_e m_t(e) [ k_e−(t−3)−(r_e+s_e)/(2(t−1)) ] ≤ 0.

For the second formula use sum_{x exterior}d_H(x)=sum_{v in H}d(v)−t(t−1) and sum_{e in H}(r_e+s_e)=(t−1)sum_{v in H}d(v).

There is one more inequality specific to the all-singleton six-component type. In this case the six common neighbors form a clique H of the opposite color. Normalize H to the unit circle with partners w_a=a². Both endpoints of the original edge see all of H in the opposite sign, so each endpoint's [opposite-sign quartic](odd_angle_42.md) vanishes identically. Indeed there are six distinct roots of degree at most four. Its first two coefficients U=w+z² and V=w conj(z)+z vanish, giving w=−z² and z=0 or |z|=1. The ring sites satisfying this have mutual edges of the same sign as H: their squared images are multiplied by the common real factor −1, which preserves doubled directions. Two such original ring sites cannot be antipodal since their partners would coincide. Thus these ring sites form a monochromatic clique of size at most six. Any edge of the color opposite to H between possible endpoints must include the unique center and one of the at most six ring sites. Assigning each all-singleton edge to its unique six common neighbors yields

    sum_e [ 1_{c_e=(1,1,1,1,1,1)} − 6m_6(e)/15 ] ≤ 0.

Here sum_e m_6(e)/15 counts all monochromatic six-cliques, which are maximal under the hypothesis.

It remains a small rational inequality. For a vertex let j be its smaller color degree and d=N−1−j the other degree. If Y_h are any rational numbers indexed by degrees, the endpoint-incidence identity gives

    sum_e (Y_(r_e)+Y_(s_e)) = sum_v (jY_j+dY_d).

The [standalone certificate verifier](verify_odd_angle_28.py) supplies rational Y_h and Y_*=2442/7. It assigns nonnegative weights to the first clique inequalities for t=4,5,6 equal to 1/18,145/357,1, the second inequality for t=4 weight 8/21, and the singleton inequality weight 8/21. Let B_e be the sum of these five weighted expressions for edge e. In particular sum_e B_e≤0. The verifier checks, by exact fractions for all 3,700 allowed edge types and all fourteen vertex types, that

    k_e ≤ Y_(r_e)+Y_(s_e)+B_e,
    (3/2)jd ≤ Y_*−jY_j−dY_d.

Adding and using the endpoint identity shows sum_e k_e + (3/2)sum_v jd ≤ 28Y_*=9768. But each monochromatic triple contributes three to the first term. Each nonmonochromatic triple gives two mixed-color incident pairs, counted in sum_v jd, so it also contributes three to the displayed left side. The value is exactly 3 binom(28,3)=9828, a contradiction. The verifier reproduces the finite rational inequalities with Python's standard library and assertions enabled:

    python verify_odd_angle_28.py

The finite obstruction gives a seven-clique on any chosen 28 sites and hence the circle carrier for the full doubled-angle configuration. The unconditioned planar problem remains open and this certificate does not cover rational-angle site counts from eighteen through twenty-seven.
