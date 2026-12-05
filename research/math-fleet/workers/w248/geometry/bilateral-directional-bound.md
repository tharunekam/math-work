# A bilateral directional bound at every radius of the actual Cayley graph

Let p=g_{d−1} in the registered signed Cayley graph at any d≥2. Fix one marked generator a and let c_a be the number of points of rank d whose right a-step ends at rank d−1. Then

    6 c_a ≤ 5 p.

At the terminal rank write f=g_D and e_a=|{x∈F : xa∈F}|, with F the last sphere. Every marked a individually satisfies

    f−e_a ≤ 5p/6.

In particular a terminal nondecrease requires at least f/6 horizontal a-steps separately for a=S and a=T, at every modulus n≥2. If either |F∩Fa|≤f/10, then f≤25p/27. For the three projective generators s,t,t⁻¹ the exact bounds improve to 4c_t≤3p and 5c_s≤4p, since s is its own inverse. These estimates use only the two commuting sides of the group metric, an inverse-closed marking and finite counts. There is no volume, arithmetic expansion, radius-to-diameter, or parity assumption.

## Two consecutive directional crossings

The argument applies to any finite group with a symmetric list of k marked generators. Let U be the entire superlevel of distances at least d, P the preceding sphere, and E=U∪P the superlevel at d−1. Both U and P are invariant under inversion. For every marked b, both Ub and bU lie in E by the two-sided distance triangle inequalities. Every element of Ub∖U belongs to P, and its preimage in U necessarily has height exactly d. Hence c_b=|Ub∖U|. The two inverse orientations have equal counts by finite cardinality, and inversion shows |bU∖U|=c_b as well.

For a fixed a write k_a=p−c_a. Exactly k_a points of P fail to lie in Ua, and equally many fail to lie in Ua⁻¹, aU, or a⁻¹U. Let d_b=|Eb∖E| be the number of right exits one rank earlier. Then

    d_a=d_{a⁻¹}≤k_a,       d_b≤2k_a for every b.

For the first bound Ub⊂E. Among P, every point in Ua⁻¹ returns to U under right multiplication by a. At most k_a points remain to exit. The inverse orientation gives the same bound. The left-hand exit |aE∖E| is also at most k_a by inversion.

For the second bound start with x∈E and xb outside E. Then x∈P. If x is not in aU, this accounts for at most k_a possible starting points. Every remaining x has the form ay with y∈U. Right multiplication by b takes y into E, while a(yb)=xb lies outside E. Distinct x yield distinct yb. These yb therefore account for at most |aE∖E|≤k_a additional exits. This proves the assertion, with no matching existence assumption.

Every point in P has some immediate right geodesic predecessor because d≥2. Thus Σ_b d_b≥p, summing over the marking with multiplicity. If a and its inverse occupy m designated positions in that list, at least m summands cost at most k_a and all others at most 2k_a. Consequently

    p ≤ (2k−m)(p−c_a).

For the registered list k=4 use the two designated positions for each a and its inverse, even at tiny levels where the matrix images coincide. This proves 6c_a≤5p. The projective list has k=3 and m=2 for t, m=1 for s, giving the advertised individual bounds. At the terminal rank each a-neighbor has distance D or D−1, so c_a=f−e_a. If a terminal rank were at d=1 the preceding-rank predecessor argument would not apply; the actual registered groups at n≥2 have diameter at least two.

In terms of numerical size, the signed terminal estimate strengthens the individual positive-density obstructions obtained using the theta subgroup and sparse contact geometry. The theta argument remains a separate explicit all-radius relation with the upward incidence terms, while the alternating cover and the rotation-contact theorem continue to apply throughout a sparse upper tail. The group argument here does not exclude a terminal reversal when both horizontal populations exceed its thresholds.

More generally, with k_a=p−c_a and k_b=p−c_b, the exact directional two-rank constraint is d_b≤min(k_b,2k_a). One may sum these bounds for several known directional populations, using Σ_b d_b≥p. The proof has no hypothesis on the total number of vertices or on diameters beyond the specified radius.
