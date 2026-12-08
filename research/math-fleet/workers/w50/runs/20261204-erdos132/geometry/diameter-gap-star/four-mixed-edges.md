# Four mixed edges suffice for the third distance of the saturated two-leaf star

Use the setting and the notation of two-leaf-third-distance.md. The estimates there improve to at most four hidden-to-core pairs of the third distance e. Consequently e is rare for every q≥7. The proof uses only d=1 and D>√2. It also avoids a lower bound on e.

Put C at the origin, and rotate so that the two extreme C-unit neighbors P₋,P₊ have arguments −θ,+θ. Since their separation is at most 1, 0<θ≤π/6. Every hidden site has argument strictly between these two. A hidden e-neighbor y must belong to the unit neighborhood of one of P₋,P₊, as proved in the preceding note. No hidden–hidden pair has length e.

First take y∈K∖{U,V} with |y−P₊|=1, and write y=s(cos ξ,sin ξ) with 0<s≤1. All its angular differences from Q lie in (−π/2,π/2), in a common choice of representatives; this follows from 2y·P≥s²>0 for each P∈Q and from the short arc. Equality |y−P₊|=1 gives s=2cos(θ−ξ). The lower endpoint has distance ≤1, hence |−θ−ξ|≤|θ−ξ| and ξ≤0. Therefore θ−ξ≥π/3 and ξ≤θ−π/3≤−θ. The distance from y to a hidden site strictly increases as the site's angular argument increases. Only the greatest hidden argument p can then attain e.

For this fixed p, at most one y on the P₊-unit circle inside the closed disk around C can have |y−p|=e. To see this, use directions at P₊ and orient the inward radial ray toward C as angle zero. The condition |y−C|≤1 puts the direction P₊y in [−π/3,π/3] by the cosine law in the unit circle about P₊. The ray P₊p is at angular distance π/2−|arg p−θ|/2 from the inward radius. This is strictly greater than π/3 because |arg p−θ|<2θ≤π/3, and it is less than π/2. Consequently its angular separation from the variable P₊y is strictly monotone over the entire permissible interval, staying within (0,π). The cosine law gives the asserted uniqueness. Reflection in the symmetry axis gives at most one further hidden–nonleaf pair from P₋.

Finally U,V are at the same distance D from C. All their distances to F are ≤e. In the common angular coordinates, a U-or-V to F distance strictly increases with the absolute angular difference; the differences stay within (−π/2,π/2) because the cross distances are ≤1. The maximum absolute difference between the two lists of distinct real arguments is achieved only at opposite extremes, with at most two pairs. Thus hidden-to-leaf e-pairs number at most two. Adding the at most c core pairs of length e and the two possible spokes from C gives

    m_e(A) ≤ c+2+2+2=c+6 ≤ n   when q≥7.

For q=6 an abundant e would force equality at every stage: all K vertices have exactly two K-neighbors at distance e, both nonleaf contributions and both leaf contributions occur, and C has two e-spokes. For q=5 the bound leaves two units of possible excess.
