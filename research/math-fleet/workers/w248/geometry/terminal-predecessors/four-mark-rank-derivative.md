# Exact four-mark signed rank derivative and the terminal split surplus

Let X be the **original signed sphere** L_r⊂SL₂(ℤ/n) and Y=L_(r−1), using S,S⁻¹,T,T⁻¹, n≥3 and r≥3. Say x∈X is blocked when neither rotation neighbor lies in Y. For such x consider its clean options

    C(x)={y=xT^e∈Y : e=±1 and neither yS nor yS⁻¹ belongs to X}.

Count c_i blocked x with |C(x)|=i. Let w count the vertices y∈Y which have no X-neighbor by rotation and which occur in none of the C(x). A central fiber {x,−x} is split when its two signed distances differ. Let s_r count its higher signs at actual signed radius r, and let t_r count those higher signs at r whose two lift distances differ by two. Then at every radius in the stated range,

    g_(r−1) − g_r = w+c₂−c₀+s_r−t_(r+1).

In particular g_(r−1)≥g_r+s_r−t_(r+1)+c₂−c₀. At the signed diameter D this gives the fully physical sufficient criterion

    g_(D−1) ≥ g_D + s_D + c₂−c₀.

It allows any population of rotation-horizontal sites. In particular the last comparison holds if every blocked signed top site has a clean inward shear. It also tolerates wholly obstructed sites up to the combined count of doubled clean choices and higher split signs. There are at most two negative correction units t_(r+1): a squared sign gap there has pure projective length r−1, attainable by at most the two translation powers T^±(r−1).

## Rotation count on the four-cycle

Reserve all distinct y∈Y reached by rotation from at least one x∈X. Let X_R be those x having a rotation predecessor and Y_R the reserved y. The earlier signed braid in geometry/terminal-translation-predecessors.md at 5b9f38b5e036e723c78fc72a326946e99a21fdfa proves C(x) are pairwise disjoint for the blocked sites; the same proof handles a predecessor shortest word whose final two letters are signed rotations, by commuting their central product past the appended shear. The C(x) avoid Y_R by their definition. Thus

    g_(r−1)−g_r = w+c₂−c₀ + |Y_R|−|X_R|.

A right rotation orbit is a four-cycle, the complete bipartite graph between the two signed central fibers lying over u and us. Whenever both central fibers have equal internal distances the local counts |Y_R| and |X_R| coincide, including the cases that neither has an eligible point. If a central fiber splits, its projective shortest words can use no rotation, since flipping the sign of one rotation interchanges the two lifts at no cost. Thus either it's the identity fiber or it lies over a pure power t^k, whose positive lift T^k has the shorter height p and whose negative lift −T^k has the larger q∈{p+1,p+2}. Both signs over its rotation mate have the same height since that mate has nonzero lower-left entry and cannot be a shear power (n≥3).

In fact their common height is q−1. A minimal spelling of −T^k contains at least one rotation, since every shear-only product has diagonal +1. Rotate its trailing run of shears to its front. The product is unchanged because that entire run commutes with the original product −T^k, so this is a shortest spelling ending with a rotation. The preceding point has length q−1 and lies over t^k s. Its opposite sign has the same height by the nonparabolic observation. The identity case k=0 also satisfies this calculation. In the four-cycle there can be no second split central fiber, since its rotation mate is nonparabolic.

At r=q there is one upper pure sign and both lower mate signs, hence the local surplus is +1. In the two-gap case, at r=q−1 there are two upper mate signs and only the lower pure sign at q−2, hence an additional −1. In the one-gap case the shorter pure sign is at the same height as the mate and causes no further surplus. There are no other contributions. Summing gives the claimed signed cusp correction s_r−t_(r+1), without replacing individual original ranks with projective bounds.

## The actual native incidence at the last comparison

In the absence of any split terminal sign, the localized correction and clean choices have a simple face interpretation. On the projective native dual trivalent graph, call a rotation edge active if either physical endpoint is terminal and full if both are terminal. For an active dual vertex v let d(v) be its number of incident active edges and f(v) the number of these which are full. The only blocked projective sites are the two endpoints of each full edge. A translation from one of them is clean exactly when its target rotation edge is empty. The four possible translations from the pair meet the four neighboring dual edges once, counted at the corresponding physical darts. Thus for the physical signed c's under the no-split-terminal hypothesis,

    c₂−c₀ = 2 Σ_(active v) f(v)(2−d(v)).

This is twice the number of full ends at leaves minus twice the full ends at trivalent active vertices. In particular active dual components of maximum degree at most two certify the signed last nonrise, with no bound on their diameters or total terminal population. The formula simply counts the clean options minus one per blocked dart; it applies whenever the usual native marked incidences stay distinct, in particular for projective principal systole greater than six. The physical four-mark derivative itself requires no systole assumption.

## Independent original matrix checks

The eight archived terminal inventories listed in check-rotation-shear-ranks.cjs supply 255 genuine n≥4, including 157 odd levels. They contain 4,824 signed terminal matrices. Among the 157 odd levels all 224 signed blocked terminal sites retain at least one clean shear. There are 136 doubly clean sites and no wholly obstructed site. Every one of the 255 terminal comparisons, including the eight missed by the sign-blind predecessor reservation, is certified without w. A separate original four-mark matrix BFS over every n=3…50 visits 1,347,576 signed matrices. The complete displayed identity and the exact signed correction are checked at all 823 represented r≥3. The sufficient inequality without w proves 116 of 262 postpeak comparisons; 69 of these are strictly before the terminal radius, including 28 cases with c₀>0. Those finite checks add no assumption to the exact identity. Its unrestricted sign beyond the currently established comparison ranges remains open.
