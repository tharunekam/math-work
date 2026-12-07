# Exact descent on polynomial-size original signed upper tails at every large even level

There exist absolute δ>0 and n₀ such that, for every even n≥n₀, in the registered four-generator word metric on SL₂(ℤ/n),

    V_j := Σ_(i≥j) g_i ≤ n^δ    implies    g_(j+1) ≤ g_j.

The same inequality holds at every later rank. In particular the original penultimate comparison holds whenever the signed terminal population is at most n^δ for a possibly smaller positive absolute δ. If only a sequence of even moduli is specified, the entire true upper tail of *any* subpolynomial population is eventually nonincreasing. The full MO-515077 question remains open. The earlier squared-logarithmic-tail.md gives an independent arithmetic argument on its narrower range.

Here the proof does not assume that the last fiber or any near-terminal rank is arithmetically special. It uses the induced geometry of the upper set twice, first for right marks and then for left marks. An action by one mark on the opposite side moves distances by at most one, even when it is not an edge in the first marked graph.

## Consequences of a hypothetical rebound

If the asserted absolute δ and n₀ did not exist, one could choose even n→∞ with a strict signed rebound at j and V_j=n^{o(1)}. Use the estimates of README.md and mixed-collars.md. Write U=|U_j| for the projective upper population, X=L_(j+2), t=|X|, z=|U_(j+3)|, and H=1+Σ_C τ(C), where C ranges over the induced projective tail components and τ(C) counts their independent classes after filling complete native hexagons. Bounded U gives eventual exact descent by the earlier rank-one criterion, so take U→∞. Then

    t is comparable to U,   z=o(t),   H=o(t),   g_i=2h_i+O(1).

The assertion on H includes unicyclic components. A component with nonzero τ meets a dual cycle of length at least σ/2 and has at least σ/4 vertices. The estimate on Σ(τ−1)_+ in README.md controls all the remaining rank. The signed fold bound gives a further upper ratio at the purported rebound,

    h_(j+1) ≤ (φ²+o(1))t.

For clarity, q_i are the coefficients of the signed sphere polynomial divided by 1+X, so g_i=q_i+q_(i−1). All q_i are nonnegative. The signed tail above j+2 has o(t) points, hence q_(j+2)=o(t), q_(j+1)=g_(j+2)+o(t), and q_j=g_(j+1)−g_(j+2)+o(t). Since q_j≤(F_(j+1)/F_j)q_(j−1), substituting the strict inequality g_(j+1)>g_j=q_j+q_(j−1) proves the bound. The radii j tend to infinity since G has cubic order and V_j is subpolynomial.

## The induced right neighborhood is a strip with shallow leaves, away from O(H) defects

All counts below sum over the components of U_j. Keep the notation from mixed-collars.md. A normal shared rotation side has endpoints at j+1 and j+2. In the complete-face adjacency graph all but O(H) faces have exactly two such shared sides, no exceptional sides, and a third unshared side. Also require that this unshared side has a low endpoint at j. In fact the proof there bounds the number of normal unshared sides with a high endpoint by B−b−(A−a)=3(k−β)+a−b=O(H). Thus the additional requirement discards only O(H) faces.

Recall that the normal shared sides form the vertices of a graph of maximum degree two. Each retained face is its edge, oriented from the shared pair contributing a high endpoint to the direct translation to the pair contributing a middle endpoint. All but O(H) pairs have one incoming and one outgoing face. Along every regular chain the high sites follow t^e s, t^(−e) s, alternately. This follows because the direct translation into a shared pair is followed by its rotation, and the next translation must use the other face on that rotation side. As in mixed-collars.md, all but O(H) members of X occur as high endpoints of these normal shared pairs. Consecutive high sites are joined inside U_j by the two indicated marks through height j+1.

It matters that paths in the *induced* upper set cannot leave a regular chain by an unrecorded edge. All neighbors of a shared endpoint belong to its two complete faces. On an unshared pair of a retained face the level-j endpoint has its two face neighbors in U_j; it needs a predecessor at j−1, so its third edge goes outside U_j. Its middle endpoint has one exterior translation. Apart from O(H) exceptional incidences, that translation goes to an uncovered degree-one shallow leaf:

* If the other endpoint is high, it has height j+2. A normal shared high cannot be reached by this translation, since both of its translations are on complete faces and a translation edge belongs to a unique native face. The edge in question is on the other (incomplete) face of the unshared pair. The total population of high endpoints outside normal shared pairs is O(H), and each is incident to at most three such edges.
* If the endpoint is shallow at j, it cannot itself be covered. A shared side has no shallow endpoint. A covered unshared shallow already has its two face neighbors and has its remaining edge outside U_j. An uncovered shallow with a second edge in U_j is one of the independently charged exceptions counted in u≤E=O(H). Every other such shallow is a leaf.

Mark all these exceptional faces, attachments, and irregular shared sides. Their total number is O(H). For any *fixed* integer radius R, discard high sites lying within R+10 face positions of any marked incidence along their undirected chain, and also near any end where orientation fails. This costs O_R(H) high sites because the chain graph has maximum degree two and every marked face or vertex has bounded valence. Alternatively one may discard an ambient radius 3R+30 around each marked vertex; at fixed R the cubic ball-size bound gives the same asymptotic conclusion.

It follows that at a remaining high site x, **every path of length ≤R in U_j originating at x** stays in its successive regular faces and their shallow leaves. Its endpoint is within six right marked steps of some xW_e^a, where e is the outgoing translation sign at x and W_e=t^e s t^(−e)s. Indeed any point of a face is at distance at most three from a shared high endpoint, and its shallow leaf adds one. Each such high endpoint either equals xW_e^a or is two steps away at xW_e^a t^e s. Only a bounded range |a|≤2R+10 can occur, since passing to another face changes its integer position along the chain by at most two per mark; a bounded subsegment lifts to the integral face tree for large n. This statement concerns all induced paths, not just paths previously chosen along the high endpoints.

Inversion preserves heights, and interchanges the left and right marked graphs. Discarding o(t) additional sites thus makes this entire property hold on both sides at each site. We call the remaining x regular.

## Distinguishing the three actual neighbor images

Use positive integral lifts W_e=[[2,e],[e,1]], and E_e=t^e W_e t^(−e)=[[3,−e],[e,0]]. The four types are [W_+],[W_−],[E_+],[E_−], with [A]={A,A⁻¹}. They are pairwise noncommuting. For a middle site y define its right test of type A to mean that yA² can be reached from y inside U_j in at most ten right marked steps. Define the left test by inversion (equivalently reach A^(−2)y in at most ten left marked steps). Both positive and negative powers are supplied by the two-sided chain at regular sites. Say y has a right W test if it passes either W type, and analogously on the left.

For a regular x let e be the right phase of x and f the right phase of x⁻¹. Use the following three images:

| Image of x | Right W test | Left W test |
|---|---|---|
| xs | yes | yes |
| xt^(−e) | no | yes |
| t^f x | yes | no |

For xs on the right, s⁻¹W_e s=W_e⁻¹. The path to xsW_e² goes in one step to x, follows its eight-step backwards high chain, and returns by s at the other end. For its left test use the good left stretch of x translated on the right by s. All vertices of that left stretch were at height j+1 or j+2, so its right translate remains in U_j. The left test of xt^(−e) likewise follows by right-translating the left high stretch by that shear. Left-translating x's right high stretch gives the right test of t^f x.

For the negative right test write y=xt^(−e). If yA² had a ten-step path from y in U_j, appending the initial step from x to y gives an eleven-step path from x. Both its starting vertices are in U_j since x is high. The strip just proved would give, for some |a|≤32 and some integral word V of length ≤6,

    t^(−e) A² = W_e^a V   in the projective quotient.

All matrices in this equation have bounded word length independent of n. Hence for sufficiently large n the equality lifts projectively to the integral group. In particular t^(−e)A²V⁻¹ commutes with W_e as signed integral matrices (a central sign in the lifted equality does not affect that statement). For A=W_+,W_− or E_(−e), this is impossible. The executable strip-types.py verifies this finite fact by multiplying all 104 projective matrices in the radius-six integral ball. The six full products t^(−e)A² appear in strip-types.json, with each absolute matrix entry at most 11. In contrast y passes its own E_e test: yE_e²=xW_e²t^(−e), reached via the eight-step high chain with one shear before and after. These facts prove both negative entries by inversion.

There is an independent conceptual way to eliminate even this finite calculation. Define each test using all k=1,…,105 and a path allowance of 4k+2. If an escaping point passed a wrong type, the same argument would supply words V_k in the fixed radius-six ball with t^(−e)A^k=W_e^(a_k)V_k. Two V_k agree projectively. Subtraction of the corresponding integral identities conjugates a nonzero power of A by t^(−e) to a power of W_e. The positive hyperbolic matrices have distinct real eigenlines, hence A would commute with E_e, contrary to the direct four-type calculation. Here R is larger but still fixed, and the same O_R(H)=o(t) exclusion applies.

The columns in the table make its three channels disjoint. Each is individually injective on regular sources. The fixed s image is injective. For the right escape, sources having the same e use the same shear. Different phases would make their common output pass E_e and E_(−e), contrary to the wrong-type exclusion at either one. Inversion gives individual injectivity of the left channel. Thus the images provide at least 3t−o(t) different right or left actual marked neighbors. Their heights are j+1 or j+3. There are only z=o(t) vertices at j+3. This proves h_(j+1)≥(3−o(1))t, contradicting the earlier factor φ²<3.

All numerical checks above are finite marked integral identities. The uniform conclusion uses the higher-rank collar estimate and the local structure of all paths in the induced set. A projective right path translated on the left, or a left path translated on the right, keeps its original mark sequence; distances in the original Cayley metric change by at most one at each vertex. This is where both sides of the actual group operation enter the proof.

For the signed penultimate comparison, a rebound at j=D−2 would force g_(D−1)=O(g_D) by the signed sector bound in README.md, so its total upper population is O(g_D). Shrinking the absolute δ if necessary gives the stated terminal-only consequence.
