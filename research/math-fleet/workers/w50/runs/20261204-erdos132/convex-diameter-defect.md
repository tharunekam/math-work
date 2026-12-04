# Convex configurations with few diameter exceptions

Let A be the vertices of a strictly convex n-gon of positive diameter D. Let B be the m vertices incident to at least one diameter, O=A∖B the t exceptions, J the number of distinct positive distances, and R the number realized by at most n unordered pairs. All indices below are cyclic on B. For m≥9, B lies on at most

    16(4R+3+8t+16t²/m)+9

concentric circles, allowing a singleton at the center. Constants are included to show uniformity; they are not optimized. Together with the companion positive-density-circle theorem for arbitrary planar configurations, this excludes a sequence n→∞ with both t and R bounded. It supplies an additional case of the convex asymptotic question.

## Continuous chord branches

Use the body K and maps g_r,h_r proved in DIAMETER-ENDPOINTS.md. For any boundary pin x each subdiameter radius r has exactly two boundary partners; g_r(x) is the first counterclockwise from x, and h_r(x) the second. The maps are mutually inverse and preserve cyclic order. For fixed x and radii 0<d<e<D, in forward order the four partners are g_d(x), g_e(x), h_e(x), h_d(x). To check interlacing, the two open boundary arcs cut out by its radius-r partners have opposite strict signs for distance minus r, by continuity and the exact-two theorem. The arc containing x has negative sign, and a point with distance at least D lies in the other arc. Apply this to both radii. On the arc from g_d(x) to g_e(x), every interior point has distance strictly between d and e. The backward arc from h_e(x) to h_d(x) has the same property.

## Number of failures of each chord map

Let d be frequent (multiplicity >n). Then d<D by the diameter bound of Hopf–Pannwitz. Write e_d for the number of d-pairs in O, and let the number of core d-pairs be m−M_d. M_d≥0 by the degree-two property in B. Because every pin x∈O is a hull pin of A, it has at most two B partners at radius d. Thus
`m−M_d + 2t + e_d ≥ n+1`. In particular,
`Σ_{d frequent} M_d ≤ (J−R)t + t(t−1)/2 ≤ mt/2 + t²`,
using J−R≤n/2 by pair counting. The forward map g_d restricted to B has precisely m−M_d domain sites mapping into B. Each core d-pair contributes once: its other direction is the inverse branch. Its range in B has that same size. The inverse branch has the same domain and range counts with their roles reversed.

Call a side index i stable for g_d if both g_d(P_i) and g_d(P_{i+1}) belong to B and the latter is the cyclic successor in B of the former. At most 3M_d indices fail. At most 2M_d touch a missing domain vertex. For any other failing index, the arc between the two images contains a missing range vertex, since the map preserves order and no B-domain vertex intervenes. Those open arcs are pairwise disjoint. The same argument applies to h_d. If the domain has ≤2 elements the stated bound is immediate for m≥9; otherwise the cyclic intervals of the restricted map are unambiguous.

## How two adjacent distances give a reflection

Sort the J realized lengths. Call (d,e) eligible if they are consecutive in that list and both frequent, with d<e. The number P of eligible pairs satisfies
`P≥J−1−2R≥⌊n/2⌋−1−2R` by Altman's convex distinct-distance theorem. For a fixed (d,e), at most 6M_d+2M_e indices fail the following conditions: i is stable for g_d and h_d; g_e(P_i) belongs to B; h_e(P_{i+1}) belongs to B.

For a successful i, g_e(P_i) must be the successor of g_d(P_i) in B: every intervening core point would give a realized length strictly between d and e. Likewise h_e(P_{i+1}) must be the predecessor of h_d(P_{i+1}). The stability conditions now give
`u=g_e(P_i)=g_d(P_{i+1})` and `v=h_e(P_{i+1})=h_d(P_i)`.
Consequently the ordered distance vectors to P_i,P_{i+1} are (e,d) at u and (d,e) at v. The two points are strictly on the same side of the side line. There is only one point on that side for specified distances to its endpoints, so the perpendicular-bisector reflection S_i swaps u and v.

At one fixed i, distinct successful eligible pairs contribute disjoint matched pairs of core points. All the u lie on the forward branch from P_i and have distinct lengths e there. All the v lie on its backward branch with distinct lengths d. A diameter partner of P_i separates the forward and backward subdiameter branches, so the two collections are disjoint.

Set δ_i=m−|B∩S_i B| and let b_i count the failed eligible pairs at side i. The previous argument gives δ_i≤m−2P+2b_i. Each frequent length appears at most once as the lower and once as the upper member of an eligible pair. Therefore
`Σ_i b_i ≤8 Σ_d M_d`. Using m−2P≤4R+3, we obtain
`Σ_i δ_i ≤ m(4R+3+8t)+16t² = mL`,
where L=4R+3+8t+16t²/m.

## Orbits under an almost-preserving rotation

Fewer than m/8 sides have δ_i>8L. At most m/4 vertices have exterior angle >8π/m, since their sum is 2π. Hence one can choose consecutive good sides around a vertex of turn 0<θ≤8π/m. The product T of their perpendicular-bisector reflections is a rotation whose angle is ±2θ modulo 2π. For m≥9 one has θ<π, so T is nonidentity. Its defect δ(T)=|B∖T(B)| is at most the sum of the two side defects, at most 16L, by the triangle inequality for symmetric difference under isometries.

Every orbit meeting B but not contained in B has at least one outgoing core site, so at most 16L such orbits occur. A nonfixed orbit wholly in B is finite and has period q≥π/θ≥m/8, so B contains at most eight complete nonfixed orbits. There can also be one fixed point. Every rotation orbit lies on one circle centered at the rotation center (or is the fixed center). This proves the stated covering theorem.

If R,t are bounded and n tends to infinity, m/n tends to 1 and one of the boundedly many circles must contain a fixed positive fraction of A. Its radius is positive for all sufficiently large n. The positive-density-circle result implies that R cannot remain bounded. The displayed covering bound continues to hold for growing t; a growing number of circles alone does not yield a positive density on one circle.
