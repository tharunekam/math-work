# A sharp continuous-selection obstruction for sparse halves

For the W160 graph with 17 edges, a simple polygon L inside its heavy-weight polytope has the following minimax gap. With ordered quadratic energy E and normalized vertex weight w, a feasible half h satisfies 0 ≤ h ≤ w coordinatewise and ∑h = 1/2.

    max over w in L of min feasible E(h) = 1/25
    min over continuous feasible maps h on L of max over w in L of E(h(w)) = 9/200.

The polygon follows the original vertices 0, 30, 29, 67, 68, 7, 76, 77 and returns to 0. The lower bound for continuous maps also applies to any map defined on the full polytope. The upper bound here is for L. This result concerns selection of the half as the weights vary. It leaves the requested pointwise choice available at every weight in L.

## The discrete information on a pentagon

Work on scale 60, so a half has mass 30 and normalized energies are divided by 3,600. Write B(h,k) for the sum over unordered graph edges uv of h(u)k(v)+h(v)k(u), and E(h)=B(h,h). At a uniform induced pentagon each of its five coordinates has capacity 12. The feasible convex polytope has 30 vertices. An extreme half has at most one coordinate strictly between its bounds, since two such coordinates could be perturbed in opposite directions. Its mass forces exactly two coordinates of size 12 and another of size 6. Conversely, those vectors are extreme.

The finite table has ten special vectors e with E(e)=144. Among all ordered pairs of the 30 vectors, B(e,e)=144 for these ten and every other entry is at least 180. The graph on these ten vectors joining pairs of polarized cost 180 is connected. The script checks these facts directly from the original edge list at all eight polygon vertices.

For any feasible x, write x as a convex combination of extreme vectors with coefficients p_i. By bilinearity,

    E(x) ≥ 144 + 36 (1 − ∑ p_i²),

where the sum is only over the ten special indices. Thus E(x)≥144. If E(x)<162, one of the special coefficients in every representation must exceed 1/2, since the sum of their squares is at most their largest coefficient. The index with this property depends only on x. Indeed the collection of all representations of x is convex, and within it the open sets specified by p_i>1/2 are disjoint and together cover it. It is connected, so there is a single possible index. This index is locally constant on the sublevel E<162. For each special i, the projection of the compact set of all coefficients with p_i≥1/2 is closed; after restriction to the sublevel, these finitely many closed sets partition it and hence are also relatively open. In particular, any path with cost strictly below 162 must keep one index. A relabeling of the pentagon naturally relabels the same index.

## The loop

The checker verifies the original heavy inequalities at each polygon vertex. Convexity puts the segments inside the heavy polytope. It solves the two segment equations for every pair of edges, proving eight intersections at neighboring endpoints and twenty disjoint edge pairs. The polygon is simple.

For each directed segment between pentagons A and B, the graph on their union is a blow-up of B via a projection π. A vertex in the union has exactly two neighbors in B; their common neighbor within B is π(u). The checker verifies that π fixes B, restricts to a bijection A→B, and preserves adjacency in both directions on the entire union. For each weight vector w(t) on this edge, summing its coordinates in each π-fiber gives exactly 12 at every vertex of B. The pushforward of any feasible half is therefore a feasible half on the uniform pentagon. Its quadratic energy is exactly the original energy because the graph is the blow-up. Conversely any quotient half z lifts by h_u(t)=w_u(t)z_{π(u)}/12. This proves the pointwise min equals 144 everywhere along the loop.

If a continuous section had maximum energy strictly below 162, its pushforward on each edge would keep a single special index. The state at each vertex would therefore have to follow the computed endpoint permutations. Their composite, on states numbered from 0, is [3,2,6,7,0,1,9,8,4,5]. It has no fixed point, contradicting return to the initial vertex.

For the matching upper bound, prescribe any optimal extreme half separately at each of the eight vertices. On each quotient choose a path connecting the prescribed two optimal states in the connected cost-180 graph. Between consecutive states e and f take the straight segment. The energy at parameter t is 144+72t(1−t)≤162. Distribute the mass along each fiber by the lift above. This gives continuous feasible halves with the prescribed endpoint values on all eight edges, so the maps agree on the simple polygon. Dividing by 3,600 yields the two constants stated above.

## The same criterion for other cycles of pentagons

The proof applies to a finite graph of intervals whenever each endpoint is a balanced induced pentagon and each intervening union has the verified blow-up projection. On this abstract graph, optimal states are transported by permutations along its edges. A consistent choice of one state per vertex gives a continuous optimal section of energy 1/25 by keeping the quotient state constant along each edge. If no such choice exists, the sublevel argument gives the lower bound 9/200 and the cost-180 paths give its attainment. For an embedded graph of weight segments one must also check its intersections, as the eight-edge example does. The ten optimal states correspond to oriented pentagon edges: the tail has mass 6, the head has mass 12, and the unique remaining vertex nonadjacent to both has mass 12. A nonidentity pentagon automorphism fixes no oriented edge.

Run `node loop.mjs` for the graph-specific checks. The general convexity and continuity arguments above are mathematical proofs. This packet does not assert a Lean verdict or submit a new registered result. The graph, scale, heavy polytope and vertex enumeration are taken from the existing W160 project.
