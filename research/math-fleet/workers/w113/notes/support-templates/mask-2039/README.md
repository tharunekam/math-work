# Strict sparse halves on the Vega 13 support with mask 2039

Write m(w) for the minimum unordered edge sum ∑_{ij∈E} h_i h_j over half distributions 0 ≤ h ≤ w and ∑ h_i = 1/2, with ∑ w_i = 1. The threshold in this convention is 1/50. All vertex labels are the physical 0-based original labels from the Lean guard C00PrimitiveGuard.lean. Mask 2039 retains 0,1,2,4,5,6,7,8,9,10 and induces 17 edges.

## An asymmetric certificate for the original weights

Set U={0,4,6,9}, V={1,2,7,10}, E={5,8}. These are independent sets forming a partition. If w(U) or w(V) reaches 1/2, take an independent half. Otherwise put r_U=1/2−w(U) and r_V=1/2−w(V). Both are nonnegative and r_U+r_V=w(E). Starting with all of U, fill the remaining mass r_U from vertices 5 and 8, spending their weights in increasing order of marginal costs w₀+w₆ and w₀+w₉. Starting with all of V gives corresponding costs w₁+w₁₀ and w₁+w₇. If c₅≤c₈, the fill costs c₅·min(r,w₅)+c₈·max(0,r−w₅). Exchange labels when c₈<c₅. The minimum of these two computed costs bounds m(w) from above for every weighting on this face. A value below 1/50 certifies strictness.

In particular, partition the vertices into A={0,6,9}, B={2}, C={4}, D={1,7,10}, E={5,8}. Suppose each group has mass 1/5, with arbitrary masses inside groups. Taking all of A∪C and half of each weight in E gives energy 1/50−(w₆w₈+w₉w₅)/2. Taking all of B∪D and half of E gives 1/50−(w₇w₅+w₁₀w₈)/2. Thus every positive weighting in this balanced family is strict. Denote the larger parenthesized product sum by M. Strictness also holds for any probability vector w′ on the full 13-vertex graph with TV(w,w′)<M.

For the last assertion, start with a minimizing half h at w. Remove its excess above w′ coordinatewise, losing mass t≤TV(w,w′). Refill t from slack in w′. All intermediate half masses are at most 1/2. Each unit of refill increases the unordered energy by at most 1/2, since all neighbor mass is at most 1/2. Deletion only decreases energy. Therefore m(w′)≤m(w)+TV(w,w′)/2.

## Sharp result for weights invariant under all face automorphisms

The four automorphisms have vertex orbits {0,1}, {2,4}, {5,8}, {6,7,9,10}. Let (a,b,c,d) be the per-vertex weights on these orbits. Then a+b+c+2d=1/2, and every invariant weighting satisfies m(w)≤1/50. Equality holds exactly at (1/5,1/5,1/10,0). In particular all invariant weightings with full support on the template are strict. The asymmetric sufficient test above and this complete invariant classification have different scopes. General positive weights on the entire nine-dimensional face are not classified by this certificate.

At equality, vertices 5 and 8 are independent twins on the six positive vertices. Merge them into the fifth vertex of the cycle 0–2–4–1–5–0. This operation preserves the feasible projected half distributions and their energies. Each cycle vertex carries mass 1/5. An optimal half can be chosen with at most one fractional coordinate. Indeed, transfer mass between two fractional coordinates until one saturates, picking the better endpoint, since the edge sum along the segment has quadratic coefficient 0 or −1. On this uniform C5 this leaves two full vertices, one half vertex, and two zeros. Their support contains an edge. The least product on an occupied edge is 1/50, and inspection of the 30 extreme halves produces minimum exactly 1/50.

### Exact local estimate at the equality weighting

Write X=10b−2, Y=10c−1, Z=10d≥0 and L=|X|+|Y|+Z. The per-vertex capacities, scaled by ten, are (2−X−Y−2Z,2+X,1+Y,Z). Consider five fixed physical selections (mask of entirely filled vertices, pivot whose weight fills the remaining required half):
(1158,0), (561,6), (880,0), (1731,2), (304,2).
All five remain feasible at every feasible weighting with L≤1/16. Their costs multiplied by 100 expand as 2+g·(X,Y,Z)+q(X,Y,Z). The gradient rows, in this order, are (1,2,0), (−1,1,−1), (−2,−2,−2), (3,3,0), (−1,−4,0). The verifier extracts the full quadratic matrices from the original edges and checks every absolute entry is at most 4. It also checks each pivot's lower and upper affine margins. Any strictly positive margin m at the center has all slopes of magnitude at most 16m. When a center margin vanishes, both X and Y slopes vanish and the Z slope is nonnegative.

For sign pairs (sign X,sign Y) in the order (−,−),(−,+),(+,−),(+,+), the convex mixtures of these gradients have respective five-index numerator vectors (0,0,8,7,0)/15, (0,0,16,19,10)/45, (8,1,6,0,0)/15, (0,0,10,5,0)/15. Their X and Y coefficients are −sign(X)/3 and −sign(Y)/3, and their Z coefficient is at most −1/3. Consequently the least of the five costs satisfies 100m(w)≤2−L/3+4L²<2 whenever 0<L≤1/16.

### Finite verification on the remainder of the tetrahedron

Run `node check_2039.mjs` from a checkout retaining the original Lean guard. The standalone verifier uses integer arithmetic for all certificate inequalities. It reconstructs the four root vertices, then follows the 1,023-node preorder subdivision, checking each midpoint cut and both children. Its 511 cuts leave 512 tetrahedra of total normalized volume one, reaching maximum depth 26. Each leaf supplies one of four certificates.

* 449 leaves use a fixed filled mask and pivot. Feasibility is affine, so the four corners suffice. The graph's symmetric bilinear form B polarizes twice the unordered energy. All ten distinct corner pairs satisfy B(x_i,x_j)<1/25. Bilinear expansion using barycentric weights proves the entire tetrahedron strict.
* 42 leaves supply a feasible half at the centroid. The verifier computes the maximum vertex L1-distance to that centroid, using orbit multiplicities. Convexity bounds the entire tetrahedron by this radius. The total variation estimate above increases the centroid energy by at most one fourth of that L1-distance and still gives strictness.
* Seven leaves identify a stable set whose weight is at least one half at each corner. Its mask indexes the ten retained vertices in increasing order. Such leaves have zero cost.
* Fourteen leaves lie inside L≤1/16. The local estimate proves strictness except at the specified point.

All filled-policy masks and pivots use original vertex labels. The graph, trace and original numerical inequalities are verified from their source bytes. A local change to either fixed input fails its SHA256 check. The exact replay report is in verification.json. This is a mathematical certificate with a standalone integer verifier.

## Transfer through a support homomorphism

For a verified graph homomorphism onto this template, push the weights forward by summing over fibers. A half on the image lifts proportionally inside each positive-mass fiber, giving a feasible half on the source. Edges in the source only map to edges of the template, and the fiber sums give an upper bound for their total energy. Thus each sufficient test above transfers whenever the pushed weights satisfy its stated hypotheses. The onto classification of the other supports is a separate input.
