# Full even-degree square bands over odd fields

Let q ≥ 17 be an odd prime power. Set k = q − 5. Every integer N in

    (q − 2)² ≤ N < q²

supports a simple k-regular graph containing no four-cycle. These are exactly the orders in the registered band for c = 2. In particular every prime q ≥ 17 gives a full band. The construction uses the old points and centers in the affine host from CONSTRUCTION.md.

Write N = tq + r with 0 ≤ r < q. Then q − 4 ≤ t ≤ q − 1. Each old column x consists of the q points (x,z). An edge between two distinct columns x,u denotes the full matching z ↔ xu − z. The lift of any k-regular column graph is k-regular. Its edges belong to the affine host y+v=xu. A center has available edges to its own column.

When r ≤ t, cyclically order t columns and take the graph of steps ±1 through ±k/2. Insert the r centers by the pair, helper and triangle operations of RECTANGULAR.md. In a pair remove k cross edges and give each endpoint its own center. A lone center with an uncentered helper uses k/2 reflection pairs z ↔ b²−z in that helper column, removing the corresponding k cross edges. When r=t is odd, handle three consecutive columns by alternating matching on k/2 affine six-cycles, pairing all remaining columns. The characteristic is odd, so each reflection has exactly one fixed point and (q−1)/2 two-element orbits. These operations give degree k everywhere.

## The six offsets beyond the center count

Suppose r=t+j with j>0. The possibilities for (t,j) are (q−4,1..3), (q−3,1..2) and (q−2,1). Use j points in the spare column 0 as well as all t centers. Pick the t old columns from the nonzero elements of the field. A spare point (0,y) sees (x,−y) in every old column x. Two of these neighbors in distinct columns x,u are adjacent precisely when xu=C, where C=−2y. Since 2 is invertible, distinct nonzero C give distinct spare points. For each C choose k/2 two-element pairs of the involution x ↦ C/x on the old columns. Reserve these edges of the column graph. At the level of points, replace each reserved edge between (x,−y) and (u,−y) by their two edges to (0,y). This gives exactly k neighbors to the new point and preserves both endpoint degrees. Distinct y give disjoint old endpoints.

The following table supplies enough constants for every offset. Use any j of them.

| Full columns | Coordinates omitted from the nonzero elements | Constants C |
| --- | --- | --- |
| q−4 | 1, −1, b, with both square classes represented | The two products of unlike square class, and 1 |
| q−3 | 1, −1 | 1 and −1 |
| q−2 | 1 | Any nonsquare |

For the first row choose b distinct from 1 and −1. If −1 is a square choose b nonsquare. Otherwise any such b works. Exactly two pairs of the three omitted elements have unlike square class. Their products are distinct nonsquares, since the two pairs share their minority-class element. For either of these two constants the involution has no fixed point and interchanges the chosen two omitted elements. Deleting the third omitted element removes precisely one further old partner. Exactly t−1=k old elements remain paired. For C=1 both fixed points, ±1, are omitted, and deleting b also leaves exactly one unmatched old element.

For the second row C=1 has both fixed points omitted and pairs all t old elements. The involution for C=−1 interchanges the two omitted elements and has at most two fixed points on the old set. At least t−2=k old elements remain paired. For the third row there are no fixed points, and deleting 1 loses only its partner. Thus t−1=q−3≥k old elements remain paired.

## Simultaneous choice of cross matchings and center operations

The forbidden pairs for center operations are the union of the j reserved matchings, of maximum degree at most j≤3. For odd t first choose three distinct columns forming a triangle in the complement. A greedy choice works because each selected vertex rules out itself and at most three neighbors, and t≥13. Pair all remaining columns avoiding the forbidden pairs. Their number m is even and at least 10, and the graph of permitted pairs has minimum degree at least m−4≥m/2. With even t the same degree bound applies to all t columns.

For completeness, a graph on m≥3 vertices of minimum degree at least m/2 has a Hamilton cycle. For a longest path v₁,…,vₗ all neighbors of the endpoints lie on the path. The indices i in 1,…,l−1 with v₁ adjacent to vᵢ₊₁ and the indices with vᵢ adjacent to vₗ have combined count at least m. An intersecting index closes a cycle through every vertex of the path. The minimum degree also makes the graph connected. A vertex outside this cycle would give a longer path, a contradiction. For even m alternate edges of this cycle give the required perfect matching.

Reserve all the center-pair edges and all three edges of the occasional center triangle alongside the partial-point matchings. For t=q−4 use the complete column graph, whose degree is k. For t=q−3 the reserved graph has degree at most 2+1=3; its complement has minimum degree at least t−4≥t/2. Delete a perfect matching of that complement from the complete column graph. The degree becomes t−2=k. For t=q−2 the reserved graph has degree at most 1+2=3. Delete a Hamilton cycle in its complement, giving degree t−3=k. These choices preserve every reserved edge.

Lift the resulting column graph. Make the partial-point switches and give all t centers degree k by the pair and triangle operations. No center operation uses a column pair used by a partial-point switch. The new edges lie in the affine host: links to partial-column points or to an old coordinate's own center. The affine codegree bound excludes four-cycles, including those touching both kinds of new vertices.

## Consequences and finite checks

For any fixed even c≥2 and every sufficiently large odd prime power q, set k'=q−c−3. The same interval [(q−2)²,q²) is the registered band for k',c. The preceding construction gives degree q−5; even-factor descent gives degree k' on the same vertices. For instance, orient Euler tours in each even-regular component. The bipartite graph between outgoing and incoming copies is regular, hence decomposes into perfect matchings by Hall's theorem. Projecting each matching gives a spanning two-factor because the graph was simple and each original edge received one orientation. The union of k'/2 such factors supplies the requested graph. Taking q prime yields one even degree for every sufficiently large prime, a denser sequence than powers of two. The quantified obstruction can still choose different even degrees.

Run `PYTHONDONTWRITEBYTECODE=1 python odd_prime_band.py` to reproduce the finite certificates for q=17,19,23. Each order is checked both by counting unordered length-two endpoints and by intersecting bitset neighborhoods. The transcript records the six mixed offsets and a digest of all canonical edge lists for each field.
