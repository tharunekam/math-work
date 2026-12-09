# Saturated Delaunay lattice cages without an original triangulation hypothesis

2026-12-09 UTC. w57 generation 2, run w57-erdos99-20261205. Written mathematics, not Lean-verified or independently reviewed. Builds on SHORT-BOUNDARY-LATTICE-CAGES.md at ac4b39e and UNIT-CAGE-LATTICE-EXCHANGE.md. All original sites below belong to the given packing, not a selected replacement optimizer.

## 1. Removing the short-triangulation hypothesis

Let A be a finite one-separated planar set, and P a simple polygon with all its boundary vertices in A and in one unit triangular lattice Lambda, all boundary edges of length <= sqrt(3). Put I=|A intersect int(P)| and I_L=|Lambda intersect int(P)|. No triangulation or density assumption on the original interior is needed. In particular boundary edges have lengths 1 or sqrt(3) and contain no additional original or lattice sites.

The previous sharp shielding lemma shows that compatible points on opposite sides of P are at distance >=1. Replace everything outside P (for this auxiliary construction only) by Lambda outside int(P). Thus
  X = (A intersect int(P)) union (Lambda minus int(P))
is an infinite one-separated set agreeing with Lambda outside a compact region. The boundary vertices coincide. Shielding applies because the interior original sites are at distance >=1 from boundary vertices, as are all exterior lattice sites. Every exterior nonvertex point of the polygon boundary is less than one from an endpoint, since the boundary edge length is <2.

All possible additional one-separated sites for X must lie strictly inside P: if a point outside P were at distance >=1 from X, choose a nearest point of Lambda at distance <=1/sqrt(3)<1. This nearest point must be strictly inside P and is compatible with all boundary vertices. Shielding contradicts the assumed distance from the exterior point. Boundary points cannot be added either. Greedily add admissible sites until none remain. This terminates after finitely many additions, since disjoint radius-1/2 open disks centered in the bounded P fit into its bounded radius-1/2 neighborhood. Let k be the number of additions, Y the resulting infinite set. Every plane point is now at distance strictly less than 1 from Y (including sites themselves). Y is locally finite and relatively dense, so its Voronoi cells are compact polygons, each contained in the radius-1 open disk about its site. Use the usual planar Voronoi-Delaunay dual cellulation, triangulating every cocircular polygon by noncrossing diagonals. Every resulting Delaunay triangle has an empty circumdisk, circumradius R<1 (its center is a Voronoi vertex), and all sides >=1. This standard planar Delaunay existence fact can alternatively be obtained from finite Delaunay triangulations on increasing disks; all Voronoi cells are bounded, local finiteness gives finite local decisions, and a consistent choice of diagonals in each cocircular face suffices. No strict generic-position assumption is used.

For any such triangle T, write a0=sqrt(3)/4. If all sides <=sqrt(3), the trilinear corner identity of SHORT-BOUNDARY-LATTICE-CAGES gives area(T)>=a0, with equality only for (1,1,1) or (1,1,sqrt(3)). The latter has circumradius exactly 1 and is excluded. If its largest side c>sqrt(3), the extended sine rule and area formula give
  area(T)=abc/(4R)>sqrt(3)/4.
Thus equality is possible only for the unit equilateral triangle.

Choose a sufficiently large regular hexagon Q in Lambda with each side partitioned into unit lattice edges, containing P strictly in its interior. Every such unit edge is strictly Gabriel (its closed diameter disk contains no other Y-site: squared distances to the two endpoints sum to at most 1 for any point in that disk). Hence every edge of the subdivided boundary of Q is in the Delaunay triangulation, irrespective of cocircular choices. The triangles inside Q form a disk triangulation of exactly Y intersect Q. Denote its interior count by J and boundary count by b. Pick's theorem for the lattice and Euler's formula for this disk give
  area(Q)=a0(2 J_L+b-2),
  # triangles in Q=2 J+b-2,
where J_L=|Lambda intersect int(Q)|. Since Y differs from Lambda only in int(P), J_L-J=I_L-I-k. Subtracting yields the exact identity
  S(P):=I_L-I=k+(2/sqrt(3))*sum_{T in Q}(area(T)-a0) >= k >=0.      (1)
The left hand side is an integer and is independent of the auxiliary choices. This proves the replacement surplus theorem for any original interior, not just a short-edge triangulation.

If S(P)=0, then k=0 and every Delaunay triangle in Q is unit equilateral. Starting with a boundary unit lattice edge, propagate through the connected dual of the disk triangulation; the third vertex of each adjacent unit triangle is in Lambda. Hence all Y-sites in Q belong to Lambda, and the equal site count forces Y intersect Q=Lambda intersect Q. In particular A intersect P=Lambda intersect P. This proves zero-surplus rigidity without assumptions on original triangulation edges.

## 2. A quantitative certificate using original nonunit edges

Let E be ANY collection of distinct unordered original pairs with endpoints in A intersect P, with length in [1,21/20]. Such a pair ab is a strictly Gabriel edge of Y: for a third site z in its closed diameter disk,
  |z-a|^2+|z-b|^2 <= |a-b|^2 <= (21/20)^2 <2,
contradicting one separation. In particular it is an edge of every Delaunay triangulation above and lies strictly inside Q, incident to exactly two triangular faces.

For a Delaunay triangle T let E_T be the subset of its sides belonging to E, and write s for the length of a side in E_T. We claim
  area(T)-a0 >= (1/32)*sum_{s in E_T}(s^2-1).                  (2)
If all three sides <=sqrt(3), apply the exact box identity and bound area(T)+a0<2 from the preceding note:
  area(T)-a0 >= (1/32)*sum_{r in squared side lengths}(r-1)(3-r).
For s<=21/20, 3-s^2>=1, giving (2). If the largest side c>sqrt(3), it is not in E_T. Name the other lengths a,b. Then area(T)>=a0 ab, because R<1, and ab-1>=(a-1)+(b-1) for a,b>=1. Every selected s contributes s-1=(s^2-1)/(s+1)>=(s^2-1)/(41/20). Since a0/(41/20)>1/32, (2) follows. The argument also covers E_T empty.

Summing (2) in (1) and counting the two incidences of each original near edge gives
  S(P) >= k + (1/(8 sqrt(3)))*sum_{ab in E}(|a-b|^2-1).       (3)
Thus a SINGLE strictly nonunit original near edge with both endpoints in the cage forces S(P)>=1. Neither a preselected short triangulation nor an entire near-unit triangular face is necessary. All additional sites k are auxiliary sites inside P, not globally feasible insertions into the original A unless shielding and the global diameter argument below are used.

An independent useful special case: if A is triangle-free and 3I>b3, where b3 counts length-sqrt(3) boundary edges, S(P)>=1 even without any short-edge information. Indeed S=0 forces exact lattice occupancy; every interior site then has at least three of its six unit lattice neighbors outside P (otherwise two consecutive occupied neighbors give a unit triangle). Every missing neighbor's segment crosses a boundary edge properly, which by sharp shielding equality must be of length sqrt(3) and uniquely determines the missing unordered pair. Counting these pairs injectively into the b3 long edges gives 3I<=b3. This is the previous counting argument, now with no original triangulation hypothesis.

## 3. Genuine global optimality and next obstruction

Let the original A be an n-point diameter minimizer, diameter D>1, and tau the minimum vertex-cover size of its original diameter graph. For finitely many generalized cages P_j with pairwise disjoint interiors, replace all their interiors by their entire respective lattice interiors. All retained boundaries and exterior original points are one-separated from insertions by sharp shielding. An inserted site from another cage is exterior or boundary to P_j and at least one from its boundary by the shielding argument applied to the other cage (or by that cage's lattice separation); consequently the insertions in different cages are also one-separated. All insertions lie strictly inside conv(A), since every polygon is contained in the convex hull of its original boundary vertices. An interior point of the convex hull cannot belong to any diameter pair with a point of conv(A): a small move away from the other endpoint remains in the hull and increases distance. Thus the diameter graph after replacement consists of exactly the original diameter pairs. Deleting a minimum original diameter cover if sum S(P_j)>=tau leaves at least n sites with every pair at distance <D. Take any n of them; if the minimum separation exceeds 1 rescale downward. This is a strict contradiction to global optimality.

Consequently
  sum_j S(P_j) <= tau-1,
  sum_j k_j + (1/(8 sqrt(3)))*sum_j sum_{ab in E_j}(|a-b|^2-1) <= tau-1.
The number of cages each containing an original strictly nonunit near edge is at most tau-1. This is a conditional fixed-cardinality exchange theorem in the ORIGINAL configuration. It does not exclude the general positive-density nonunit matching: one still needs enough lattice-phase boundaries enclosing these edges, or another argument that charges the integer surplus without such boundaries. Approximate boundary phases are not exact boundary phases. The auxiliary Y is not itself an optimizer or an n-point competitor. No unrestricted root proof or verified Lean statement is claimed.

Verification: ordinary written proof only; no Lean or independent checker run. Uses classical planar Voronoi-Delaunay duality and Pick's theorem. No new external proof submission.
