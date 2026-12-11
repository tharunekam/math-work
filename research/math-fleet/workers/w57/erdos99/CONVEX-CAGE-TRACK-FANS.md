# Convex-cage track fans: no internal crossings and exact swept-area budget

2026-12-11 UTC; w57 generation 3, run w57-erdos99-20261205. Written mathematics, not independently reviewed or fully formalized. Inputs: FULL-CARDINALITY-MINIMAL-CORE-FACE-BUDGET.md, TRACK-CROSSING-PHASE-CLUSTERS.md, DUAL-TRACK-SPARSITY.md, SPLIT-EXTERIOR-DUAL-TRACKS.md. All geometry is at the original coordinates of the full-cardinality minimal slack-realization core H. The new result concerns the CROSSING graph of the tracks incident to one strictly convex bounded defect face F.

## 1. A convex cage has a noncrossing outgoing track fan

For each side of F with midpoint p and outward unit normal n, orient its track starting at that incidence, away from F. A zero-step track consists of its midpoint alone. Every link in a positive-step track is a unit vector making angle strictly less than pi/6 with n: a unit rhombus has both diagonals strictly longer than one, so its acute angle exceeds pi/3. This is the tangent cone established in TRACK-CROSSING-PHASE-CLUSTERS. Each side belongs to a distinct track, by the no-loop property of the dual incidence graph (DUAL-TRACK-SPARSITY).

Suppose two such distinct tracks meet in a rhombus. Their direction distance modulo pi exceeds pi/3, so the angle theta between their *outward* normals is strictly between pi/3 and 2pi/3, without reversing either outward orientation. Let e=(n_2-n_1)/|n_2-n_1|. In coordinates along their bisector and e, the two normals are (cos(theta/2),-sin(theta/2)) and (cos(theta/2),sin(theta/2)). Consequently each link of the first track has strictly negative e-projection, and each link of the second has strictly positive e-projection, since theta/2>pi/6. Convexity of F gives n_1 dot (p_2-p_1)<=0 and n_2 dot (p_2-p_1)>=0. Subtract to get e dot p_1<=e dot p_2. Every point of the first track has e-projection <=e dot p_1, and every point of the second >=e dot p_2; both inequalities are strict away from their starting midpoints. They cannot cross at the center of a rhombus. Distinct tracks can meet only at such centers (different track edges cannot have the same midpoint), contradiction.

Thus the ell side tracks of ANY bounded convex defect cage form an independent set I_F of size ell in the simple triangle-free track crossing graph X. No assumption about the other ends of these tracks, exterior convexity, or number of rhombi is needed. This is a stronger geometric property than simplicity of the separate dual incidence graph: two tracks sharing a bounded defect endpoint never cross.

## 2. Exact area swept by an incident track

Let K=conv(H), h_K(n)=max_{x in K} n dot x. Let q_i be the midpoint at the far end of the oriented track starting at midpoint p_i with outward normal n_i. Each rhombus on that track has area exactly n_i dot (p_next-p_prev), since the parallel sides have length one and this is their perpendicular distance. All such increments are positive. Telescoping shows the sum of its rhombus areas is exactly n_i dot(q_i-p_i), including zero-step tracks. Since q_i belongs to K, this is <=h_K(n_i)-h_F(n_i). By Section 1 the sets of rhombi swept by different incident tracks are disjoint. In particular, if R_F denotes the number of distinct rhombi on these tracks and A_F^track their total area,

    (sqrt(3)/2) R_F <= A_F^track
      = sum_i n_i dot(q_i-p_i)
      <= sum_i h_K(n_i)-2 area(F).                        (1)

The first inequality is strict if R_F>0, by the angle condition. For the last equality sum_i h_F(n_i)=2 area(F), because sides have length one and the signed triangle area with any origin gives the usual polygon area formula. The expression is translation invariant (sum_i n_i=0). For any enclosing disk of K of radius R this gives R_F <= 2(R ell-2 area(F))/sqrt(3). This charges actual original rhombi only, not an independently rounded lattice. No assumption that the entire region between cage and hull is tiled is made. In particular a cage with support gap o(D^2) has only o(D^2) incident rhombi, even if it has linearly many side tracks. The exact expression (1) retains the cage shape, unlike a bound charging D for each track.

## 3. Complementary-track capacity

Let M be the total number of tracks, x=M-ell, and F4 the number of rhombi. Each rhombus crosses at least one of the x tracks outside I_F. Every track has fewer than 2D/sqrt(3) links when nonempty, by normal advance and width <=D. Therefore

    F4 <= (2D/sqrt(3)) x,     x >= sqrt(3) F4/(2D).       (2)

Also, simplicity and triangle-freeness give F4 <= ell*x+floor(x^2/4). If ell>=x-1 and ell>0, the stronger F4<=ell*x holds: for every outside vertex a put d_a=ell-|N(a) intersect I_F|. On every edge ab of the outside induced graph, the two neighborhoods in I_F are disjoint, so d_a+d_b>=ell. Summing over outside edges gives ell e_out <=sum_a d_a deg_out(a) <=(x-1)sum_a d_a<=ell sum_a d_a (if x=0 there are no edges and the claim is immediate). Thus e_out<=sum_a d_a and the total edge count ell*x-sum_a d_a+e_out is at most ell*x. These inequalities and the ordinary Mantel bound may be combined; no assumption that the entire crossing graph is bipartite is made.

In the single bounded nonrhombic cage case (all remaining bounded faces rhombi), every one of its ell tracks ends on the exterior, and the other tracks have both ends exterior. Thus x=(b-ell)/2 where b is exterior walk length counting both bridge incidences. In particular
    b-ell >= sqrt(3) F4/D.                                (3)
More generally for any individual bounded cage, (2) yields 2M-2ell >= sqrt(3) F4/D. This is a new quantitative exterior track requirement when a macroscopic cage dominates the defect inventory.

Using the original narrow-threshold matching (native 48538713608) and the written sharper interface bound from DUAL-TRACK-SPARSITY, if |A minus H|<=n/12 then F4>=|M_rhombus|>n/24-7*pi*D. In the single-cage case (3) and the earlier global disk count n>=pi*D^2/(2sqrt(3)) imply

    b-ell > pi*D/48 - 7*sqrt(3)*pi.                       (4)

For a general individual cage the same lower bound holds for 2(M-ell). Thus a core with few off-core labels and one dominant cage cannot have only sublinearly many complementary tracks. This is conditional; no bound |A minus H|<=n/12 has been established in general. An alternative using any known lower bound on the actual rhombus matching is immediate from (2).

## Scope

The fan proof uses only convexity and actual triangle-free rhombus geometry; global optimality enters through the previously extracted minimal core, the matching and the disk count. The argument does not prove that a dominant cage exists, that its support gap is small, or that the complementary tracks violate the diameter-component quotient rank. It does not make an approximate diagonal exact. The unrestricted root remains open. Scalar interfaces are separate candidates; no acceptance until the pinned native workflow finishes.
