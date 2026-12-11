# Dual track sparsity on the minimal original-coordinate harmonic core

2026-12-11 UTC; w57 generation 3, run w57-erdos99-20261205. Written mathematical proof, not independently reviewed or Lean-verified. Inputs: FULL-CARDINALITY-MINIMAL-CORE-FACE-BUDGET.md (6c13853d142bbbd73e8d5936d20ccc6b551eea3c), TRACK-CROSSING-PHASE-CLUSTERS.md, RHOMBUS-TRACK-DEFECTS.md. The new result is a constraint on the dual incidence graph of rhombus tracks, not the earlier crossing graph.

## 1. Setup and pinned motion condition

Let H be the minimal full-cardinality original-coordinate slack-realization core of a triangle-free global optimizer A of diameter D>8/3, as constructed in FULL-CARDINALITY-MINIMAL-CORE-FACE-BUDGET. Its unit-contact graph is connected and planar; all terminals lie on its exterior facial walk. In particular, for velocities v on H that vanish on all terminals, the inequalities
    (y-x) dot (v_y-v_x) >= 0
on all original unit edges imply v=0. This is the pinned positive-spanning condition from Section 1 of that note (take W to be all nonterminals; if W is empty the conclusion is immediate). It applies at the original positions, not a new smaller-cardinality optimizer.

A track is the path of parallel unit edges joined by opposite-edge links through rhombic bounded faces. Isolated unit edges are allowed as zero-step tracks. Each track has exactly two endpoint incidences at nonrhombic bounded faces or at the exterior, counting the two sides of an isolated edge separately. These assertions follow by strictly increasing normal coordinate along each nontrivial track. The track crossing graph of the earlier note connects two tracks that cross in a rhombus. Here instead define a dual multigraph G*: vertices are all nonrhombic bounded faces and the exterior, and every track is an edge joining its two endpoint faces. Loops and parallel edges are initially allowed. Let G_i be the subgraph on bounded nonrhombic faces, retaining precisely those tracks with BOTH endpoint incidences bounded. We prove G_i is simple and (2,3)-sparse.

## 2. Track circulations integrate to actual pinned velocities

Orient every original unit edge of track j consistently along its unit direction u_j (choose either sign once per track). Give it the same vector increment z_j in R^2, reversing the increment when traversing the edge backwards. Set z_j=0 on all tracks incident to the exterior and on every track not in a selected subgraph S of G_i.

For every rhombus the oriented increments sum to zero: its two pairs of opposite edges belong to their respective tracks and are traversed in opposite directions. At each nonrhombic face the oriented sum is the sum of the z_j of track endpoints with signs. For each track the two endpoint signs are opposite, because the oriented boundary sum across ALL faces cancels edge by edge, including both incidences of bridges, and the intermediate rhombus contributions for this track are zero. Thus these endpoint conditions are exactly the vector-valued circulation equations on an orientation of G*. A loop has two opposite incidences at its one vertex and contributes zero. Orient the exterior facial walk consistently with the face orientation convention (the interior of each face on the left); none of its edge increments is nonzero.

If z is a circulation on S, every facial boundary sum vanishes. Every simple cycle in the planar unit graph bounds a union of bounded faces, and their oriented walks sum to that cycle after cancellation of internal edges. Every closed walk decomposes into simple cycles and immediate reversals, so the vector increments sum to zero on every closed walk. Consequently they integrate by path sums on the connected unit graph to a velocity v on the sites of H, unique up to a common translation. Normalize it to zero on the exterior facial walk; this is possible because the walk is connected and all its increments vanish. In particular v vanishes at every terminal. A nonzero circulation gives a nonzero v since every track contains at least one actual unit edge. Conversely, on each oriented unit edge of track j the first variation of half the squared length is exactly u_j dot z_j. Hence the pinned condition implies:

    the only vector-valued circulation z on S with u_j dot z_j >= 0
    for every track j of S is zero.                                  (1)

No hypothesis on independence of the track directions is needed.

## 3. Sparsity, simplicity and incidence expansion

Let S be any connected subgraph of G_i with v vertices and e tracks. For a connected multigraph the oriented incidence matrix has rank v-1: its rows sum to zero, and a spanning tree gives v-1 independent columns by successive leaf deletion. Thus its real vector-valued circulation space has dimension d=2(e-v+1), including loops and multiple edges.

If d>0, (1) implies e>=d+1. Indeed the map from the circulation space to R^e given by the e first-variation functionals must be injective (otherwise a nonzero kernel vector satisfies all inequalities). Thus e>=d; if e=d the map is surjective and the all-ones vector has a nonzero preimage satisfying the inequalities. Hence
    e <= 2v-3.
If d=0 and v>=2, e=v-1<=2v-3 as well. A loop alone would have v=1,e=1,d=2, contradiction. Two parallel edges alone have v=2,e=2,d=2, again contradiction. Thus G_i is simple, and every connected subgraph with v>=2 satisfies e<=2v-3. Summing over components gives the same inequality for every vertex set of size at least two (isolates included). This is the usual (2,3)-sparsity bound, obtained here on the dual TRACK incidence graph from pinned expansion of the original PRIMAL sites. It does not assume that the dual incidence graph is planar.

For a nonempty set of f bounded nonrhombic faces let p be the sum of their boundary lengths, E=p-4f. In the induced internal-track subgraph let c_1 be the number of isolated faces and c_2 the number of components with at least two faces. There are at most 2(f-c_1)-3c_2 internal tracks. Every face side contributes exactly one track endpoint incidence; thus the number q of tracks with precisely one endpoint in the selected face set satisfies
    q = p-2e_internal >= E+4c_1+6c_2.                              (2)
For the set of ALL bounded nonrhombic faces, these q tracks terminate on the exterior. If b is the exterior walk length, then b>=q. In particular if there is at least one bounded nonrhombic face,
    E <= b-4,
and if their internal-track graph has no isolated faces, E<=b-6. Together with the earlier b+E<=4k (k original diameter edges in H), this gives
    E <= 2k-2
whenever f>0, and the stronger E<=2k-3 when c_1=0. For f=0, E=0. This improves the previous E<=4k alone and is not an assertion that E=o(D).

In particular a bounded cage of perimeter ell has at most one track to each other bounded nonrhombic face and no track returning to itself. It has at least max(0,ell-f+1) distinct tracks terminating on the exterior. Since the track normal coordinate strictly increases through rhombi, its terminal edge midpoint lies in the outward half-plane of its starting edge at the convex cage. When a macroscopic occupied cage exists and the total number of bounded defects is o(D), it therefore sends Omega(D) distinct unit-edge tracks to the exterior. This is a necessary original-coordinate structural restriction, not a shortening deformation.

## 4. Scope

The essential new ingredient is the pinned positive-spanning property of the full-cardinality slack-realization core. It prohibits a nonzero vector circulation on internal tracks with every first-order unit length nondecreasing, even though a generic rhombus tiling need not be rigid. The dual sparsity result is separate from the earlier triangle-free track CROSSING graph. The macroscopic cage alternative and the original positive-density near-unit matching are still possible under these bounds; no general exact original unit triangle, new minimizer, or upstream proof is asserted. The proof is written mathematics only. A natural next step is to include exterior tracks with diameter-component closure constraints, and test whether the resulting circulation cone can be contradicted using terminal geometry.

## 5. Sharper original matching interface and positive reciprocal realization

With p_face=b+p=b+4f+E, the earlier estimate p<=5E gives p_face<=b+5E. By Section 3, E<=2k-2 when f>0. Therefore
    p_face <= (b+E)+4E <= 12k-8      (f>0),
and p_face=b<=4k when f=0. In either case p_face<=12k<=12 pi D. This reduces the linear original-coordinate interface loss from 20 pi D to 12 pi D in the previous full-cardinality face budget. In particular, applying the accepted original n/12 nonunit matching and the previous localization lemma at D>=160,
    |M_rhombus|+|M_off| > n/12-12 pi D.
It remains possible that all surviving matched pairs are off-core. The track count 2M=p_face now gives M<=6 pi D on the actual original-coordinate harmonic core.

There is also a directional strengthening of (1). On the space of vector-valued circulations of G_i, the linear functionals z -> u_j dot z_j positively span the dual space, by (1) and finite-dimensional separation. In particular there exist strictly positive weights lambda_j on ALL internal tracks such that
    sum_j lambda_j u_j dot z_j = 0
for every circulation z. For dimension zero take arbitrary positive weights; otherwise use a small equal positive coefficient on every functional and a convex combination to cancel their sum, as in PINNED-CONTACT-STRESS-AND-BENDING. For each connected component choose a base face and integrate the edge vectors lambda_j u_j on the oriented incidence graph. This is path-independent since the signed edge coefficients of any closed walk are a scalar circulation; taking z_j equal to that signed coefficient times each coordinate basis vector makes the corresponding vector sum zero. Consequently there are reciprocal face positions X_F (not necessarily distinct on nonadjacent faces) such that for every internal track oriented from F to G,
    X_G-X_F = lambda_j u_j
after choosing incidence signs so that u_j is the CCW direction of the edge at F (one may reverse both orientations simultaneously). For the rotated positions Y_F=-J X_F, their edge vectors are positive multiples of the outward normal of the starting convex cage side; these normals point along the increasing transverse coordinate of the actual track. A simple cycle of internal tracks must therefore have a strictly positive weighted vector sum of its traversal normals equal to zero. In particular its oriented normals cannot all lie in a closed semicircle with at least one strictly interior, a directional obstruction beyond the pure sparsity count. No injectivity or planarity of this reciprocal realization is claimed.

The reciprocal realization concerns the exact directions of original core contacts, not the approximate directions of a replacement. Whether the exterior diameter constraints can be included to force a contradiction remains open.

## 6. Improved matching loss by charging empty cages at half rate

The estimate in Section 5 can be strengthened without changing the dual rank argument. Assume D>=160. Use the original short-edge localization of RHOMBUS-TRACK-DEFECTS: every nonunit edge of length at most 1+8/D has its relative interior in exactly one open face of the unit graph. Partition the original vertex-disjoint nonunit near-edge matching M into actual rhombus diagonals, edges with both endpoints outside H, and remaining interface edges. Let x count the last category, grouped by the unique face of their relative interiors.

For the exterior, every such edge uses at least one core endpoint on the exterior walk, and all matching endpoints are distinct, so the exterior group contains at most b edges. For a bounded nonrhombic face of perimeter ell, there are two cases. If its open interior contains no original site, every endpoint of a matching edge in its closure is a boundary vertex (unit boundary edges contain no other site). Hence at most floor(ell/2) such edges occur. This costs at most (5/2)(ell-4), since ell>=5. If the face contains an off-core original site, FULL-CARDINALITY-MINIMAL-CORE-FACE-BUDGET Section 3 gives ell>=7: the six-vertex equality case would already force an original exact unit equilateral triangle. Each interface edge uses at least one of its ell core boundary vertices, so costs at most ell <= (7/3)(ell-4) <= (5/2)(ell-4). The matching edges in rhombic faces are precisely their short diagonals and belong to the first category, by the empty-rhombus lemma.

Thus, charging interface edges face by face (not double-counting edges even when a boundary vertex is incident to several faces),
    2x <= 2b+5E.
If f>0 then E<=2k-2 by Section 3, so
    2x <= 2(b+E)+3E <= 14k-6,
    x <= 7k-3.
If f=0 then E=0 and x<=b<=4k. In particular in all cases x<=7k<=7 pi D. The original verified matching n<12|M| therefore implies the stronger dichotomy
    |M_rhombus| + |M_off| > n/12 - 7 pi D.                         (3)
This improves the 20 pi D loss in the preceding full-cardinality note, and the 12 pi D uniform incidence estimate in Section 5 above. It uses the six-sided occupied-cage obstruction, not just the total number of incident vertices.

Independently, for occupied bounded cages their total perimeter P_occ satisfies
    3 P_occ <= 7 E <= 14k-14        (f>0). If no occupied cage, P_occ=0. The first inequality follows termwise from ell>=7. The earlier eroded-capacity estimate f_F <= (ell/pi-(sqrt(3)-1))^2 <= ell^2/pi^2 then gives, if L is the maximum occupied perimeter,
    total bounded off-core population <= (14/(3 pi)) L D.
This is a smaller coefficient than 20/pi in the prior note. A second independent bound follows directly from Oler's packing inequality applied to all original sites in the convex face including its ell unit-boundary vertices. With rho=2/sqrt(3),
    f_F + ell <= rho area(F) + ell/2 + 1,
    f_F <= rho area(F)-ell/2+1.
By the ordinary isoperimetric inequality this is at most rho ell^2/(4 pi)-ell/2+1. Thus the total bounded off-core population is at most (7/(3 sqrt(3))) L D, after dropping the nonpositive linear correction and using P_occ<=14 pi D/3. This is conditional on the previously used external Oler inequality, not a new formalization of it. The macroscopic-cage conclusion remains, now with a tighter perimeter and population tradeoff.

Neither (3) nor these capacity bounds force a positive integer replacement gain or rule out the original near-edge matching. They sharpen the available structural budgets only.
