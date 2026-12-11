# Split-exterior dual track graph and diameter-component quotient sparsity

2026-12-11 UTC; w57 generation 3, run w57-erdos99-20261205. Written mathematics, not independently reviewed or fully formalized. Inputs: DUAL-TRACK-SPARSITY.md (fb46d41ab5728bb3cd3fe2ea8f80c042f9527132) and FULL-CARDINALITY-MINIMAL-CORE-FACE-BUDGET.md (6c13853d142bbbd73e8d5936d20ccc6b551eea3c). This strengthens the dual incidence obstruction from internal tracks to all tracks, incorporating original diameter-component equalities. No root solution or new minimizer is claimed.

## 1. Split the exterior at original terminals

Use the same minimal full-cardinality original-coordinate core H, its connected planar unit graph, and its rhombus tracks. Let r be the number of distinct diameter terminals, T the diameter graph on them. Each terminal lies on the exterior walk. Choose one occurrence of each terminal on that cyclic walk, in walk order. Split the exterior walk into r gaps (consecutive arcs between chosen occurrences). Even if a vertex or edge is repeated on the walk, each oriented exterior edge incidence lies in exactly one gap. A gap is nonempty because the chosen occurrences are distinct vertices.

Define G_gap: one vertex for each bounded nonrhombic face, one for each gap, and one edge for every track joining its two endpoint incidences. Initially allow loops and parallel edges. A track with two exterior endpoints may now connect distinct gaps rather than form a loop at the old exterior vertex. Orient each track's unit edges consistently along u_j and orient its dual edge so its endpoint signs agree with the oriented facial sums in DUAL-TRACK-SPARSITY. On the exterior use the consistent exterior face orientation, opposite to bounded-face incidences. For vector increments z_j on the oriented unit edges, the signed sum at a gap is the path sum of increments along that arc, with one common sign convention (choose the direction of traversal of the exterior face for the cyclic order).

If z is a vector circulation on G_gap, each bounded face sum vanishes, and each exterior gap sum vanishes. All original unit graph cycles then have zero increment sum by planar facial cancellation. Integrate by path sums to a site velocity field, unique up to translation, fixing every terminal after subtracting its common velocity. Each unit pair has first variation of half squared distance u_j dot z_j. A nonzero z gives a nonconstant velocity because each track has at least one unit edge. The pinned positive-spanning condition on H therefore forbids a nonzero circulation with all u_j dot z_j >= 0. This argument does not require the exterior walk to be a simple polygon. Repeated vertex occurrences have equal integrated velocities automatically.

## 2. Full split-exterior sparsity

For any connected subgraph with v>=2 vertices and e tracks, the vector circulation dimension is 2(e-v+1). The e contact linear forms must positively span its dual: otherwise a nonzero circulation satisfies every weak unit expansion inequality. If the dimension d>0, e>=d+1 (injectivity, followed by the all-ones preimage argument if e=d). If d=0 the connected subgraph is a tree. Thus e<=2v-3. A loop or two parallel edges alone contradict the same dimension test. Consequently the entire G_gap is simple and (2,3)-sparse, including the tracks with one or both ends exterior. The induced graph on any vertex set of size >=2 obeys the same bound by summing components.

In particular:
* no track has both endpoint incidences in the same terminal gap;
* no two tracks join the same pair of gaps, or the same bounded defect face and gap;
* a bounded defect face of perimeter ell, with f total bounded defect faces, has at least max(0,ell-f+1) distinct neighboring gaps (no loop, no parallel track).

More generally take f>=2 bounded defect faces of total perimeter p=4f+E. Let e be the number of tracks internal to that face set, and q the number of DISTINCT vertices outside that set adjacent by a track, whether other defect faces or gaps. The graph containing all p-e tracks incident to the chosen faces has f+q vertices, so p-e+3<=2(f+q), while e+3<=2f. Adding yields E+6<=2q. For the set of all bounded defect faces the outside vertices are gaps. Thus at least ceil((E+6)/2) distinct terminal gaps must receive tracks. For f=1 all ell endpoint tracks have distinct neighbors. In particular a macroscopic convex cage with o(D) other defects must reach Omega(D) distinct original terminal gaps, not merely Omega(D) exterior incidences. This is a necessary combinatorial dispersion statement; the angular positions of these gaps have not been bounded.

## 3. Stronger quotient rank test with original diameter components

A circulation that fixes all terminal velocities is more restrictive than needed. Section 1 of FULL-CARDINALITY-MINIMAL-CORE-FACE-BUDGET proves that no nonconstant velocity field can have all first-order unit lengths nondecreasing AND identical velocities at endpoints of every original diameter edge. Indeed such a field is a translation per equal-velocity block; that note gives the full-cardinality contradiction. The following uses that stronger property, not a claim of strict first-order diameter shortening.

Let S be a connected subgraph of G_gap with v vertices, e>0 tracks, and q>=1 gap vertices, all other vertices bounded defects. Set z=0 outside S. The q selected gaps divide the cyclic list of r distinct terminals into q nonempty consecutive blocks: terminal velocities are constant on each block because every other gap has zero increment sum. For q=1 there is one block. Form a quotient graph Q of the original diameter graph by identifying the terminals of each such block, keeping all q block vertices and discarding loops for connectivity. Let h be its number of connected components (1<=h<=q).

The allowed scalar gap sums, with zero sums on all bounded-face vertices, have dimension h-1. To see this, assign arbitrary scalar velocities constant on the h components of Q, and take the cyclic differences between adjacent block velocities at the selected gaps. The kernel consists exactly of global constants since the cyclic difference map has connected underlying cycle (q=1 gives zero). The resulting vector of q differences sums to zero. Conversely any allowed gap sums arise this way: terminal values are obtained by summing differences around the circle and equality along every diameter pair is exactly constancy on Q components.

The scalar incidence map of the connected multigraph S has image the full zero-sum space of dimension v-1, and kernel dimension e-v+1. The prescribed subspace of incidence sums just described is contained in its image. Its preimage has dimension e-v+1+(h-1)=e-v+h. With two independent coordinates the admissible increment space has dimension d=2(e-v+h). Bounded face sums vanish, the sum over all gaps is zero, and hence all increments integrate. The terminal differences along original diameter edges are zero by construction. If d>0, the e unit linear forms again must satisfy e>=d+1; if d=0, e=v-h. For e>0 this proves in both cases

    e+1 <= 2(v-h).

If v=h and e>0 the inequality gives a contradiction, so no such S exists. For h=1 it recovers e<=2v-3. For h>1 it saves 2(h-1) tracks. In particular for a track joining two gap vertices, some original diameter pair must connect the two blocks of terminals: otherwise q=h=2 and the single track is forbidden. More generally any connected pure-gap subgraph on q vertices has e<=2(q-h)-1. This constrains a family of exterior-exterior tracks by the actual chord connectivity across its cyclic intervals, without assuming the diameter graph itself connected.

If a connected subgraph consists of f>=2 selected defect faces and all incident tracks, with the remaining endpoints all in q gaps, then p-e_internal is its edge count. Using e_internal+3<=2f and the quotient bound gives

    E+4 <= 2(q-h).

This holds when the stated incidence subgraph is connected and includes all sides of the selected faces. Do not apply it to a disconnected graph without checking the rank component by component.

## 4. Positive reciprocal directions on the split graph

On the circulation space of G_gap the contact functionals positively span, as above. As in DUAL-TRACK-SPARSITY.md there are strictly positive weights lambda_j on every track such that the sum of lambda_j u_j dot z_j is zero for every vector circulation. (For the zero-dimensional space any positive weights work.) On each connected component integrate the vectors lambda_j u_j along its oriented edges, obtaining reciprocal positions X_v for BOTH bounded faces and terminal gaps. Path independence follows by testing scalar closed-walk circulations in each coordinate. Thus every cycle of the split-exterior graph obeys a positive weighted vector closure, including cycles formed solely by exterior-exterior tracks. Their oriented unit directions cannot lie in a closed semicircle with at least one strictly inside. Neither injectivity nor a geometric embedding of this reciprocal graph is asserted.

## 5. Scope and next step

This extends the previous dual-track theorem to constraints from original terminal gaps and actual diameter-component quotients. It is an original-coordinate necessary condition for a full-cardinality minimal core, not a proof that H minimizes diameter at its own cardinality. The proof remains ordinary written mathematics; only separate scalar count interfaces are submitted for native checking. It does not establish that the numerous near-rhombus diagonals from the original matching force a forbidden split-dual subgraph. Seek a relation between near-rhombus track crossings, their gap endpoints, and chord connectivity; or exclude the off-core alternative by an exact global exchange. Root open.
