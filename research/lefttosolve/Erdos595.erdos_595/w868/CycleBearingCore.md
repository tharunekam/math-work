# A simultaneous all-characteristics cycle-bearing fixed point

Written ZFC theorem, December 7, 2026. This strengthens FiniteBookCore.md by using only faces involved in finite signed 2-cycles, rather than all incident triangles. The signed-cycle splitter of IntegralCycleExpansion.md is the prerequisite. No native or supplemental Lean proof is asserted for this new result.

For a set S of graph edges, a field K, and e in S, let C_K(S,e) be the set of triangles containing e whose three edges lie in S and which occur with nonzero coefficient in some finite signed K-cycle supported on triangles of S. Here cycles are chains in the kernel of the signed triangle-to-edge incidence map. Equivalently, C_K(S,e) is the coordinate support of the image of the cycle space under restriction to the triangles at e.

The image consists of finitely supported vectors. It is finite-dimensional if and only if its coordinate support is finite: a finite basis has finite union of supports, and conversely finite support bounds dimension. Further, C_K(S,e) depends only on the characteristic of K. Indeed a given finite cycle support uses a matrix with entries 0, 1, -1; whether its kernel has a vector with a specified nonzero coordinate is unchanged under extension of its prime field, by elementary row reduction. Taking the union over finite supports preserves the conclusion. Thus it suffices to test the countable list Q and F_p for prime p.

## 1. Finite cycle charge, with arbitrary ordinal ranks

Let R be a set of removed edges, and K0 the surviving edge set, disjoint from R. Give each e in R an ordinal rank r(e). Put S_e=K0 union the edges f in R with r(f)>=r(e). Fix one field L, and assume C_L(S_e,e) is finite for every e in R. Let d(e) be its size.

Given a colouring of K0 containing no monochromatic finite nonzero signed L-cycle, and a finite list of at least d(e)+1 allowed colours for each e in R, there is an extension to R respecting the lists and still containing no such monochromatic cycle.

Proof. Use compactness of the product of finite nonempty discrete lists. Impose one clopen condition for each finite nonzero cycle: its union of face edges is not monochromatic. Conditions supported entirely on K0 already hold. For finitely many other conditions let F be their finite set of removed edges. Process F in decreasing rank order, breaking ties arbitrarily. Consider the selected cycle conditions for which e is the last removed edge to be coloured. All other edges of each such cycle are survivors or have rank >=r(e). Thus the cycle is supported on S_e. If it could become monochromatic by giving e hue h, every other edge of its support already has hue h. At least one face of that cycle contains e and has nonzero coefficient; that face belongs to C_L(S_e,e). Its two other edges have hue h. Each of the at most d(e) candidate faces can forbid at most one hue, since its other two edges already have fixed values when it is used. Therefore at most d(e) hues are forbidden at this step. Choose a list value outside them. This meets all the selected conditions, and compactness proves the extension.

By IntegralCycleExpansion.md a colouring without a monochromatic finite nonzero signed L-cycle refines by one binary coordinate to a safe edge colouring. In particular R alone has a countable triangle-free cover, even with no surviving colour information, by applying the argument to the graph of R with the same ranks. The cycle-charge bounds only decrease upon deleting edges. When the bound d(e)<=d is uniform, R has a cover by at most 2(d+1) triangle-free layers. The binary refinement is not claimed to preserve the exact original colour names on K0.

## 2. Peeling in all characteristics at once

Define a monotone decreasing operator on edge subsets by

  D(S) = { e in S : C_L(S,e) is infinite for every L in {Q} union {F_p : p prime} }.

Starting with all graph edges, iterate D at successors and take intersections at all limits until stabilization. The same cardinality argument as for ordinary finite-book peeling gives stabilization before |E|^+ for infinite E. Denote the fixed point by S_*. It is the largest edge subset satisfying the displayed condition, by monotonicity and transfinite induction.

Each removed edge e has one removal stage r(e). At that stage choose a field L_e from the countable list witnessing finite C_{L_e}(S_{r(e)},e). Partition all removed edges by this chosen field. For a fixed field L, consider its part R_L with the original ordinal ranks. For each e in R_L, the edges of R_L of rank >=r(e) are a subset of S_{r(e)}. The L-cycle charge in this smaller graph is bounded by the original finite charge. Apply Section 1 with empty survivor set. This part has a countable triangle-free cover, and flattening over the countably many choices of L covers the entire removed graph.

It follows that G is countably triangle-coverable if and only if the graph of S_* is. The forward implication is restriction. For the reverse combine a countable cover of S_* and the deleted graph with disjoint palettes. The deleted edges themselves form an element of the countable-cover ideal, irrespective of the ordinal length of the construction. The same reasoning works for every intermediate stage, with its remaining edges. This is stronger than a countable-stage assertion.

For every field, including arbitrary extension fields, every edge of S_* has an infinite-dimensional local projection of its finite-cycle space. In particular each edge has infinitely many common neighbours internally. If the original host is K4-free, its stabilized graph is also K4-free. Therefore the original Erdős 595 is equivalent, universe for universe, to its restriction to K4-free graphs having these simultaneous local infinite-dimensionality properties.

## 3. Infinitely many disjoint local cycle traces at every edge

For any edge e of S_*, fix a field L. There is a sequence of finite L-cycles z_n such that their restrictions to the triangular faces containing e are nonzero and pairwise disjoint in coordinate support. Construct recursively: after finitely many cycles, require zero coordinates on the finite union of their previously used incident faces. The local projection of the cycle space has infinite dimension, whereas these finitely many equations have finite rank. A nonzero vector in their kernel lifts to a finite cycle, yielding the next nonzero local trace. Each such trace uses at least two incident faces, because the signed boundary equation at e cannot be satisfied by just one nonzero coefficient. For L=Q, clear denominators separately in each cycle to obtain integral cycles. The cycles may share other edges or faces; only the local trace supports at e are disjoint.

Consequently, for any countable colouring of any hypothetical witness, a single monochromatic positive class contains a positive subgraph in which EVERY edge is in infinitely many such local-trace-disjoint cycles, simultaneously for all characteristics. Choose a positive colour class by closure of the countable-cover ideal and then use Section 2. This statement has a strictly stronger requirement than merely forcing arbitrarily high finite book ranks.

## 4. Strictness relative to infinite-book stabilization

Let F be any nonempty finite K4-free graph with an edge. Form the infinite-depth book expansion W(F) from FiniteBookCore.md by repeatedly attaching countably many private common neighbours to each edge, with no other new edges. Every edge has infinitely many internal triangles, so ordinary infinite-book peeling retains the whole graph.

Nevertheless every finite signed cycle, over ANY field, uses only faces already in F. If the support of a putative cycle contains a face using a vertex of positive generation, choose a latest-generation vertex v appearing in that finite support. Its only two earlier neighbours are its parents; no equal-generation edge exists. Hence only its parent triangle can occur in the support through v. At either of its two parent edges this one nonzero coefficient cannot cancel. This contradicts the cycle boundary equation. Thus all cycles use only the finite family of faces of F. All edges have finite cycle charge in the initial graph, and the simultaneous cycle-bearing derivative is already empty after its first step. The strengthening is strict even for K4-free graphs.

Conversely the fixed point itself is not sufficient to force positivity. For example, a complete tripartite graph with all three vertex classes infinite is K4-free and has a three-colour vertex colouring, hence a finite bipartite edge cover. Any edge belongs to infinitely many embedded octahedron boundaries (choose a distinct second vertex in each of its endpoint classes and two vertices from the third class). Each is an integral oriented 2-cycle with coefficients +/-1; its reduction modulo any prime is a nonzero cycle with every original face coefficient nonzero. Varying the two vertices of the third class gives infinitely many distinct faces at the fixed edge over every field. Thus the new fixed point can be the whole graph even though the graph is finitely coverable.

The remaining open construction is a K4-free graph for which the fixed point retains uncountable triangle-cover number, not merely nonemptiness. No transfinite peeling argument here treats countably infinite local charge as finite; no arbitrary countable-degree list extension is claimed. The positive consistency results remain compatible with these necessary conditions.

Verification: complete written compactness, linear algebra and transfinite induction argument. No new compiler run; no root submission. The only imported research theorem is the written signed-cycle binary splitter in IntegralCycleExpansion.md.
