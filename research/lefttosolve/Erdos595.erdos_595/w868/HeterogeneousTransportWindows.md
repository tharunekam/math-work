# Heterogeneous transport windows and weighted forest absorption

Written ZFC supporting result, 2026-12-09. Not the original Erdős 595 solution, not a Lean receipt. Inputs: FolnerCoverHomology.md at 591119b9169c6da660f2be31b1a82f6bc38ecd71; independent review at cc4189231f74532c14107cbab700d5d9473f221c (cleanup/w868-folner-rank-review-20261209/README.md); SectionRestrictedHomology.md; IntegralCycleExpansion.md. The reviewed global-window estimate is valid. Here neither a Følner action nor any global bounded-incoming section is assumed.

## 1. Exact finite-window lower bound with heterogeneous supports

Let p:L→G be any triangle-flat graph covering (unique neighbour lifting and all base triangles lift to triangles), with nonempty fibers. Fix a field K, a total vertex order and a finite nonempty family B of base triangles. Write E and V for the union of their edges and endpoints. Use the fiber D_x of x itself; no common gauge is needed. Let t_xy:D_x→D_y be the transport bijections. Triangle flatness gives t_yz t_xy=t_xz.

For each increasing face a=(x,y,z), independently choose a finite set F_a⊂D_x (possibly empty). Use precisely the lifts of a with least-vertex indices in F_a. For each increasing edge e=(u,v), put W_e⊂D_u equal to the union of the images of all the chosen face windows on that edge: F_a for faces with minimum u and t_xu(F_a) for faces a=(x,u,v) with x<u. An edge with no selected lifts has empty W_e. Put f_W=Σ_a |F_a| and w_e=|W_e|. All sets are finite. The selected lifted face boundary has its image in the direct sum of the lifted edge spaces with these exact coordinate windows.

**Weighted forest bound.** For every spanning forest T of the graph (V,E), the dimension of the space of finite lifted 2-cycles supported on the selected face lifts is at least

    max(0, f_W - Σ_{e∈E\T} w_e).

In particular the best bound from this formula is obtained by choosing a maximum-weight spanning forest with nonnegative edge weights w_e. The same bound holds for any forest, not necessarily spanning.

Proof. The domain is the free space on the selected faces, of dimension f_W. The edge target has dimension Σ_e w_e. The edge-to-vertex boundary on this target has rank at least Σ_{e∈T} w_e: restrict to the forest edge spaces; a leaf of a nontrivial tree receives the coefficient vector of exactly one forest edge, either by minus identity or by a coordinate bijection with sign +. Thus vanishing forces that vector to be zero; strip the leaf and repeat. Empty windows cause no difficulty. The forest restriction is therefore injective. The face boundary lands in the kernel of the edge boundary because the two successive boundaries compose to zero. Rank-nullity now gives the displayed bound. This works in characteristic two as well. All ranks are finite; the vertex space may be unrestricted. No invariance or compatibility between the chosen F_a is used.

In the earlier global Følner setup F_a=F in a fixed gauge, each W_e⊂F' and a spanning forest leaves q=|E|-|V|+c edges. The new bound implies the earlier f|F|-q|F'| bound, and can be strictly stronger because windows only count the coordinates actually appearing on each edge and allow heavy edges to be absorbed by the forest.

## 2. A local finite-window certificate for a countable cover

For a fixed positive integer D consider this condition on a graph and its covering:

(W_D) For every finite nonempty family B of triangles there exist a positive integer n, windows F_a of size n for every a∈B, and a forest T of its underlying graph such that Σ_{e∉T}|W_e|≤Dn|E|.

The integer n, all windows and the forest may be chosen afresh for B. No global section, common fiber labeling, or uniform bound on any individual forest edge is required. It suffices to test families connected in the triangle-adjacency graph (faces joined by a shared edge), since those components have disjoint edge sets, and the density inequalities below can be summed without needing to join their windows or forests. This connected-family variant is often more useful.

Suppose the algebraic lifted top cycle space is zero. The bound in §1 gives n|B|≤Σ_{e∉T}|W_e|≤Dn|E|; hence |B|≤D|E|. This inequality for all finite triangle families implies a (2D+1)-colour edge splitter, as follows. For any finite family, Hall applied with D copies of each edge assigns a representative incident edge to each face, no edge representing more than D faces. For each face join its representative to one different edge of that face in a conflict graph on the original edges. Retain one directed arrow per undirected conflict edge, pointing from a chosen representative. The outdegree is at most D. Every finite induced subgraph therefore has average degree at most 2D, hence a vertex of degree at most 2D; greedy deletion and reversal give a proper (2D+1)-colouring. This splits the finite family. Compactness in the product of finite discrete palettes splits every face at once. The argument includes graphs with no triangles.

More generally, it suffices that the base admits a countable edge partition such that each part has some finite D (possibly a different covering and field for each part) with (W_D) and zero lifted top cycle space. Use disjoint refinements of the countable partition. Condition (W_D) alone is not claimed to imply coverability when lifted cycles are abundant.

For the small-cycle variant, the cover and field may first be fixed on the whole graph. If h is the dimension of the algebraic lifted cycle space, the independent review provides a set P of at most h base faces detecting every nonzero lifted cycle: for finite h use coordinate functionals spanning the dual on that finite-dimensional subspace, and for infinite h use the union of basis supports and project. For every choice of one edge per face in P, delete the chosen edges. The restricted cover has no lifted cycles, since remaining face chains avoid P. Condition (W_D) is inherited by any edge subgraph without changing the windows for its finite face families. Thus the complement of the chosen edges has a finite splitter. The chosen-edge graph is countably coverable if h≤2^ℵ₀ (first differing binary coordinate of endpoint codes), or if h<κ in a least-cardinality K4-free witness of size κ (by minimality). For countably many parts the same argument applies separately; no uniform D is required.

The new criterion allows the transport action to be nonamenable. For example take a finite connected graph with fundamental group free of rank two (a wedge of two squares), attach a filled triangle at its common vertex, and take the universal cover of the flag complex. It is triangle-flat and has zero top cycle space (each lifted face has an edge in no other lifted face). Its monodromy regular action of the rank-two free group is not Følner. Yet (W_D) holds with D=3 for the finite base: choose a singleton per face; Σ_e |W_e|≤3|B|≤3|E| because here there is just one triangle. This illustrates strictness of the sufficient hypotheses, not a novel difficult coverability example.

## 3. Uniform local transport obstruction in a hypothetical least witness

Suppose G is a least-cardinality K4-free witness, with |V(G)|=κ. Let p:L→G be any triangle-flat covering and suppose its lifted algebraic cycle space has dimension h<κ over some field. No amenability hypothesis. For ANY countable edge colouring of G there exists ONE monochromatic noncoverable edge graph H, since otherwise countably many refinements give a safe cover of G.

Choose P detecting the full lifted cycle space as above and remove all its endpoint vertices from H; there are fewer than κ of them. Edges of H incident to these vertices are coverable: internal edges by minimality and the crossing edges by a single bipartite colour. So the remaining graph H' is noncoverable and its restricted covering has zero lifted cycles. This remains true after removal of ANY further set of fewer than κ base vertices. No regularity of κ is required.

Fix an arbitrary sequence of positive integers m_β (β<κ). There exist κ pairwise vertex-disjoint finite families B_β of monochromatic triangles in H' such that their face adjacency through shared edges is connected and

    |B_β| > m_β |E(B_β)|.

Indeed otherwise for some finite threshold m every finite family in the remaining graph has |B|≤m|E(B)|, giving a finite splitter by §2, contradiction. A family violating this bound has a shared-edge component violating it, because edge counts add across those components. Recursively choose a violating component outside the union of prior supports; each stage has fewer than κ forbidden vertices. This argument also works at singular κ, because the union of |β| finite sets has size at most max(|β|,ℵ₀)<κ.

For EVERY choice of nonempty equal-size windows F_a of size n on the faces of any such B_β, and EVERY spanning forest T, the weighted forest bound with zero kernel gives

    Σ_{e∉T} |W_e| ≥ n|B_β| > m_β n |E(B_β)|.

In particular some nonforest edge has more than m_β n distinct selected lift coordinates. This holds even when the choices are independently optimized for that specific finite family, and when T is the maximum-weight forest. It is an actual simultaneous obstruction to heterogeneous window certificates on the same fixed finite support, not just an existential bad section.

A second consequence uses a spanning tree of B_β's underlying connected graph to identify all fibers with the root fiber D. In this tree-normalized gauge each transport is the monodromy permutation from a loop using edges in E(B_β). Let S be the finite set of transports needed by the face boundary formula (the t_xy for x<y<z among its faces). For every finite nonempty F⊂D take all windows equal to F. Writing q=|E|-|V|+1>0 and F'=F∪⋃_{s∈S}s(F), the rank bound implies

    |F'|/|F| ≥ |B_β|/q > m_β.

This holds for every gauge (though only tree-normalized gauges identify the permutations with actual loop monodromy). For m_β≥2 the action of the subgroup generated by these actual loop permutations on the full fiber has no finite Følner windows for that finite S. In particular it has no finite orbit. This is a finite-support local obstruction: not merely nonamenability of the whole fundamental group. All groups and permutations here come from the covering, without needing to assume the cover regular or connected. We do not infer a nonabelian free subgroup or a uniform normalized spectral gap.

Thus any proposed small-homology covering of a least witness must allow arbitrary finite local transport expansion after every countable colouring and small deletion; the weighted bound gives a stronger gauge-independent form. Conversely, ruling out that transport complexity for some small-homology covering would suffice to exclude that graph as a witness. No such covering is constructed for all K4-free graphs. The original existence question remains unsolved.

## Verification and scope

Self-contained finite-support linear algebra, Hall, finite graph coloring and cardinal recursion. The independent reviewer validated the predecessor and its finite charge and infinite-sheet refinements, not this new heterogeneous-window theorem. No Lean verification or checker receipt for this theorem; no upstream root filing.
