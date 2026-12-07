# Gluing countable covers using local home conflicts

This theorem builds on ranked-bag-gluing.md and DisjointSupportReduction.md. The Lean source now includes the full countable-cover construction and the passage from arbitrary covered pieces to their assigned edges.

## Theorem (local conflict gluing)

Let G be any simple graph with edge set E. Partition E by an arbitrary home map h:E→I. For each i suppose the graph consisting of edges with home i has a countable triangle-free edge cover. For each vertex v define the simple graph C_v on the homes of edges incident to v: two distinct homes i,j are adjacent exactly when some triangle vxy has h(vx)=i, h(vy)=j (or the reverse).

If every C_v has countable vertex chromatic number, then G admits a countable triangle-free edge cover. There is no restriction on the number of homes, cardinalities, adhesion, incidence cycles, or the chromatic number of the global graph of homes.

Proof. Choose a proper colouring t_v:C_v→ℕ independently for each v and a triangle-avoiding edge colouring d_i of the home-i subgraph. All choices are over sets. Fix a well-order of V. For an edge xy with x<y and home i give it the triple (t_x(i),t_y(i),d_i(xy)). The palette ℕ³ is countable. Suppose x<y<z form a monochromatic triangle and put i=h(xy), j=h(xz), k=h(yz). Equality of first coordinates for xy,xz gives t_x(i)=t_x(j). If i≠j then ij is an edge of C_x by the triangle itself, contrary to properness. Thus i=j. Equality of second coordinates for xz,yz gives t_z(j)=t_z(k), hence j=k by C_z. Now the common third coordinate produces a monochromatic triangle in a single home, a contradiction. The same proof works for any infinite palette cardinal λ, replacing ℕ³ by λ³.

## Consequences and a construction target

1. A graph assembled from any family of countably triangle-coverable bag graphs, with every edge contained in at least one bag and each vertex in at most countably many bags, is countably triangle-coverable. Assign each edge one containing bag. The local conflict graphs are countable. This does not assume a tree, running intersection, or finite overlap. It applies to arbitrary cyclic amalgamations of finite Folkman gadgets. Merely adding uncountably many blocks globally is insufficient.
2. The point-countability assumption can be weakened to countable chromatic number of the local conflict graphs. In particular these may have uncountably many vertices but be bipartite, or be disjoint unions of countable graphs. Even two globally incompatible home systems can be handled if their local quotient graphs admit the required proper colours. There is no need to choose a global proper colouring of home indices.
3. Suppose a least-cardinality K4-free witness has order κ. Assign edges to any family of bags each of size <κ. Each home graph has a countable cover by minimality (isolated vertices are immaterial). In every such assignment at least one local conflict graph must have uncountable chromatic number. More strongly, for any such fixed assignment let R={v : χ(C_v)>ℵ₀}. The induced graph G[R] is itself noncoverable: the edges inside V∖R can be coloured by the theorem, restricting the home and local colourings; edges across the cut form a bipartite graph; a cover of G[R] would then combine with these covers by disjoint palettes. Thus |R|=κ. In particular, for every such bag representation the full-cardinality residual consists of vertices having uncountably many incident homes. This is an additional obstruction to locally sparse gadget constructions.
4. The local quotient graph C_v is not necessarily triangle-free, even when G is K4-free. For example, let G be a cone over three disjoint edges, and label the spokes of the three edges by pairs (a,b), (b,c), (c,a). Give rim edges arbitrary homes. Then C_v contains abc. Hence neither K4-freeness nor triangle-freeness of links alone implies the gluing hypothesis. The theorem is a sufficient cover criterion, not a converse.

## Next obligation

For a ZFC witness constructed from finite gadgets, one must arrange interactions with uncountably chromatic local home-conflict quotients on a full-cardinality residual, and also rule out countable triangle-avoiding colourings there. The necessary condition is not sufficient; the connected transitive example already warns against treating local conditions as witnesses. A useful direction is to prescribe and couple the local quotient graphs, with consistency of shared edge homes at both endpoints, while avoiding K4. The point-countable method cannot implement that coupling.

## Lean verification

The theorem `W868.LocalHomeConflicts.cover_from_homes` takes arbitrary graphs on the same vertex type, a countable triangle-free cover for each piece, a symmetric edge-home assignment, and countable labels separating the homes at each triangle. It constructs a cover satisfying the exact upstream predicate `Erdos595.IsCountableUnionOfTriangleFree`. The intermediate theorem `countable_cover` explicitly builds the countable family of graphs and proves every member triangle-free.

The complete source passed Lean 4.37.0-rc2 with `autoImplicit` disabled and warnings treated as errors. All four axiom audits use only `propext`, `Classical.choice` and `Quot.sound`. The exact Lean 4.33.1 replay remains pending. The cardinal consequences above retain their written proofs. Erdős 595 remains open.
