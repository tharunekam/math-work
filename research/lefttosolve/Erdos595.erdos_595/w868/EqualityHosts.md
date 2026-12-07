# The hosts at the 29-label nonfolding threshold

Let a finite triple system be *realizable* when its labels can be sent to edges of a K4-free graph so that each required triple is sent to the three edges of a triangle. It *folds* when its labels admit a three-colouring in which every required triple has three different colours.

**Equality statement.** If a realizable system on 29 labels does not fold, the used edges in any realization form, after deletion of isolated vertices, one of the fourteen 11-vertex K4-free five-chromatic graphs with 29 edges. Precisely ten of those ambient graphs have a nonfolding full triangle system. The complete lists of inclusion-minimal subfamilies for these ten hosts allow arbitrary omissions of triangle constraints.

A proper four-colouring of the vertices of a host folds its triangles. Identify the four vertex colours with the binary plane and give each edge the difference of its two endpoint colours. This is one of three nonzero elements. In any triangle the three differences are distinct. Consequently the graph formed by the images of all labels in a nonfolding realization cannot admit a proper four-colouring.

Choose an inclusion-minimal set of vertices inducing a graph with no proper four-colouring, and call this induced graph C. Every one-vertex deletion of C is four-colourable, so C is connected, has minimum degree at least four, and has chromatic number exactly five. Its edge count is at most 29. The handshake lemma gives at most fourteen vertices.

The graph-data-free catalogue through order twelve gives fourteen classes with 29 edges at order eleven. At order twelve every positive graph with at most 29 edges consists of one of these order-eleven graphs and an isolated vertex. The minimum edge count of a connected positive graph at order twelve is 30. [Catalogue through twelve](PositiveCatalogueThroughTwelve.md)

## Order fourteen

The low-degree forest inequality from the elementary thirteen-vertex argument applies to every vertex-critical K4-free graph C. Let n be its order, h the number of vertices of degree at least five, e the number of edges between those high vertices, c the number of components induced by the degree-four vertices, and D the sum over all vertices of their degrees minus four. The inequality is n + 3c + 2e ≤ 5h + D, and h ≤ D. It follows by counting low incidences and using twice the number of low edges ≤ 3(n−h−c). At n = 14 with at most 29 edges, D ≤ 2, so the right side is at most 12 and the left side is at least 14. [Low-degree forest argument](ThirteenVertexCritical.md)

## Order thirteen

The following standalone finite argument excludes any 13-vertex K4-free graph of minimum degree at least four and at most 29 edges that requires five colours. It covers a larger edge budget than the direct thirteen-vertex paper proof.

**An independent four-set exists.** Remove four independent vertices. Their degrees total at least 16. The remaining nine-vertex base B has at most 13 edges. It must require at least four colours, since three base colours would leave a fourth for the independent set. The small base generator attaches each new vertex to an arbitrary triangle-free set and retains one representative per canonical adjacency word. There are respectively 1, 4, 20, and 84 eligible bases with 10, 11, 12, and 13 edges, and none with fewer edges.

Every possible neighbourhood of an added vertex has at least four elements and induces a triangle-free subgraph of B. Each isolated base vertex belongs to every neighbourhood because its final degree must be at least four. Enumerate the proper base colourings up to permutations of the four colours, introducing each new colour at its first occurrence. A base colouring extends to all four new vertices exactly when each of their neighbourhoods omits a colour. Thus failure is equivalent to choosing four permitted neighbourhoods which, taken together, block every proper base colouring. A neighbourhood blocks a colouring when it contains all four colours.

Starting with any unblocked colouring, branch on every permitted neighbourhood that blocks it. Charge the neighbourhood size to the remaining edge budget and reserve four edges per remaining new vertex. This search allows all orders of selection, so every possible covering family has a branch. A repeated neighbourhood can be omitted from a covering test because it blocks no additional colouring. A covering family with fewer than four members would also be detected. Among 1,115,685 search nodes no cover exists.

**Every independent set has at most three vertices.** Choose a vertex x of degree four. Such a vertex exists since the average degree is at most 58/13. Its eight nonneighbours induce a K4-free graph S with no independent triple. Its four neighbours induce a triangle-free graph R. There are three possibilities for S, with 16, 17 and 18 edges respectively, and seven triangle-free possibilities for R.

For each vertex i of R try every possible neighbourhood N_i in S. It must induce a triangle-free graph, and it has at least 3−deg_R(i) vertices to reach total degree four. If i and j are adjacent in R, the intersection of N_i and N_j must be independent in S. All four neighbourhood sizes together have budget 29−4−|E(S)|−|E(R)|. These necessary conditions cover every graph in this case. Retain the candidates of minimum degree four and give each an explicit exhaustive four-colouring test. All 137,664 incidence assignments examined pass.

The small base generator refines ordered colour classes by the neighbour counts into every current class. It resolves ties by individualizing each possible vertex and takes the least final adjacency word. The only skipped choices interchange twins by a transposition that fixes all previous choices. Thus the canonical word is invariant under relabelling, and two graphs with the same word are isomorphic. This implementation does not use the catalogue-through-twelve program or an external list of graphs. [Order-thirteen checker](critical_sparse_thirteen.cpp)

## From ambient graphs to triple constraints

The only possible C has 11 vertices and 29 edges. All 29 label images are distinct and together exhaust its edges, since fewer image edges could not contain C. Every ambient edge therefore belongs to the critical subgraph, and all other vertices of the realization can be discarded.

For each of the fourteen ambient representatives, enumerate the triangles in lexicographic order of increasing vertex triples. With the edges as labels, make a conflict graph joining each pair of edges in a required triangle. A folding is exactly a proper three-colouring of this conflict graph. To decide this property, fix the three different colours on one required triangle and branch on the available colours of each uncoloured label. The fixed colours lose no possibility because colour names can be permuted.

Start with all triangles of each host. For each nonfolding family, recursively delete each one of its triangles. As soon as a family folds, all its subfamilies also fold. Memoization therefore visits every nonfolding family and identifies a family as inclusion-minimal exactly when every one-triangle deletion folds. The output identifies each minimal family by the graph6 word of its host and a bitmask on the ordered triangle list. Multiple labelled families may represent the same abstract triple system. [Face enumeration](minimal_nonfolding_faces.cpp) · [Graph6 representatives](eleven-positive.g6)

## Nineteen triangles and the cycle space

For each of the fourteen ambient hosts, its cycle space over the binary field has dimension 29−11+1 = 19. Represent every triangle by the sum of the three unit vectors corresponding to its edges. A nonfolding system on 29 labels has at least 19 distinct required triples. The bound is attained. More precisely, on these hosts a family of required triangles is nonfolding exactly when its triangle vectors span the cycle space.

To see one implication without a search, identify the three prospective edge colours with the three nonzero elements of the binary plane. Three nonzero vectors sum to zero exactly when they are all distinct. A proposed folding therefore sends each required triangle vector to zero under the linear extension from edges. If the triangle vectors span the cycle space, every cycle is sent to zero. Give a root vertex colour zero and sum the edge vectors on a path from the root to each other vertex. The value is independent of the path because any two such paths differ by an element of the cycle space. Endpoints of every edge now have different colours, contrary to the chromatic number five of the host.

For the converse, an independent calculation supplies an explicit folding for each maximal family of triangles whose span is a proper subspace of the cycle space. In a host of triangle rank 19, every nonspanning set of rows can be extended by available rows to rank 18 and included in the closure of that 18-row independent set. Enumerating all such closures therefore covers every nonspanning family. When all triangles together have rank below 19, a single folding of the whole set suffices.

The binary-linear solver represents every label in the quotient by the selected triangle rows. For a trial first coordinate of the proposed map to the plane, impose second coordinate one on each label annihilated by the first. Solve these affine equations by binary elimination. The output is recorded as an explicit word of 29 symbols and verified on every required triangle. Across the fourteen hosts the solver certified all 1,878 maximal folding families. The four hosts with foldable full triangle sets have triangle ranks 18, 18, 18 and 16. The remaining ten have rank 19. [Binary verifier](folding_hyperplanes.py) · [Explicit folding words](folding-flats.json.gz)

Direct counting gives precisely 937 triangle bases across the fourteen fixed ambient representatives. These are exactly the inclusion-minimal nonfolding subfamilies. Each has 19 triangles. This count distinguishes subsets within a chosen representative and does not quotient them by automorphisms. The independent deletion search also found 937 minimal families, every one with 19 triangles. [Execution receipt](equality-hosts-receipt.json)

The executable claims and the structural proofs in this note concern the finite threshold. The complete countable-colour statement of Erdős 595 remains open here.
