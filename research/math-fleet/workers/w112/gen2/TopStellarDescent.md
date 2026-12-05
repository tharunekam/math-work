# Exact effect of a stellar subdivision at the interior of one top simplex

Let M be the oriented top boundary of a finite D-dimensional simplicial complex, with N top simplices. Stellar-subdivide the interior of just one top simplex σ, leaving its boundary unchanged. The following describes every full-column minor of the subdivided boundary. It requires no homology hypothesis.

## Reduction to a partition of one physical column

Cone the D+1 old facets of σ to the new interior vertex. There are D+1 replacement top simplices; orient each so their sum has the old oriented boundary of σ. Each new interior ridge occurs in the two corresponding replacement simplices with opposite signs, and in no other top simplex. The rows on the new columns are consequently the signed edge differences of a complete graph on D+1 vertices, one for each old facet of σ. Each old boundary ridge still appears in exactly one replacement simplex with its original signed coefficient.

Consider a square full-column submatrix of the new boundary with nonzero determinant. Its selected interior rows must form a forest, since graph-cycle rows are linearly dependent. Let c be its number of components, counting isolated vertices. The selected old row set R has size N−1+c. Pivot successively on tree edges using integer row and column additions. Equivalently, within a component change its coefficient coordinates unimodularly to one common coefficient and the differences from it along the tree. The tree rows then give unit pivots, and the remaining common-coefficient column is the sum of the replacement columns in that component. The other N−1 old top columns were zero on every interior row.

Up to sign, the determinant is exactly that of the selected old rows on the N−1 unchanged columns together with c columns obtained by splitting the old column of σ according to the components. The split columns have disjoint supports on the D+1 boundary ridges and sum to the old column. Each component must contain an old ridge in R, or its residual column vanishes.

Conversely, for any partition of the old boundary ridges into c nonempty groups and any N−1+c old row set R, choose a tree inside each group of the complete graph. Adding their physical interior ridge rows realizes exactly this split determinant. The usual forward preservation of a unit uses one tree on all D+1 replacement simplices and leaves the old determinant unchanged.

## When a refined unit necessarily descends

Suppose a split column has only one nonzero coordinate on the selected old rows. That entry is a signed unit. Expand the determinant along this column and delete its unique row. Merge that group's old ridge set into any surviving group. All its entries on the remaining rows were already zero, so this merging leaves the smaller determinant unchanged in absolute value. Repeat until only one group remains or all remaining groups contain at least two selected old ridges. A final single group is precisely the original physical σ column on the remaining rows. Unselected old facets can be assigned to any group throughout.

It follows that every refined unit descends to an original unit when all but at most one group have a single selected ridge. This holds automatically when D≤2. Conversely, producing a genuinely new unit by a single top-simplex stellar subdivision in dimension three requires exactly two groups of two, and all four boundary triangles of σ must be selected.

In the three-dimensional case choose row orientations making the four entries of the old σ column +1. For a surviving 2+2 split, write the residual columns u and v, and let C consist of the other top columns. If the refined determinant is a unit, choose its orientation so that the cofactor vector h for the N+1 rows of [C,u+v] satisfies h·u=1. Then h·v=−1 by h·(u+v)=0. These cofactors, up to sign, are the original square minors formed by deleting one selected row. If none is a unit, the two coefficients in each pair must have opposite signs and consecutive absolute values of at least two after omission of zeros; in fact neither coefficient can be zero. This supplies a necessary arithmetic filter for coarse triangulations. It does not test old minors using other row sets.

The result is specific to stellar subdivision at the interior of a top simplex. Subdividing a lower-dimensional face changes all its incident top simplices simultaneously. No implication from an arbitrary refined unit to an original unit in dimension three or higher is established here.

## A necessary link condition in a tetrahedral defect

For a 2+2 split, there are four cross edges f of σ, each the intersection of one old face from each group. The simplicial coboundary of the elementary edge cochain at f is an integral triangle cochain g with entries 0 or ±1. It annihilates every old tetrahedron boundary by the chain identity. Its pairing with the first split column u is ±1, since exactly one triangle from that pair contains f. Discard its terms at triangle rows incident to no old tetrahedron, since these are zero rows in both the coarse and split matrices.

Suppose all remaining terms of g belong to the selected old rows R. The old tall matrix [C,u+v] on R has N independent columns: the refined split square [C,u,v] is unimodular. Its left kernel on R has rank one. The cofactor vector h spans that rational kernel and its integral normalization has h·u=1. The restriction of g to R annihilates [C,u+v] and pairs ±1 with u, forcing g=±h on R. Because some entry of g is a unit, at least one corresponding old maximal minor is already a unit.

Therefore a 2+2 witness capable of yielding a genuinely new unit requires, for each of the four cross edges, at least one unselected occupied old triangle containing it. These four triangles must be distinct. Two disjoint edges cannot lie in one triangle, and any triangle containing two intersecting edges of the tetrahedron is one of its original boundary triangles, all of which were selected. In particular the old boundary must have at least N+5 occupied triangle rows. This excludes candidate split witnesses before computing their larger minors.

## Stellar subdivision of a face shared by several top simplices

There is a related exact matrix description at every face τ with q≥2 vertices. Only top simplices σ containing τ change. Each such σ is replaced by the q children with apex the new vertex and base σ without i, indexed by i in τ. Orient the children coherently with σ. There are three kinds of ridge rows.

1. Inside each original σ containing τ there is a separate complete graph on its q children, with signed difference rows. Different old top simplices share none of these interior ridges.
2. Each original ridge ρ containing τ is itself subdivided into q children. The copy indexed by i has the old row coefficients on the i-child of **every** incident top simplex, and zero elsewhere. Orient this copy by the old orientation of ρ. Coherence ensures the indicated signs agree uniformly across incident simplices.
3. A ridge ρ not containing τ remains unchanged. An affected σ incident at ρ can exist only when τ has a unique vertex i outside ρ, in which case σ must equal ρ united with that vertex. Its coefficient moves to its i-child. All other old coefficients stay in their original columns.

This is the complete list: a new ridge has carrier either a top simplex or a ridge through τ, and every ridge not meeting the new vertex is an unchanged old ridge. The third rule includes rows with no affected top simplex. It also accommodates complexes that are not pure by discarding all rows having no top coface.

A nonzero maximal minor again chooses a forest in each of the separate child cliques. Contract all these selected differences. The residual matrix has one column per connected group of children of each affected σ, together with each unaffected old column. On any of its rows the group column is simply the sum of its children's entries. This gives an exact determinant up to sign, and every such choice of forests and external rows is physical.

A unit maximal minor always survives in the forward direction under this operation. Choose a spanning tree in every child clique, and take the same old rows as for the original unit, using any one copy of each selected ridge through τ. After forest contraction the old matrix is recovered. Conversely, any refined unit in which all child cliques are spanned descends. Rows above the same old ridge project to identical rows up to sign, so no two of them survive in a nonsingular reduced minor.

More generally, whenever a group column in an affected σ has exactly one nonzero selected coefficient, it is a unit entry: a single row of types 2 or 3 meets at most one child of that σ. With at least one other group for the same σ, expand along this singleton, remove its row, and merge the group into a surviving group. The remaining matrix is unchanged. Repeat this operation, also accounting for new singletons created when a row is removed. If it leaves a single group in every affected σ, the refined minor descends to an original unit. Otherwise a surviving split group can contain incidences on several copies of a single old ridge, which is one difference from subdivision of a top simplex. This reduction requires no PL routing or homology assumption.

In particular, if the sufficient fine-subdivision theorem holds for a complex K lacking an original unit, the standard stellar construction of barycentric subdivision must have a first elementary face subdivision that creates one. Every refined unit at that first step must resist the singleton elimination above. This is a localization of a possible failure and supplies no automatic descent in the remaining cases.
