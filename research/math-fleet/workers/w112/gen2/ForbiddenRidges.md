# Spanning with forbidden ridge rows in a trivalent simplicial boundary

Let K be a finite simplicial complex of dimension D at least two. Suppose its top homology over each of F₂ and F₃ vanishes, and at most three top simplices meet at any ridge. All rows below are rows of its oriented top boundary, with the original simplex labels. The connected trivalent theorem and its signed block argument are due to the W112 topology investigation at `e52102171e5a1a8622d45d3a31930b47c71a3bf7:research/math-fleet/workers/w112/gen2/TrivalentConnectedAdjacency.md`.

## Avoiding a specified ridge

Fix a ridge e. Form the graph on top simplices using eligible ridges incident to exactly two top simplices, excluding e. If this graph is connected, the top boundary has a full-column minor of determinant ±1 that avoids e. It uses the ordinary rows of a spanning tree of the eligible graph and one additional eligible ridge.

A single oriented ridge cannot support a nonzero simplicial cycle over either field. Its boundary has a nonzero unit coefficient at each of its facets. Consequently, if the boundary of any top chain is supported on e, its boundary vanishes by the chain identity.

Any eligible one-entry row supplies the extra unit for a spanning tree. Otherwise the eligible nonordinary rows have degree three, ignoring zero rows. If none has degree three, the boundary of the mod-two sum of all top simplices is supported on e, contradicting top injectivity. Suppose now that no tree and eligible triple give a unit. For every tree all three signed incidences of each eligible triple agree. In a balanced eligible graph the consistent signs give a nonzero chain whose boundary modulo three is supported on e, again impossible.

In the unbalanced case, take a terminal unbalanced block B as in the connected theorem. Its attachment sets partition the top simplices, and each eligible triple lies entirely in a single attachment. Except possibly at one vertex of B, each attachment can be signed consistently. For a codimension-two face f that is **not contained in e**, the f-coordinate of the second boundary for such an attachment gives the same mod-three equation as in the connected theorem. The forbidden row makes zero contribution at f. Every vertex of B except possibly one has zero or two incident B-edge ridges containing f. The handshake lemma supplies the same conclusion at the exceptional vertex.

Fix a top simplex σ in B. It has a ridge that belongs to a B edge, distinct from e. Regard the D+1 facets of σ as vertices of a complete graph, with their pairwise intersections as edge labels. For each intersection f not contained in e, if either facet is a B-edge ridge, the preceding zero-or-two conclusion makes the other one a B-edge ridge as well.

- If σ does not contain e, σ intersects e in at most D−1 vertices. At most one edge label f can be contained in e. Removing one edge leaves the complete graph on D+1 vertices connected since D≥2.
- If σ contains e, the facets other than e form a clique with eligible intersection labels. The intersection of any two of those facets contains the unique vertex of σ outside e.

Thus every facet other than e of every σ in B is an ordinary ridge with its other top simplex in B. The mod-two sum of all top simplices of B has boundary supported on e. The single-ridge observation makes it a nonzero top cycle. This contradiction proves the claim. The argument covers a forbidden ridge that was itself ordinary, as long as the eligible graph is connected after its deletion.

## Several forbidden ridges

The same proof gives a sufficient criterion for an arbitrary family F of forbidden ridges. Suppose the eligible ordinary graph is connected. Require both of the following properties.

1. No nonzero (D−1)-cycle supported on F exists over F₂ or F₃.
2. For each top simplex σ, the graph on its facets outside F is connected whenever nonempty, using an edge between two such facets when their intersection is contained in no ridge of F.

Then a full-column unit minor avoids all of F. A top boundary supported on F vanishes by the first property. At a codimension-two face contained in no forbidden ridge, the mod-three attachment and handshake equations survive without change. Inside each simplex of a terminal unbalanced block, one incident block edge supplies the first eligible facet. The second property propagates this to every facet outside F. The mod-two contradiction follows. The empty family recovers the connected result.

## A disconnected case

Partition the top simplices into the connected components of their ordinary adjacency graph before removing any row. Call a ridge mixed when its incident top simplices lie in two or more such components. Construct a bipartite incidence graph whose nodes are these components and the mixed ridges, connecting a component to a mixed ridge once when it meets that ridge. When this incidence graph is a forest, the complete physical boundary has a full-column unit minor. Each original component can have an arbitrary signed ordinary graph.

Work through the incidence forest by removing a leaf component and discarding mixed-ridge nodes when they meet fewer than two remaining components. At any stage there is a component C with at most one distinct ridge e shared with a later component. Every mixed-ridge node still in the forest has degree at least two, so an ordinary tree leaf can be chosen on the component side. Isolated components need no forbidden row. Restrict to the simplicial subcomplex generated by the top simplices of C. It inherits top injectivity over both fields: a nonzero top cycle in it would still be a top cycle in K. Its eligible ordinary graph is connected because the original internal ordinary edges of C remain ordinary and none is the shared ridge e.

The single-ridge theorem gives a unit diagonal block on the actual columns of C, using rows that vanish on all later components. Earlier components may also meet these rows. A row selected at an earlier stage vanishes on C and therefore cannot coincide with a row selected now. Ordering the components and the selected rows by this procedure gives a block triangular square submatrix with integral unit diagonal determinants. Its determinant is ±1. This proves the disconnected case without requiring the selected rows of different components to be disjoint in their earlier-column supports.

For an integral-acyclic K this supplies an integral spanning (D−1)-tree through the omitted-ridge criterion. Cycles in the component incidence graph, and ridges of arbitrarily high valence, remain possible in the unrestricted question. This is a mathematical proof. No claim of formal verification is made for the block argument.
