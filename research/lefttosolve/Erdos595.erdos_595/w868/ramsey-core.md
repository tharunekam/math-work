# A locally uncountably chromatic induced subgraph

Suppose every countable edge coloring of a graph G has a monochromatic triangle. There is an induced subgraph with the same property in which the open neighborhood of **every** vertex has uncountable vertex chromatic number. If G is K₄-free, each of these neighborhoods is triangle-free.

Use a partial edge coloring together with a marked set D of vertices. Color exactly the edges touching D and require that every triangle touching D already has two colored edges of different colors. The empty state satisfies these requirements. Order states by extension of the marked set and the partial coloring without altering existing labels. The union of any nonempty chain is a state. In particular, a triangle meeting the union meets the marked set of an individual state, so its two differently colored edges survive. Zorn's lemma gives a maximal state.

Let R be the set of unmarked vertices. If G[R] had a countable triangle-avoiding edge coloring, it would complete the partial coloring: triangles meeting D already have different colors, and all other triangles lie in R. Hence G[R] still forces a monochromatic triangle for every countable edge coloring.

For a vertex x of R, suppose the neighbors of x in R admitted a proper vertex coloring d by natural numbers. Mark x, retaining all old colors. For each newly colored edge xy set its color to d(y). Every triangle newly meeting the marked set has the form xyz with y,z previously unmarked. Its new edges xy and xz have distinct colors since y and z are adjacent. This strictly extends the maximal state. Thus every neighborhood in G[R] is vertex-uncountably-chromatic. In a K₄-free graph a triangle in such a neighborhood would make a four-clique with its center.

The construction is a necessary structure theorem. It supplies an induced subgraph inside a putative witness. Existence of a witness in ZFC remains open.
