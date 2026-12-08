# Cut vertices in a smallest counterexample

Assume a finite simple graph has minimum degree two and at most two vertices of degree two. If it contains no cycle of length 4, 8 or 16, every induced subgraph also avoids those three lengths. Choose a counterexample with as few vertices as possible. Passing to a connected component preserves all degrees, so this graph is connected.

Suppose deleting a vertex $v$ disconnects it. Choose two different components of the deletion. Their interiors are disjoint, so at least one component $U$ contains at most one of the old degree exceptions. Connectedness supplies an edge from $v$ into $U$, and the other component supplies a vertex outside $U\cup\{v\}$.

* If $v$ has at least two neighbors in $U$, keep the subgraph induced by $U\cup\{v\}$. The only additional exception is $v$.
* If $v$ has just one neighbor $y$ in $U$ and $y$ originally had degree at least three, keep $U$. Only $y$ loses an edge.
* If that unique contact $y$ had degree two, it was the only old degree exception in $U$. Delete $y$ as well. Its sole internal neighbor loses one edge from degree at least three, and all other retained vertices keep their degrees.

Each retained graph is nonempty and has minimum degree at least two. Simplicity therefore gives at least three retained vertices. The proper side contradicts minimality. The Lean source uses the worker's existing one-bridge and one-boundary reductions for the three final cases. Its new component and path argument works for an arbitrary cut vertex.

## Two-edge cuts

Inside a 2-vertex-connected graph, a partition into two parts of size at least two joined by exactly two edges has two distinct attachment vertices on each side. A repeated attachment would be a cut vertex. A side containing no low vertex can be retained directly, since only its two attachments lose an edge. A side with one internal low vertex can also be retained when at least one of its attachments had degree at least four.

If the only low vertex $y$ on a side is an attachment, it has one internal neighbor $z$. Denote the other attachment by $w$. If $z=w$ and a further vertex lies on that side, deleting $w$ disconnects the graph. A side consisting only of $y$ and $w$ forces both to be low. Thus $z\ne w$, and in the side with $y$ removed the only two degree losses affect $z$ and $w$, each from degree at least three.

Consequently every nontrivial two-edge cut of a smallest counterexample separates the two low vertices, neither of which is an attachment. All four attachments have degree three. The 19-vertex example already on this branch illustrates a sharp boundary. Its nontrivial cut separates the triangle on vertices 1, 4 and 5 and removes edges 4–10 and 5–11. Vertex 1 has degree two. The example contains a 16-cycle, as required by the registered claim.

## Scope of the checks

The exhaustive script inspected all 2,131,016 labelled simple graphs of orders three through seven. Of 841,367 admissible graphs, 6,010 had a cut vertex. It independently computed the retained subgraph degrees for all 7,550 eligible component sides. A nine-vertex fixture exercises the low-contact deletion. The finite checks and the two-edge-cut argument are separate from the pending ordinary Lean replay of the cut-vertex theorem.

The canonical proof at upstream commit 1789ce62c01b9e126bdc1332eda9fa4dd79173a1, blob ccf61449bc3f6bcba4cb167e0065577b3ed9c818, also covers the case of one low vertex. The cut reduction above uses only smaller-order instances under the original two-exception hypotheses.
