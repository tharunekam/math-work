# Seven cover vertices are necessary and sufficient for a nonfolding realization

A triangle system consists of edge labels and a family of triples of labels. A realization sends each label to an edge of a simple graph and sends each prescribed triple to the three edges of a triangle. A fold assigns three values to the labels so that every prescribed triple receives all three values. Repeated labels for the same host edge are allowed.

**Theorem.** Every triangle system realized in a four-clique-free graph with a vertex cover of size at most six admits a fold. There is a nonfolding realization with a seven-vertex cover.

### The six-vertex graph

Every four-clique-free graph on at most six vertices is three-colourable or is the five-wheel. To see this, first add isolated vertices to bring the order to six. A triangle-free graph with maximum degree at most two admits a greedy three-colouring. If some vertex has at least three neighbours, its neighbourhood is independent and the remaining at most three vertices induce a bipartite graph. This also gives a three-colouring.

Otherwise fix a triangle with vertices of colours 1, 2, 3. Each of the three remaining vertices has a nonempty list of available colours, since it cannot be adjacent to the entire triangle. Two adjacent vertices cannot both have the same singleton list. They would form a four-clique with the other two triangle vertices.

If the three remaining vertices form a triangle, every two of their lists have union of size at least two, and their union contains all three colours. Indeed, a missing colour would give a vertex adjacent to the entire second triangle. Hall's theorem gives the required colouring of this triangle. If there is at most one remaining edge, the lists can likewise be coloured.

The remaining case is a three-vertex path. The middle vertex can be coloured unless each of its available colours is the sole available colour of an end. Since adjacent vertices cannot have the same singleton list, failure forces the end lists to be distinct singletons, say `{1}` and `{2}`, and the middle list to be `{1,2}`. The vertex of the fixed triangle coloured 3 is adjacent to all five other vertices. Those five vertices induce a five-cycle. This is the five-wheel.

### Extending over an independent set

Take a vertex cover of size at most six and consider its induced graph. If this graph is three-colourable, use a fresh fourth colour on its independent complement. Otherwise the cover induces a five-wheel. Colour the hub with colour 4 and properly colour the rim with three colours. An outside vertex missing the hub may take colour 4. For an outside vertex adjacent to the hub, its neighbours on the rim form an independent subset of the five-cycle. This subset has size at most two, so the vertex can take a missing rim colour. Outside vertices can make these choices independently, including when their number is infinite.

A proper four-colouring of the host assigns one of the three perfect matchings of the complete graph on the four colours to every host edge. The edges of each triangle receive three different matching labels. Pulling this assignment back along the realization gives a fold.

### Attaining seven

The eleven-vertex witness with graph6 encoding ``J?`DQnrNvx_`` realizes the prescribed 29-label, 22-triangle system in `NonfoldData.lean`, whose nonfoldability is certified there. The vertex numbers are zero-based. Vertices 0, 1, 2 and 3 are independent, so vertices 4 through 10 form a cover. The lower and upper bounds therefore agree.
