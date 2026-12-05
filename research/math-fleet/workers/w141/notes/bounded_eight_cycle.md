# Eight-cycles in four-regular graphs of orders 13 through 20

Every finite simple four-regular graph of order 13 through 20 without a four-cycle contains an eight-cycle. The argument also applies when the graph has several connected components.

Assume both cycles are absent. Two distinct vertices then have at most one common neighbor. For each vertex $v$, the graph on its four neighbors is a matching. Indeed, two adjacent edges within this neighborhood would form a four-cycle with $v$.

Let $t(v)$ be the number of triangles through $v$. The twelve walks of length two from $v$ that do not immediately return have distinct endpoints. Exactly $2t(v)$ endpoints are also neighbors of $v$. Thus the number of vertices at distance at most two from $v$ is $1+4+12-2t(v)=17-2t(v)$.

At orders 13 and 14 this count forces $t(v)=2$ at every vertex. Every edge then lies in exactly one triangle. The triangles partition the edges, so three divides the edge count $2|V(G)|$. Neither 13 nor 14 is divisible by three.

At any order up to 20, the presence of a vertex in no triangle is impossible by the radius-two argument in [A triangle-free vertex forces order at least 21](triangle_free_root.md). If every vertex belongs to a triangle, partition vertices by whether they lie in one triangle or two. The case where every vertex lies in two is excluded by the lower bound of 69 proved in [Four-regular graphs whose edges all lie in triangles](all_edges_in_triangles.md). For the remaining cases, the intersection graph of the triangles has girth at least nine. The restrictions on edges outside triangles contradict the possible orders, sizes and component diameters in [The 15-, 16-, and 17-vertex cases](triangle_path_orders.md) and [The triangle-covered case in orders 18, 19 and 20](triangle_path_large_orders.md).

These arguments prove the stated bounded step mathematically. The separate reflected Lean proof and the stock checker receipts record progress toward formal acceptance.
