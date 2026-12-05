# Eight-cycles in four-regular graphs of orders 13 through 20

Every finite simple four-regular graph of order 13 through 20 without a four-cycle contains an eight-cycle. The argument also applies when the graph has several connected components.

Assume both cycles are absent. Two distinct vertices then have at most one common neighbor. For each vertex $v$, the graph on its four neighbors is a matching. Indeed, two adjacent edges within this neighborhood would form a four-cycle with $v$.

Let $t(v)$ be the number of triangles through $v$. The twelve walks of length two from $v$ that do not immediately return have distinct endpoints. Exactly $2t(v)$ endpoints are also neighbors of $v$. Thus the number of vertices at distance at most two from $v$ is $1+4+12-2t(v)=17-2t(v)$.

At orders 13 and 14 this count forces $t(v)=2$ at every vertex. Every edge then lies in exactly one triangle. The triangles partition the edges, so three divides the edge count $2|V(G)|$. Neither 13 nor 14 is divisible by three.

At any order up to 20, a vertex in no triangle is impossible by the [radius-two argument](triangle_free_root.md). If every vertex belongs to a triangle, the [triangle intersection graph argument](triangle_covered_bound.md) rules out all orders up to 20 at once. Its component count uses the fact that each triangle sends at most one edge to a given small component. When all edges already belong to triangles, the [cubic line graph argument](all_edges_in_triangles.md) gives the stronger lower bound of 69.

The triangle-case counts can also be checked separately for [orders 15 through 17](triangle_path_orders.md) and [orders 18 through 20](triangle_path_large_orders.md).

The upstream Lean checker accepted the exact bounded step using an independent certificate with 35 configurations. The certificate starts from any vertex, so every nonempty four-regular graph with neither a four-cycle nor an eight-cycle has at least 21 vertices. Each connected component inherits all four neighbors of each of its vertices. Summing over the components gives $21c \leq n$ for a graph with $c$ components and $n$ vertices. [Exact checker receipt](../checker/subgraph-47517817297.json)

A second Lean proof establishes the radius-two argument for every triangle-free vertex and then checks 23 configurations for graphs that contain a triangle. The pinned kernel accepted the resulting theorem on all orders 13 through 20. [Analytic and finite certificate replay](../hybrid/kernel-47526713825.json)
