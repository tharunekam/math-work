# Equality and stability in the two-color Ramsey book bound

Let a complete graph on $N\ge 2$ vertices be edge-colored red and blue. Write $d_v,e_v$ for the red and blue degrees. For each ordered pair of distinct vertices, let $c_{uv}$ count their common neighbors in the color of their edge. Fix an integer $B\ge1$ such that all $c_{uv}\le B-1$. For a graph avoiding a monochromatic $K_k$, $k\ge3$, one can take $B=R(k-2,k)$. The common neighborhood of an edge cannot contain a $K_{k-2}$ in that color or a $K_k$ in the other.

With $T$ the number of monochromatic triangles, counting an edge and a third vertex gives $\sum_{u\ne v}c_{uv}=6T$. Each nonmonochromatic triangle contributes a red-blue pair to $d_ve_v$ at two of its vertices, so $6T=N(N-1)(N-2)-3\sum_vd_ve_v$. Substitute $4d_ve_v=(N-1)^2-(d_v-e_v)^2$ to obtain the exact integer identity

$$
4\sum_{u\ne v}(B-1-c_{uv})+3\sum_v(d_v-e_v)^2
=N(N-1)(4B+1-N).
$$

Nonnegativity yields $N\le4B+1$. At equality, every vertex has red and blue degree $2B$ and every edge has $B-1$ common neighbors in its color. If $u,v$ are joined in blue, the union of their blue neighborhoods has size $2(2B)-(B-1)=3B+1$. It contains both endpoints. Its complement consists of their $B$ common red neighbors. Thus the red graph is strongly regular with parameters $(4B+1,2B,B-1,B)$. Color exchange gives the same statement for blue. If $B=R(k-2,k)$, each edge's common neighborhood is itself a maximum-order avoider for the smaller Ramsey problem, with the two colors appropriately ordered.

When $N=4B$, the sum $d_v+e_v=N-1$ is odd. Each squared degree difference is at least one. An ordered pair missing the common-neighbor bound contributes at least one to the first sum. Hence the number of such ordered pairs is at most $N(N-4)/4$, strictly less than a quarter of the $N(N-1)$ ordered pairs. This gives a concrete stability consequence one vertex below the extremal order.

The companion enumeration checks the integer identity, the stability inequality and the equality parameters on every labeled graph on two through six vertices, then rechecks all pairs in the Paley graph of order 17. The Lean module addresses the last implication from edge saturation and uniform degrees to Mathlib's strongly regular graph predicate. Each stage has a separate verification scope.
