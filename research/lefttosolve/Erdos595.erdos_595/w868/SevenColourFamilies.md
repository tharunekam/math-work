# A sharp extension bound on seven vertices

For every simple $K_4$-free graph $H$ on seven vertices, there are seven proper four-colourings $f_0,\ldots,f_6$, with repetition allowed, such that every triangle-free vertex subset of $H$ receives all four colours in at most two of them. Equivalently, a uniformly chosen member of the family makes any specified triangle-free subset rainbow with probability at most $2/7$.

Three independent new vertices can consequently be attached to $H$ in any manner that preserves $K_4$-freeness. Each new neighbourhood is a triangle-free vertex subset. The three neighbourhoods exclude at most six members of the family altogether. Use a remaining member on $H$, then independently give each new vertex a colour missing from its neighbourhood.

Every $K_4$-free graph on ten vertices contains an independent triple. At a vertex of degree at least six, the neighbourhood contains no triangle, and any six vertices contain a triangle or an independent triple. This last fact follows by considering three neighbours or three nonneighbours of any vertex among six. At a vertex of degree at most five, there are at least four other nonneighbours. Two are nonadjacent because the graph is $K_4$-free. They form an independent triple with the vertex. Removing an independent triple leaves a seven-vertex core. Adding isolated vertices handles smaller orders. It follows that every $K_4$-free graph on at most ten vertices is four-colourable, without an edge bound.

## Exhaustive certificate

Start from the empty graph. At order $n$, attach one new vertex with each of its $2^n$ possible neighbourhoods to every current representative. The certificate supplies a representative of order $n+1$ and an explicit permutation for each such extension. The verifier checks bijectivity and compares every edge in both graphs after relabelling. Induction on the order proves that the surviving lists cover all graphs. This argument requires no assumption about an external census or the correctness of the canonical-label search.

The lists for orders zero through seven have lengths $1,1,2,4,11,34,156,1044$. Every terminal representative carries one of these explicit witnesses.

| Witness | Representatives | Verification |
| --- | ---: | --- |
| Four-clique | 359 | All six edges are present. |
| Proper three-colouring | 667 | All edges have different endpoint colours. Repeating this colouring seven times suffices. |
| Seven proper four-colourings | 18 | All seven assignments are proper. For each of the 128 vertex subsets, the verifier checks for a triangle. If the subset is triangle-free, at most two assignments make it rainbow. |

Run the standard-library checker with `python seven_catalogue.py seven-colouring-family.json.gz`. Use the optional `--generate` flag with a different output path to reconstruct the complete certificate. The SHA-256 of the uncompressed JSON is `dedb4ef9d0bf82d9771a925f0ce39e1e84c501c95cb939c06423cff701058780`.

## Sharpness

Take $H$ to be the complement of the cycle on $ℤ/7ℤ$. Its cliques have size at most three. A proper four-colouring partitions the cycle vertices into three disjoint consecutive pairs and a singleton. Once the singleton is specified, the pairs are forced along the six remaining vertices. The seven rotations of $\{0,1,3,4\}$ are triangle-free in $H$, since each is the union of two cycle edges. For the colouring with singleton zero and pairs $\{1,2\},\{3,4\},\{5,6\}$, exactly the rotations by four and six are rainbow. Rotation symmetry gives the same count for every proper four-colouring. Under any distribution on such colourings, the seven rainbow probabilities therefore sum to two. At least one is at least $2/7$.
