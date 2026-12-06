# Real sparse halves on every proper subgraph of the 17-edge representative

Let $G$ be the ten-class graph with key 735071281600. For every proper subgraph of $G$, every nonnegative weighting of total one whose independent sets have weight at most $2/5$ admits a half with ordered-edge cost at most $1/25$. The number of certified full-dimensional simplices in $G$ used here is 998 out of 1,006.

## The coordinate-zero face

Use the earlier 78-vertex heavy-weight polytope and its 1,006 terminal simplices. Every vertex of each simplex has nonnegative coordinates. If a point of a simplex has zeroth coordinate zero, every vertex with positive barycentric coefficient also has zeroth coordinate zero. Thus the intersection with this face is the convex hull of the simplex vertices in the face. For each simplex outside the frozen 998, every vertex in that intersection belongs to another simplex with a verified real sparse-half certificate.

| Original simplex | Number of vertices in the face | Complete simplex containing them |
| ---: | ---: | ---: |
| 99 | 7 | 42 |
| 133 | 6 | 42 |
| 134 | 6 | 42 |
| 154 | 6 | 22 |
| 289 | 8 | 281 |
| 338 | 7 | 45 |
| 508 | 7 | 281 |
| 512 | 6 | 42 |

A heavy weighting on the induced graph obtained by deleting vertex 0 extends to a heavy weighting on $G$ by giving vertex 0 mass zero. Its sparse half on $G$ has zero mass there and restricts to the desired half.

## Edge deletion and transfer

The earlier 16-edge result covers representative 1728351682848. Ten of the seventeen possible single-edge deletions of $G$ admit an explicit edge-preserving map to that graph. Each of the remaining seven admits one to the nine-vertex induced graph obtained by deleting vertex 0. The certificate lists ten vertex images for each deletion. Every proper subgraph embeds in one of these deletions because each vertex of $G$ is incident to an edge.

Transport a weighting through an edge-preserving map by summing each fiber. The inverse image of any independent set is independent, so the image weighting stays heavy. Allocate the selected mass of each image vertex proportionally within its fiber, using zero on zero-weight fibers. The ordered energy can only decrease because products are nonnegative. This proves the assertion for all listed deletions and their subgraphs, even when several vertices have the same image.

## Supports of the registered Vega graph

The previous 148 maximal maps to the 16-edge graph cover 63,329 nonempty supports of the original sixteen vertices. A further 46 explicit domains map to the nine-vertex graph. After taking subsets and removing prior overlap, these account for 719 new supports, all satisfying the four necessary positivity tests in the registered reduction. There are 58 new supports of size nine, 213 of size ten, 272 of size eleven, 148 of size twelve and 28 of size thirteen. The combined count is 64,048 of the 65,535 nonempty supports and 24,157 of the 25,600 passing the four tests. The saturated-mask-and-pivot conclusion follows by the existing finite-coordinate rounding argument. Some supports can also fall under previous nine-class results.

The remaining 1,487 domains have no homomorphism to either of these targets. Their weighted sparse-half statements can require different arguments. In particular this result leaves the full-support registered case open.

The calculation uses the preexisting heavy polytope, triangulation, donor simplex proofs, earlier 16-edge classification, and original Vega support encoding. Run `node verify.mjs` from a checkout containing the pinned Git objects. It independently validates all edge images and face inclusions, all positive support maps, and every negative nine-vertex case by exhaustive forward checking. The native Lean coverage remains recorded by its separate per-declaration checks.
