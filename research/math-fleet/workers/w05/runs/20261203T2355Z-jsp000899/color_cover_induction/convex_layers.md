# Distance classes removed by convex-layer peeling

Let $S$ be a minimum counterexample, with $2s+2$ sites and $s$ distances. Remove the first $k$ convex hull layers completely, leaving at least two sites. At least $4k+1$ sites have been removed.

For any distinct sites $a,b$ remaining after the removal, one can increase their distance strictly at least $2k$ times using pairs of sites of $S$. At the last removed layer, $a$ lies strictly inside the convex hull of that layer. Strict convexity of squared distance to $b$ gives a vertex of that layer farther from $b$ than $a$ is. Next move that endpoint out through each earlier hull layer, strictly increasing the distance at every step. The same process takes $b$ out through all $k$ layers with the first endpoint fixed. At no stage can the farther vertex coincide with the other endpoint. Strict interior follows from the exclusion of collinear triples; the presence of at least two remaining sites guarantees that each removed layer surrounds a genuine interior set. Thus every pair of remaining sites avoids the globally largest $2k$ length classes.

If at most $4k$ vertices had been removed, their complement would contain at least $2(s-2k)+2$ vertices and use at most $s-2k$ distances, contrary to minimality. In particular the first hull has at least five vertices. More generally a pair with endpoints on layers $i,j$, numbered from the outside starting at 1, has at least $i+j-2$ larger distances, by the same outward moves.

The inequality restricts layer sizes but allows arbitrarily long sequences of layers of size five or larger. It provides no upper bound complementary to the hereditary color-cover bound.
