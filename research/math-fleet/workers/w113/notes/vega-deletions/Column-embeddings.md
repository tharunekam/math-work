# Column embeddings and core deletions in the registered Vega graphs

Fix the full Vega graph from the [upstream declaration](https://github.com/lefttosolve2/open-math-agents/blob/e49b333098e13e030562f10232bcdb2367e9a9f8/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean). Use the eight exterior indices in that declaration. Write the inner vertices of the graph of index $d$ as $(r,c)$ with number $rd+c$, for rows $r=0,1,2$ and columns $0\le c<d$. The position $(2,d-1)$ is absent.

## Every increasing choice of columns gives an induced embedding

Let $2\le k\le d$. Select $c_0<\cdots<c_{k-1}$ from the $d$ columns. Send a core vertex $(r,j)$ of the graph of index $k$ to $(r,c_j)$ and fix all eight exterior vertices. This defines an injective induced graph embedding, including when the last selected column is strictly below $d-1$. In the latter case the embedding simply omits the available third-row position in the last selected column. Every source third-row vertex has $j<k-1$, hence $c_j<c_{k-1}\le d-1$, as required.

For two distinct core indices $p<q$, the registered modular test is equivalent to $d\le q-p\le 2d-1$ in both orientations. Indeed the two residues are $q-p$ and $3d-1-(q-p)$, and the interval is invariant under their interchange. Consider pairs in increasing row order.

| Row separation | Edge criterion |
| --- | --- |
| Same row | No edge |
| One row | The later column is at least the earlier column |
| Two rows | The later column is strictly less than the earlier column |

The last two tests follow by substituting $d+c'-c$ and $2d+c'-c$ into the interval. All three tests survive any strictly increasing map of columns. Core-to-exterior adjacency depends only on the row, and exterior-to-exterior adjacency uses the fixed exterior indices. This proves preservation and reflection of every ordered edge.

## The minimum number of core deletions that permits a three-coloring

Keep all eight exterior vertices. At index $d\ge2$ the minimum number of inner vertices whose removal leaves a three-colorable graph is exactly $d-1$.

For the lower bound, at most $d-2$ removed vertices can meet at most $d-2$ columns. Choose two untouched columns. The embedding with $k=2$ exhibits the entire thirteen-vertex base Vega graph in the remainder. That graph contains the Mycielskian of the five-cycle and admits no three-coloring. The native Lean proof identifies the eleven vertices and verifies all required ordered edges. [Lean proof](https://github.com/tharunekam/math-work/blob/d9e754fc48a48f66fa46f59f9f8faaa15b0acffb/research/math-fleet/workers/w113/notes/vega-deletions/ThreeColors.lean)

For the upper bound delete the whole third row, which has exactly $d-1$ vertices. Give the first and second rows colors 0 and 1. Assign exterior colors, in registered order 0 through 7, as $(1,0,1,2,0,2,2,1)$. Core edges have ends in different rows. Row 0 meets exterior vertices 0 and 3 with colors 1 and 2. Row 1 meets exterior vertices 4 and 1 with color 0. The six hexagon edges, the six edges from an apex to the hexagon, and the edge between the apices all have differently colored ends. This attains the lower bound.

## Consequence for the weighted target

For any single index $d\ge3$, its fractional sparse-half assertion with the registered exterior side conditions implies the base assertion at $k=2$. Push each base weight onto the embedded vertex and assign zero elsewhere. Total mass and all six exterior inequalities are preserved. Any returned half-subweight vanishes off the embedding because it is nonnegative and bounded by the extended weights. Pull it back. Its mass is still one half, and its ordered quadratic energy is identical term by term by the induced-edge identity. The same argument applies between any two indices $2\le k\le d$.

This observation gives no unconditional sparse-half bound at a higher index. A paper or formal result for a core-deleted higher graph may transfer if its hypotheses cover the zero-extended weights and it retains one of these base copies. Hypotheses requiring strictly positive mass at every vertex require a separate limiting argument.

The two general arguments above are mathematical proofs. The accompanying executable supplies an additional finite check against the registered adjacency formula. It tests all column subsets of size at least two for indices 2 through 10, all pairs of columns through index 33, and the displayed coloring at each index from 2 through 33. It performed 7,800 embedding tests covering 1,888,716 ordered pairs, and 70,080 ordered-pair checks of the colorings. These counts describe the finite replay. No new upstream theorem or publication is claimed here.
