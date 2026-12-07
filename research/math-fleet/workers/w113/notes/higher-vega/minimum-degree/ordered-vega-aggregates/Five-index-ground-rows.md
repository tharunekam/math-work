# A second aggregate certificate from index five onward

For every index $i\ge5$ the median construction in [Ordered-degree-halves.md](Ordered-degree-halves.md) yields a sparse half under the original one-third degree constraints. This proof uses just three additional inequalities on the total capacities of the ground blocks. The repository also contains the earlier, stronger numerical bound for every index $i\ge3$. The interest here is the smaller independent proof and the following weaker aggregate hypotheses. [Earlier all-index bound](../strengthened-degree/Hybrid-Vega-degree-gap.md)

Let $T$ be the sum of the pole masses. For each surviving ordinary ground site $j$ consider the three ground vertices $j-i,j,j+i$, interpreting indices modulo $3i-1$. Whenever these three sites survive and occupy distinct blocks, their ground neighbourhoods cover every ground site once, and $j$ a second time. Indeed the original ground neighbourhood of $h$ is the cyclic interval $h+i,\ldots,h+2i-1$. For the three given values of $h$ these intervals, in order, start at $j,j+i,j+2i$ and have length $i$. They cover $3i$ consecutive positions of a cycle of length $3i-1$. Their external neighbourhoods together contain each hexagon site once and neither pole. The sum of the three degrees is consequently $1-T+x_j$. The lower bound of one third at these sites gives $x_j\ge T$.

Without the ground deletion the three sites occupy distinct blocks except when $j=0$ or $j=2i-1$. Thus each block contains at least $i-1$ sites with capacity at least $T$. After the deletion the three admissible counts in the original block order are $i-2,i-1,i-1$. To check the additional exception, the starts whose triples can use the deleted site are $i-1,2i-1,0$ modulo $3i-1$; the middle one is removed. Sorting the block totals $X_0\ge X_1\ge X_2$ gives
$$
 X_0,X_1\ge(i-1)T,\qquad X_2\ge(i-2)T .
$$
The positive regular degree vector independently gives $T\le1/[3(3i-4)]$ as in the first proof.

In particular it suffices to use $T\le1/33$, $X_0,X_1\ge4T$ and $X_2\ge3T$, together with the six hexagon and even-pole degree inequalities. These hypotheses are stated entirely in the eleven aggregate coordinates. Below independent mass two fifths, the three median comparisons lead to the following complete exact enumeration.

| Missing pair | Extreme rays | Physical policies | Polarized pairs |
| --- | ---: | ---: | ---: |
| 0, 1 | 158 | 7 | 12,561 |
| 1, 2 | 158 | 11 | 12,561 |
| 0, 2 | 158 | 9 | 12,561 |

All 37,683 coefficients pass strictly at $1/50$. The independent-set fallback applies to the true triangle-free host as in the first proof. Run the verifier with the argument `--index-five` to rebuild these cones and the physical endpoint choices. For a graph with a surjective homomorphism to the original host it suffices that the displayed aggregate inequalities hold for the fiber weights. Selecting the resulting masses inside the fibers preserves the same upper bound on the original edges.

