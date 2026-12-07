# Sparse halves in the high-index Vega graphs at weighted minimum degree one third

Let $i\ge6$. Take any of the four original Vega graphs of index $i$, with either choice of ground deletion and either choice of odd-pole deletion. Give the surviving vertices positive real capacities summing to one. If every weighted degree is at least one third, a continuous half of total mass one half has unordered edge mass at most one fiftieth. The same conclusion holds with zero capacities when the degree inequalities still hold at every surviving template vertex. In particular every finite full-support blow-up with minimum degree at least one third of its order has a set of floor-half its vertices inducing at most $n^2/50$ edges.

## The pole-mass estimate

Write $H$ for the adjacency matrix, $x$ for the capacities, and $T$ for the combined mass of the two poles. A deleted pole has zero mass. The positive integral degree vector $w$ in [Regular-all-indices.md](../finite-razborov/Regular-all-indices.md) satisfies $Hw=d\mathbf 1$, $\sum w=3d-1$. Every one of its six hexagon coordinates is at least $3i-4$. Thus
$$
\sum_j w_j((Hx)_j-1/3)=d-(3d-1)/3=1/3.
$$
The six hexagon excesses sum to $T$. Indeed their degree sum counts each unit of ground mass twice, each unit of hexagon mass twice and each unit of pole mass three times. Summing the six nonnegative summands and retaining their least coefficient gives $T\le1/(3$3i-4$)\le1/42$.

## Removing a rectangle of possible ground edges

The three independent ground blocks have lengths $i,i,i-1$. A ground vertex at offset $j$ in the first, second or third block receives key $3j,3j+1,3j+2$, respectively. An edge along the cyclic sequence of ordered block pairs occurs precisely when the donor key is smaller than the recipient key. This follows directly from the rule $i\le v-u\le2i-1$ on the original increasing ground indices. Ground deletion retains these keys.

Choose an actual support point at a weighted median in each nonempty block. Keys from different blocks are distinct. In at least one cyclic pair the donor median is larger than the recipient median. The upper half by mass of the donor and the lower half by mass of the recipient are then completely nonadjacent. If a median falls inside one vertex's capacity, split the vertex into independent twins to take exactly the required half. If a block is empty, an empty half gives the same conclusion immediately. Permute the three blocks into decreasing order of total capacities. A rotation by two hexagon positions and reflection about an even hexagon site induce all six permutations of the opposite hexagon pairs and preserve pole parity. Hence the sorted pair that supplies the missing rectangle can be any of the pairs $01,12,02$.

The comparison graph has five independent ground pieces, followed by the six hexagon sites in cyclic order and the even and odd poles. Pieces 0, 1, 2 belong to their corresponding sorted blocks. Pieces 3 and 4 are the two pieces forming the missing rectangle. In both split blocks these two pieces have exactly half of their own block's mass. Put in every possible cross-block edge except the complete missing rectangle between pieces 3 and 4. Each ground piece meets its own pair of opposite hexagon sites. Retain the original hexagon and pole adjacencies. This gives an upper bound on physical edge mass for every choice of masses in the thirteen boxes. Any feasible selection in the boxes can be distributed inside the original vertex capacities. A further independent set in this comparison graph also pulls back to an independent set of the true graph.

## The three finite cones

Use eleven coordinates consisting of the three sorted ground totals, the six hexagon masses, and the two pole masses. For the chosen missing pair, let $v$ denote the physical box capacities multiplied by two. Both pieces of a split block have $v$-coordinate equal to the original block total. Every unsplit coordinate is doubled. The exact homogeneous inequalities used in the verifier are the eleven nonnegativities, the two ordering inequalities, the pole-mass bound, and the degree bounds at the six hexagon vertices and the even pole. The latter seven rows depend only on these aggregates and are valid after either deletion.

For each maximal independent set of the comparison graph further impose that its physical mass is at most two fifths of the total. If one of these constraints fails, the true triangle-free graph has an independent set of at least two fifths. The weighted sparse-half result of Razborov then gives the conclusion. For real capacities this also follows by approximating inside the closed rational independent-mass halfspace with rational capacities, blowing up, and taking a convergent subsequence of boxed halves. [A. A. Razborov, More about sparse halves in triangle-free graphs](https://doi.org/10.1070/SM9615)

Starting with the eleven coordinate rays, cut the cone by each homogeneous inequality. An old positive ray and an old negative ray produce a new extreme ray precisely when the intersection of all their previously tight rows contains no third old ray. This follows because the intersection is the smallest old face containing both rays, and a two-dimensional pointed face has precisely two extreme rays. The resulting edge intersection is obtained by cancelling the two signed evaluations in integers. Previously feasible old rays survive. This inductively enumerates every extreme ray, including changes in dimension. The three final lists have 104 extreme rays each.

## The half for a convex combination

At each extreme ray with box vector $v_i$ and sum $S_i$, every policy chooses a vector $Y_i$ with entries between zero and $2v_i$, having sum $S_i$. Thus $Y_i/(2S_i)$ is a half of the normalized capacities. A policy first takes an independent set, then fills a disjoint independent set in the prescribed price order, then fills remaining space using the least current marginal edge mass. These rules are only a compact representation of the endpoint choices. Their optimization properties do not enter the proof.

Write $A$ for the thirteen-site adjacency matrix. If a fixed lottery of positive integer policy weights $w_t$ obeys
$$
25\sum_t w_t Y_{it}^{T} A Y_{jt}\le4 S_iS_j \sum_t w_t
$$
at all pairs of extreme rays, then mixing the selected halves with the same barycentric coefficients as the capacities gives a feasible half under each policy. Expanding the expected unordered edge mass of this mixed half gives the bound $1/50$. At least one of the finitely many policies attains that bound or better.

| Missing pair | Extreme rays | Policies | Exact mixed tests |
| --- | ---: | ---: | ---: |
| 0, 1 | 104 | 8 | 5,460 |
| 1, 2 | 104 | 6 | 5,460 |
| 0, 2 | 104 | 9 | 5,460 |

Run `node verify-ordered-degree.mjs` in this directory. The standalone checker uses integer arithmetic for the entire polyhedral enumeration, the endpoint capacities and the 16,380 mixed comparisons. All mixed comparisons in these certificates are strict. The separate high-independence result supplies its own non-strict bound.

Finally, in a finite graph a continuous half on equal individual capacities can be rounded to a half at no greater edge cost. Transfer mass between two strictly fractional vertices while keeping their sum fixed. The edge sum along this line is concave, so one endpoint is at least as good. Iteration leaves at most one fractional vertex. Discard any final half-vertex when the order is odd.

This result concerns all high indices simultaneously. Arbitrary weightings at the finitely many smaller indices require additional arguments.
