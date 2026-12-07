# Sparse halves for two distinct positive fiber sizes

Let $H$ be the original sixteen-site Vega graph of index three, or the disjointness graph on the sixteen maximal independent sets of an eleven-site Grötzsch graph. Give any subset of its sites positive capacities. If there are at most two different positive capacities, the weighted graph admits a true half of unordered edge mass at most $1/50$. Zero-capacity sites are unrestricted. Consequently a finite graph mapping to either template has a set of $\lfloor n/2\rfloor$ vertices spanning at most $n^2/50$ edges whenever its nonempty fibers take at most two different sizes. The graph homomorphism supplies the only restriction on edges.

The following finite proof works directly on the two original graphs. The sole external inequality it uses is the sparse-half theorem for triangle-free graphs with independent mass at least $2/5$. The case of real capacities follows by rational approximation preserving the independent-mass halfspace, taking blow-ups and then passing to a convergent subsequence of the selected masses. [Razborov, Theorem 3.6 and Corollary 3.7](https://doi.org/10.1070/SM9615)

## One interval per bipartition

Consider a nonempty occupied support $U$. A bipartite induced graph has an independent half under any capacities. On each other induced graph, partition $U$ into two nonempty sets $P,Q$. Put total mass $t$ on $P$ and $1-t$ on $Q$, distributing each part's mass equally among its sites. Every allowed capacity vector occurs in one such interval. For a maximal independent set $I$, its mass is the affine expression
$$
 \frac{|I\cap P|}{|P|}t+\frac{|I\cap Q|}{|Q|}(1-t).
$$
Impose the upper bound $2/5$ for all such $I$. The intersection with $[0,1]$ is empty, a single point, or a closed interval with rational endpoints. An empty intersection sends the entire bipartition to the independence theorem. The checker builds the nonempty intervals by comparing rational integers. It identifies isomorphic induced supports and, within each support, identifies bipartitions under complementation and its full automorphism group. Both identifications preserve every physical half.

## Mixing true endpoint halves

Write $v_i$ for an integral physical capacity vector at endpoint $i$, with sum $S_i$. An endpoint selection is recorded as $0\le Y_i\le 2v_i$ with $\sum Y_i=S_i$. Its actual half vector is $Y_i/(2S_i)$. For its standard policies, the checker constructs these selections by first taking one independent set in full, then filling a disjoint independent set in order of increasing cost of edges to the first, and finally filling any residual mass by current marginal edge cost. Ties use the original site order specified by the policy. Six remaining intervals use recorded physical corners. Each corner specifies all sites filled to capacity and a possible partially filled site. On each of two or four rational subintervals, the checker reconstructs both endpoint corners, checks their capacity and mass, and verifies the exact mixed quadratic throughout the subinterval.

For a lottery with positive integral multiplicities $w_h$, let $W=\sum_h w_h$ and let $A$ denote the actual adjacency matrix. The matrix
$$
 Q_{ij}=8W S_iS_j - 50\sum_h w_h Y_{ih}^{\mathsf T} A Y_{jh}
$$
represents the gap to $1/50$, up to a positive diagonal rescaling and a common positive factor. Each policy supplies a half throughout the interval by mixing its endpoint halves in the same proportions as the endpoint capacities. The expected energy is at most $1/50$ wherever the gap quadratic is nonnegative on nonnegative coefficients. For two rays this holds exactly when the diagonal entries of $Q$ are nonnegative and either $Q_{01}\ge0$ or $Q_{01}^2\le Q_{00}Q_{11}$. The latter test is the arithmetic–geometric-mean inequality, or completion of a square. A single endpoint needs only its diagonal comparison. At least one selection in the lottery attains the expected upper bound.

The ordinary policies use independent sets maximal in the current graph and its remaining complement. For any interval where the initial scan needs an additional portfolio, the complete finite data gives its endpoint rule and positive integer weights. The standalone checker regenerates all induced graphs, support isomorphisms, maximal independent sets, bipartitions, capacities and half costs. The code stores exact integer arithmetic for the comparisons and checks its integer bounds for the endpoint choices.

Finally, lift selected mass to the actual vertices in each fiber. The host cost bounds the edges in the original graph. Along an equal-and-opposite transfer between any two fractionally selected vertices, the unordered energy is concave. Move to a no-worse endpoint until at most one vertex is fractional, then discard that vertex if the order is odd.

Run `node verify-all-two-size.mjs` in this directory. The original graph on sixteen marked signatures has 40 physical edges. Its site labels are the eleven Grötzsch neighborhood masks and the five remaining maximal independent sets. The Vega graph has an eight-site ordered ground graph, six ring sites and two poles. The separate file `two-level-portfolios.json` also gives a shorter interval replay on all 108 historically unresolved Vega supports and on the full marked graph. That replay checks 152,784 inequivalent interval geometries, including 45,067 empty independence intersections; it tests 253,609 exact coefficients and uses the two-by-two test on 1,064 negative mixed coefficients.

## Full replay

| Host | Labelled support masks | Nonbipartite support types | Inequivalent intervals | Empty intersections | Single points | Ordinary policies | Additional lotteries | Subdivided policies | Explicit-corner intervals |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Vega | 65,536 | 2,457 | 2,237,397 | 1,822,646 | 147,780 | 414,732 | 14 | 2 | 3 |
| Marked signatures | 65,536 | 1,514 | 1,219,784 | 998,726 | 75,415 | 221,046 | 8 | 1 | 3 |

The six explicit-corner intervals use sixteen subintervals in total. Singleton intersections are included in the successful policy counts. Empty support is recorded among the labelled masks and requires no capacity normalization.
