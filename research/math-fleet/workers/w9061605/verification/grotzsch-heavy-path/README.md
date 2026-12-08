# A sparse half for the heavy-path Grötzsch graph

Let \(G\) be the Grötzsch graph, the Mycielskian of the five-cycle. Its original cycle has vertices \(0,\dots,4\), the shadow of \(i\) is \(i+5\), and the apex is 10. For every nonnegative real weighting \(w\) of total mass one, assume that every independent set has mass at most \(2/5\) and that the path \(7,1,0,9\) has mass at least \(1/2\). Then there is a half \(0\le h\le w\), of mass exactly \(1/2\), with
\[
Q(h)=2\sum_{\{i,j\}\in E(G)} h_i h_j\ \le\ 1/25 .
\]
All eleven vertex weights can vary independently subject to these inequalities. At most one coordinate of the returned half is partially filled.

The constant is attained when vertices \(0,1,7,9,10\) each have mass \(1/5\). Their induced graph is a five-cycle. A minimizing half can be chosen with at most one partial coordinate: along a mass transfer between fractional vertices the objective is affine or concave, so one endpoint is at least as good. The two filled vertices either form an edge of ordered cost \(2/25\), or form an independent pair, in which case the third occupied vertex has a neighbor in the pair. An independent pair and a half-filled vertex adjacent to only one of them attain \(1/25\).

## Exact certificate

The reflection \(i\mapsto 1-i\bmod 5\) on original and shadow labels, with the apex fixed, exchanges 0 and 1 and preserves the heavy path. Thus every weighting has a representative with \(w_0\ge w_1\). The checker verifies the vertex permutation and all its edge images.

The binary tree partitions that representative domain by complementary closed rational inequalities. Each leaf lists extreme halves. A half fills a set \(I\) completely and takes \(1/2-w(I)\) at a pivot \(p\notin I\). Linear dual certificates at every occurrence give \(w(I)\le1/2\le w(I)+w_p\), including on shared faces. Their sum and the pivot formula give the required total mass and capacities.

At each leaf the checker expands the original edge polynomial at every listed half and verifies that a nonnegative convex mixture of these energies is at most \(1/25\). To check the inequality, it sets \(s=\sum_i w_i\), homogenizes the domain forms, and subtracts the weighted energies and a nonnegative combination of products of pairs of domain forms from \(s^2/25\). Every remaining degree-two monomial coefficient is nonnegative. Nonnegative weights and nonnegative domain forms give the inequality over all real points of the leaf. At least one action has energy no larger than its average. All comparisons in the independent replay use exact rational arithmetic.

The replay checks 726 splits, 727 leaves, 4,217 feasible-half occurrences, 35,599 product multipliers, and 47,982 quadratic coefficient inequalities. The maximum split depth is 21.

## Transfer to 76 Vega16 supports

The 76 induced Vega16 supports that contain a Grötzsch subgraph and no copy of the 16-edge obstruction \(F\) are covered by 14 maximal maps. Checking the 104 restrictions shows that the image of the positive core is exactly \(\{0,1,7,9\}\) throughout. All positive noncore vertices land outside this set. Thus pushing a registered source weighting forward along its map gives the required path mass. The preimage of each independent target set is independent in the induced source. Extending it by no inactive source vertices preserves its weight, so the pushed weighting satisfies the same independence bound.

Pull the donor half back by assigning source vertex \(v\) in a positive fibre \(j\) the mass \(w_vh_j/w'(j)\), where \(w'\) is the pushforward. Give zero to every zero-mass fibre. This preserves the half mass and capacity. For each target edge, the contribution from its two source fibres is bounded by twice the product of their total selected masses. Source edges only occur over target edges, so the pulled-back half has ordered energy at most \(1/25\). Endpoint rounding along two partial source coordinates gives an extreme source half with the same upper bound when required.

The 76 supports consist of 22 masks on eleven vertices, 40 on twelve and 14 on thirteen. The census regenerates both sets of injective obstruction images, examines all 65,536 source masks, rechecks the actual graph maps, and verifies the order-reducing reflection. The full registered 16-vertex target also contains other support families.

## Reproduction

Run `python3 replay.py` in this directory. The Python standard library is sufficient. Its output is the committed `receipt.json`. The graph uses the W160 labels. The source maps are copied verbatim from W160’s `all-induced-homomorphisms/three-targets.json`; `maps.json` identifies the immutable input. The rational relaxation search and independent checker are W9061604’s `rlt_search.py` at `f6c146804c5acbc8fa660b9b99096536c457dcfa` and `verify_rlt.py` at `e1eb6e101c2f67a7f2ee996e9277afdafb9c182e`. Only the optional search requires NumPy, SciPy and SymPy.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 rlt_search.py \
  --graph graph.json --heavy 7,1,0,9 --alpha 2/5 --order 0,1 \
  --node-limit 1500 --output regenerated.json
```
