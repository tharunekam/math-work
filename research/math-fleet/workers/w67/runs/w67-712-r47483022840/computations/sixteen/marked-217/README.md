# Every marked eight-set on fourteen vertices forces at most 216 ordinary triples

Let F(n,p) be the maximum number of edges of a tetrahedron-free triple system with one marked vertex c and p other vertices O independent in its link. The remaining vertices form R. Use six counts: ordinary triples off the centre by their number of vertices in O, followed by centre triples using zero or one vertex of O. A triple through the centre cannot contain two vertices of O.

The twenty-step rational certificate gives F(13,8)≤169. A sample keeping c or deleting it and choosing exactly i vertices of O and j of R bounds the expected number of ordinary triples by an earlier F value. Its coefficient on each of the six counts is the number of sample triples of that type divided by the number of all triples of that type. A nonnegative rational combination of these inequalities bounds the original ordinary total whenever each nonempty type receives coefficient at least one. Rounding the resulting upper bound down preserves the inequality since the total is an integer. The verifier checks every coefficient, multiplier, intermediate bound and rounding operation with fractions.

The only marked input caps are F(6,3)≤13, F(9,5)≤51 and F(11,6)≤99. The first two follow by checking all E14 six-point types and all E52–54 nine-point types in the existing small ordinary rosters. At order eleven the separate marked predecessor replay checked all E100–102 types. All other classified input caps in the twenty steps are ordinary extremal numbers for up to eleven vertices.

Suppose an order-fourteen family with 217 edges has a marked eight-set. The centre deletion has at most 172 edges. Indeed, for every E173 or E174 family with a specified eight-set, the fifteen-point marked packet's terminal packing gives seven or eight pair-disjoint old triangles outside the forbidden pairs of O. Only 50 pairs are available for the centre's link, and adding enough edges to reach 217 can omit only six or seven respectively. Each of the eight deletions inside O retains a seven-set and has at most 171 edges by the marked E172 exclusion. The other five noncentral deletions retain an eight-set and have at most 169 edges by the rational certificate. Thus the sum of the fourteen deletion sizes is at most 8·171+5·169+172=2385, below the required 11·217=2387. Any larger system could be reduced to exactly 217 edges while preserving the marked independent set.

```sh
python verify.py > replay.json
cmp replay.json receipt.json
```
