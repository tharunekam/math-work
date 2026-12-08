# Independence thresholds for all 53 apex-deleted source supports

Consider the induced Vega graph on labels 0 through 13. Among its supports, select those that contain the obstruction \(F\) as a subgraph, omit the Grötzsch graph as a subgraph, meet the first eight vertices, and meet all four registered crown pairs. Exactly 53 supports satisfy those conditions. The verifier gives the adjacency lists for both obstructions and the host. [Registered support maps](../../../w9061604/vega16/f-only-donors/maps.json)

On each selected support \(S\), give every vertex in \(S\) strictly positive weight and put zero weight elsewhere. Normalize the total to one and require vertices 0 through 7 to have combined weight strictly greater than one half. Let \(a(S)\) be the infimum of the maximum weight of an independent set under these conditions.

| Exact infimum | Supports | Infimum attained | Infimum approached only |
|---|---:|---:|---:|
| 17/48 | 1 | 0 | 1 |
| 5/14 | 2 | 0 | 2 |
| 13/36 | 5 | 0 | 5 |
| 4/11 | 20 | 18 | 2 |
| 11/30 | 25 | 0 | 25 |

Exactly three of the 53 supports admit these strictly positive heavy-core weights at the independent-set cap \(9/25\). At \(11/30\), 28 admit them. Every one of the 53 admits them at every cap strictly above \(11/30\), including \(3/8\). This identifies which source supports can use the two sparse-half bounds in [PR #579](https://github.com/tharunekam/math-work/pull/579).

On the full 14-vertex support the infimum is \(17/48\). In the closed problem a minimizing vector has integer masses \((6,6,6,6,6,6,6,6,5,11,11,11,5,5)\), total 96 and core mass 48. The dual certificate gives maximum independent-set mass at least \((8+h)/24\), where \(h\) is the normalized core mass. This exceeds \(17/48\) whenever \(h>1/2\).

## Proof

For each support the packet gives a minimizer of the closed problem, which allows zero coordinates and core mass exactly one half. To prove optimality it gives a convex combination of maximal independent sets. Suppose its total membership weight at each vertex is at least \(e+g\) on the core and \(e\) elsewhere, with \(g\ge0\). The same convex combination of independent-set masses is then at least \(e+gh\ge e+g/2\). The verifier checks the integer identities showing that this lower bound equals the upper bound supplied by the minimizing vector.

For an attained endpoint, the packet gives a strictly positive witness with core mass above one half. For an excluded endpoint, the verifier checks a nonnegative linear combination of the vertex weights, the heavy-core difference, and the independent-set slacks. The combination vanishes coefficient by coefficient. A vertex weight or the heavy-core difference has positive coefficient in the combination, which contradicts strict positivity at the proposed endpoint.

Every cap above the closed optimum can be approached inside the strict domain. Mix the closed minimizer with a sufficiently small positive fraction of a strictly positive heavy-core weighting. Such a weighting exists since every selected support meets the core. The independent-set masses are continuous and there are finitely many of them.

## Exact replay

Run `node verify.mjs` with Node.js 18 or later. The verifier enumerates ordinary subgraph embeddings and maximal independent sets directly. It checks every primal, dual and endpoint witness using arbitrary-precision integers. Each weight vector uses the selected vertex labels in increasing order. Endpoint multiplier indices refer in order to these coordinates, the heavy-core difference, and the maximal independent sets in increasing mask order. [Per-support certificates](thresholds.json) · [Verifier](verify.mjs)
