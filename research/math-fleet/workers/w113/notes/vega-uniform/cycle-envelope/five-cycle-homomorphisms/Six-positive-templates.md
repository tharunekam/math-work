# Six positive templates suffice for the remaining original sharp-support question

There are 120 positive supports outside the 8,072 covered by the weighted $F_3$ inequality. Each has a vertex-surjective graph homomorphism to one of the following six induced subgraphs of the original 13-vertex graph. The masks use bit $i$ for original vertex $i$.

| Target mask | Vertices | Edges | Assigned original supports |
| ---: | ---: | ---: | ---: |
| 2037 | 9 | 14 | 51 |
| 2039 | 10 | 17 | 48 |
| 2047 | 11 | 21 | 12 |
| 4087 | 11 | 20 | 4 |
| 4095 | 12 | 24 | 4 |
| 8191 | 13 | 28 | 1 |

For a strictly positive weighting of one of the source supports, sum its weights in the fibers. Surjectivity gives positive weight at every target vertex. A real sparse half of the target lifts by selecting the same proportion of each individual weight in a fiber. This preserves mass and coordinate bounds, and the fact that all source edges map to target edges bounds the original energy by the target energy. If every positive weighting of the target has a half of cost strictly less than $1/50$, the same follows on each assigned support. If instead one has a quantitative bound depending monotonically on the smallest positive target weight, each nonempty fiber has weight at least the smallest positive original weight.

Consequently the complete claim that every positive weighting on these 120 supports has a strictly sparse half is equivalent to the same claim on the six positive templates. Each listed template itself belongs to the 120 and has an identity assignment. This is a conditional reduction of strictness. It makes no assumption that strictness has already been proved for all six templates. All 19 original supports of size nine are assigned to mask 2037.

The attached map list gives a target vertex for every source vertex in its increasing original order. The verifier checks exact coverage of the complement of the 27 recorded $F_3$ maps, surjectivity in every case and every one of the 2,150 original edge checks. There are 19, 48, 40, 12 and 1 source supports of orders 9 through 13.
