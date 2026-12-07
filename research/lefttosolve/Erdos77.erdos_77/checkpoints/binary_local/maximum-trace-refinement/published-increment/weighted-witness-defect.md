# Exact witness-cover slack in a Ramsey critical cut

For each old near-clique, let its support be the outside vertices with the necessary common colour into it. A red old witness of size k−1 has support of size at most R(i+1,l+j)−1 in a (k+i,l+j)-avoider. After clearing denominators, assign nonnegative integer weights to the witnesses and require demand d at each outside vertex. Summing incidences gives the corresponding exact finite order bound. The source RamseyWeightedWitness.lean states this for unequal changes of either colour.

For a common capacity h, the excess h·(total witness weight)−d·(outside order) equals the sum of two actual deficits. The first sums the coverage above d over outside vertices. The second sums weight times unfilled capacity over witnesses. At zero excess each outside vertex receives exactly demand d and every positive-weight witness attains its maximum size. RamseyWitnessDefect.lean expresses this equality and rigidity over natural numbers.

In Paley(17) the three affine types of maximal old (3,3)-avoiding cores give the following exact values. The native module RamseyPaleyDuality.lean proves the universal lower bound for all common denominators on the five-core. The executable verifier checks all 476 maximal cores, all primal and dual constraints and every integral cover.

| Old core representative | Number of cores | Occupied traces | Fractional cover | Integral cover | Optimal integral covers per core |
| --- | ---: | ---: | ---: | ---: | ---: |
| {0,1,3,4} | 136 | 10 | 5 | 5 | 1 |
| {0,1,4,5} | 68 | 13 | 6 | 6 | 1 |
| {0,1,3,7,8} | 272 | 12 | 9/2 | 5 | 8 |

Consequently the cores minimizing the trace count are disjoint from those minimizing the fractional cost. The five-core has 12 outside vertices. Its ten witness supports all have size 3. At optimum in denominator two the excess is 3·9−2·12=3, coming entirely from overlap at two outside vertices with respective charges 3 and 4. In the four-core types all six witnesses also attain size 3. Their unscaled excesses are respectively 2 and 5. The old set and all of its proper extension witnesses are taken in the displayed Paley graph.

The registered Erdős 77 limit and its value remain open. None of the finite minimization results supplies multiplicative compatibility across arbitrary critical orders.
