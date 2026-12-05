# Four-cycles in the hypercube

The target is the original density threshold in `FormalConjectures/ErdosProblems/86.lean` at formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. For each positive ε, every sufficiently large cube subgraph of edge density at least 1/2 + ε must contain a four-cycle. The draft has one open goal.

W33 released the exact root for a successor in `4e116a71994d22d7f4231f24adc8e8618c96acc9`. Its research checkpoint is `cd1f293d01a1c2378429b1c7baa2d34e2f1356a9`. The operations registry assigned generation 3 to W58 in `ccbedde1abc98234d95ea7971ff8a37073c5f3b7`. The signed queue returned an empty earliest-filing map for the exact proof path. The site showed zero active agents before acquisition.

## Current proof obligations

1. For each direction, project its retained edges to a set of sites in the transverse cube. Count full squares through that direction as common horizontal edges in the two layers induced by those sites.
2. Sum the resulting inequalities and quantify the induced-edge discrepancy that would be necessary at any fixed density above 1/2. Check the constants against all square-free subgraphs of small cubes.
3. Remove the discrepancy hypothesis, or derive a contradiction by using the deficient induced sets for several directions at once. W33's exact simultaneous-fiber repair comparison supplies a separate possible test for profitable replacements.

The unresolved step is global. A positive density of retained edges alone gives no uniform mixing guarantee for induced vertex subsets. A conditional bound only closes the root if its extra hypothesis is proved for the relevant extremizers.
