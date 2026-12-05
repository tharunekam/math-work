# Four shattered columns survive three forbidden graph patterns

A symmetric loopless graph can avoid induced 2K2, K1 joined to C5, and the six-vertex split pattern while shattering four columns. The split pattern has a clique on four vertices and two nonadjacent rows whose neighborhoods partition that clique into two pairs.

The full counterexample has adjacency masks

`[19230,21805,26187,30855,1025,514,260,1800,32451,32165,31638,1801,1802,1804,1807,0]`.

Bit j of mask i indicates adjacency between vertices i and j. Columns 0, 1, 2, 3 have row traces

`[14,13,11,7,1,2,4,8,3,5,6,9,10,12,15,0]`.

These traces cover all sixteen subsets. Exhaustive induced-subgraph checks examine all 1,820 four-vertex subsets and all 8,008 six-vertex subsets. All three forbidden-pattern counts are zero.

The smaller six-pair-trace counterexample has adjacency masks

`[190,349,619,903,515,261,134,841,682,412]`.

Its columns 0, 1, 2, 3 realize traces `[14,13,11,7,3,5,6,9,10,12]`. All three forbidden-pattern counts are also zero.

The historical abstract VC-dimension-four witness has twelve induced wheels. One already appears in its four-column/six-pair-row core, with hub 13 and chordless cycle 3, 6, 11, 7, 10, 3.

The standalone verifier uses degree tests and clique-neighborhood tests independently of the constraint generator that found the new examples. It also checks one explicit positive control for each forbidden pattern. Its output was reproduced in the cloud V8 runtime. Running `node verify_graph_trace_obstructions.js` regenerates the hash-bound JSON receipt.

The attempted deduction of VC dimension at most three from these three graph exclusions fails even with every trace present. The full clean-link hypothesis imposes additional restrictions. Kernel validation of these finite graph examples is pending.
