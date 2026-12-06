# Adaptive eastern prefixes and the exact 93/11 bound

Retain the first 20 eastern cells. Split a prefix into its two one-bit extensions precisely when it appears in one of the cyclic equality components recorded in strict-pair-29.json. This partitions the 29-bit observations into 1,048,778 classes. Every reset has a well-defined source class and at least one possible destination class.

On this partition, the optimal additive bound on reset duration is 93/11. A score with values from 0 to 45 satisfies 11d + score(next) ≤ 93 + score(current). The matching directed cycle has 22 edges and total duration 186. Its 22 finite words independently realize their stated edges. Summing the edge inequalities gives 93a ≤ 11b for any integer estimate ad + V(next) ≤ b + V(current) whose V depends only on the class. The cycle witnesses may choose different eastern continuations at successive steps.

The graph search used 318,282 active classes and 1,933,544 directed edges. Independent verification followed the score decision diagram directly. For the 50 high-delay patterns it closed 1,652,367 prefix leaves covering 429,496,729,600 complete 40-bit words. For a delay d ≤ 4 the score range gives 11d + 45 ≤ 89 < 93. The resulting pair-arrival deadline is floor((93n+45)/11). The white-ended pulse argument would exclude a singleton center period P with a run of r<P black values followed by white whenever 71P+438 ≤ 115r. The finite-law kernel verification and the center conjecture remain open.

Run `node adaptive-pair-29.mjs strict-pair-29.json ../../candidate/seven-history/W51BlackPairDelay.lean` from this directory to reproduce the graph, scores, witnesses and prefix measure. A third argument regenerates the Lean score and lower-bound modules.
