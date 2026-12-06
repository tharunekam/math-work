# A 41-point progression-free set on [1,90] must contain at least two full reflection pairs

Partition [1,90] into the 45 pairs {i,91−i}. Every 41-point set avoiding nonconstant four-term arithmetic progressions must contain at least two complete pairs. The earlier high-pair classification independently gives an upper bound of 16 complete pairs for such a set.

If no pair is complete, each has one of three states: take its smaller member, take its larger member, or omit both. With at least 41 selected points at most four pairs may be omitted. For each of the 1,305 physical progressions, write the signed pair label of each of its members. Discard a progression requiring both orientations of the same pair. The 1,272 remaining distinct forbidden assignments characterize the condition exactly.

The search assigns one pair at a time. If a forbidden assignment has all but one of its literals present, its last orientation is forbidden. When both orientations of a pair are forbidden, omission is necessary. Too many such forced omissions close the node. Otherwise the search tries every legal orientation and omission within the budget. Global reflection permits the first occupied pair to use its smaller member. The scored implementation updates restrictions only at incident progressions and closes all 469,587 nodes without a solution.

The second implementation recomputes every constraint from the physical assignments at each node. Splitting the pair {23,68} into an occupied case (up to global reflection) and an omitted case, it independently closes 499,044 and 157,592 nodes. The replay also compares exact solution counts with direct testing of every physical assignment in 72 smaller parameter cases, including prescribed double pairs.

Allowing five omitted pairs also yields no valid coloring, in 2,614,596 nodes. Therefore every progression-free set containing at most one member from each reflection pair has size at most 39. From a set of 41 with exactly k complete pairs, delete one member of each complete pair. The remaining progression-free set contains 41−k points and at most one per pair. Consequently k≥2.

Run `node verify-reflection-pair-lower-bound.mjs`. This numeric certificate concerns an unrestricted geometric feature of a potential solution; the official full bound of 40 still requires its Lean proof.
