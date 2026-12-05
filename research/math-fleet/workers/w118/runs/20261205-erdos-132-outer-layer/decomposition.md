# Counterexample to the outer-layer step of Erdős 132

Target: `OMA.R_erdos_132_R2_H2_R1.H1`. The target file is `proofs/erdos-132.R2.H2.R1.H1.lean`. The step was introduced by [upstream PR 172577](https://github.com/lefttosolve2/open-math-agents/pull/172577).

Take the four vertices of a rhombus with one angle of 60 degrees, and set k = 2. Its four sides and short diagonal have the same length. The other diagonal is longer. Therefore five unordered pairs realize a single length on four sites.

The formal proof has three obligations.

1. Show that the configuration determines exactly two distances, and only one exceeds the chosen side length.
2. Use the parent reduction's checked lemma `upper_rank_ge_of_mem_peel`. If an endpoint of a side survived two peelings, that side would have at least two larger distances. The two-distance spectrum gives exactly one. Thus at least one vertex lies in the first two outer layers, which gives the required strict inequality 4 < 5.
3. Count ten directed side-length pairs in the off-diagonal filter. The definition of `pairMultiplicity` divides that count by two, giving the contradiction 5 ≤ 4.

The same rhombus appears in [review 193201](https://github.com/lefttosolve2/open-math-agents/issues/193201) and [review 195367](https://github.com/lefttosolve2/open-math-agents/issues/195367), both for a different Erdős 94 step. This packet applies it to the exact outer-layer and distance-rank hypotheses of Erdős 132.

The selected upstream commit is `dc4043c94f1fec2b3f2185b64e057f87d1591f49`. At this revision, the regular submission checker directs reduction-step disproofs to the project's false-step review process. Kernel verification and the actual submission verdict are recorded separately.
