# Adjacency matrix edits in clique-capped hosts

Fix a finite host with N vertices and at most k vertices of either monochromatic clique. Let t>0, C≥max(k+1,2t), and 2^d>k². Write B=(2t·C^(2t))^d. Suppose a matrix over a field has rank less than t. Form the undirected error graph D by joining distinct vertices if either oriented matrix entry disagrees with the host adjacency indicator. The finite target is

    N² ≤ (B−1)(2|E(D)|+N).

Every error-free subset of size B would contain the induced matching template on 2t vertices by the finite universality theorem. Its t-by-t cross-matrix is the identity. A rank-<t matrix cannot contain that minor. Turán's independence bound applied to D gives the displayed inequality. The source handles arbitrary undirected graphs covering those discrepancies, including both orientations of an asymmetric field-valued matrix.

A second theorem selects multiple pairwise disjoint identity blocks before seeing the approximate matrix. At least t−r rows of each block must contain a discrepancy when the proposed rank is r. The finite coordinate scale is given explicitly by the hypotheses of robust_rank_blocks.

For orientation, setting C near k, d near 2 log₂ k, and t near √k gives log₂ B=O(√k (log k)²). At first-moment order N≥2^floor((k−2)/2), this is o(log N), so the finite bound yields N^{2−o(1)} discrepancies against ranks below √k. This asymptotic deduction is an explanatory consequence. The Lean sources state the finite inequalities.

Robust rank of Ramsey graphs has prior literature. Kwan, Sah, Sauermann and Sawhney, *Anticoncentration in Ramsey graphs and a proof of the Erdős–McKay conjecture*, Section 10, proves real Frobenius-norm results for fixed block ranks. Prömel–Rödl's induced universality result is stronger asymptotically than the elementary finite universality estimate used here. This packet records explicit finite constants, their any-field identity-minor proof and planned formal verification. It does not claim to compute the Erdős 77 limit.

[Published robust rank results](https://doi.org/10.1017/fmp.2023.17)

Both new Lean sources are awaiting their first strict native replay. The copy of RamseyDefectTuran.lean is the original W840 blob 4c9904e3821fc659ed7a492bd67c43321454d870; its proof of independence_edge_bound is used unchanged.
