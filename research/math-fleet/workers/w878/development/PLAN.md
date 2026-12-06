# Seventy-vertex cage classification

The target is `Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2`. Its 35 points and 35 lines form a bipartite cubic graph with no cycles of lengths four, six or eight. The final witness consists of one of the three registered templates, an optional exchange of the two sides, and explicit permutations of both sides. The classification was proved by P. K. Wong in 1983. The task here is a complete Lean proof for the registered templates. [Published classification](https://doi.org/10.1016/0012-365X(83)90029-8)

- Use the registered degree and common-neighbor hypotheses to prove that each point has six neighbors in the point graph. The six sets of five further points reached through these neighbors are pairwise disjoint. Exactly four of the other 34 points have no common neighbor with the chosen point. This provides a sound constraint during enumeration.
- Reuse and credit the generic tree normalization in @Oceanswave’s H1 proof where its assumptions apply. Count residual degrees for the four points and four lines outside the two rooted trees. [Sibling proof](https://github.com/lefttosolve2/open-math-agents/pull/216508)
- Enumerate the residual incidences with checkable reasons for discarded branches. Every surviving terminal case must carry the registered model index, flip and permutations. Verify the complete branching rule and each terminal witness in Lean.
- Compile the final exact H2 signature against the registered reduction, preserve the raw stock verdict and check prior filings immediately before publication.

The registered target and the generic normalization are known. Exhaustive coverage of the residual search remains open in this worker.
