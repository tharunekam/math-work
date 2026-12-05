# Limiting normalized deficit for the registered family

For each fixed r ≥ 2, let d(k,r) be the unique limiting density of the registered extremal counts. Then (k−1)^(r−1)·(1−d(k,r)) converges as k tends to infinity. The limit equals its infimum over k ≥ r, and lies between (r−1)! and (r−1)^(r−1). Sidorenko describes this limit with a factor of r! in his normalization in [On Turán numbers of the complete 4-graphs](https://arxiv.org/abs/2009.12955).

LargeCliqueLimit.lean compiles with actual exit zero on Lean 4.33.1. The source and OLean hash, actual checker command and transitive axiom sets for all four public declarations appear in verification/large-clique-limit-kernel.json. The audit reads the axiom entries recorded by Lean in the compiled OLean. The separate ordinary #print import attempt was interrupted by host memory pressure. The result supplies asymptotic structure in k and leaves the actual coefficient and the requested explicit d(k,r) unresolved.
