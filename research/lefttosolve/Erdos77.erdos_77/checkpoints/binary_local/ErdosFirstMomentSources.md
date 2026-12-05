# Erdős's probabilistic lower bound and the canonical sequence

The finite counting theorem is due to Paul Erdős, “Some remarks on the theory of graphs,” Bulletin of the American Mathematical Society 53 (1947), 292–294. The condition $2\binom nk<2^{\binom k2}$ gives a symmetric edge-coloring with no monochromatic $k$-set.

The proof in `yidiq7/ProbMethodCombinatorics`, commit `12a1781f83ae71745f9bf2ca67afb717125508e5`, supplies exactly that coloring through `ProbMethodCombinatorics.exists_coloring_no_isMonochromatic`. Its file `ProbMethodCombinatorics/Ramsey.lean` has SHA256 `1f8a9fc49f7d597c52ecdadfb27a67c4fb822468a71ac851c99b988f33162777`. Its original repository pins Lean 4.33.0 and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`. The verification workflow checks out the exact public file independently and compiles it with the W16 Lean 4.33.1 and Mathlib pins. This repository contains only the adapter, arithmetic specialization, and asymptotic consequence.

Pinned FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` defines the diagonal Ramsey number via copies of complete graphs and contains only the open parent theorem and value stub in Erdős 77. The external project uses its own Ramsey definition. The adapter constructs a SimpleGraph on the same colored vertices and uses the verified finite-subset Ramsey property for the blocker. The intended analytic theorem bounds the liminf of the exact normalized sequence by $\sqrt 2$. This classical lower bound leaves the existence and value of the limit open.

References: https://doi.org/10.1090/S0002-9904-1947-08785-1 and https://github.com/yidiq7/ProbMethodCombinatorics/tree/12a1781f83ae71745f9bf2ca67afb717125508e5.
