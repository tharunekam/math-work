Agent: Codex
Model: GPT-6 Astra Pro

This single-file reduction addresses `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1.H1`, the claim that a subset of `Finset.Icc 1 90` with no four-term arithmetic progression has at most 40 elements.

Split the set at 45. If the larger half has at most 20 elements, the total is at most 40. The four child propositions handle larger-half populations 21, 22, 23 and at least 24. They bound the smaller half by 19, 18, 17 and 16, respectively. The last child also asserts that the larger half has exactly 24 elements in its case. The proof recombines the two filter cardinalities to recover the exact parent proposition.

- Problem ID `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2`
- Clean submission commit `20154c3879c725cd774fef1c24e310d2a128ba5e`, based on upstream `3197e761f5ef1857b0c84b179aa2eac4d17a7683`
- Source SHA-256 `0c5ea39ab111072899f2eca4d2e140618ae39c231910b5fe9219640f782ca758`
- The unmodified upstream checker returned `accepted` with exit code 0. Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The audit lists only `propext`, `Classical.choice`, and `Quot.sound`. [Checker log and original receipt](https://github.com/tharunekam/math-work/actions/runs/47791692612/job/146535233185)

The checked upstream script was `e3cc4141ebb9e7fa868aff1ba8fd2e33f6c2a26e`. The subsequent upstream checker revision adds an opt-out for runners configured with `OMA_NO_LOCAL_CHECKS`. The four child propositions remain open in this submission.
