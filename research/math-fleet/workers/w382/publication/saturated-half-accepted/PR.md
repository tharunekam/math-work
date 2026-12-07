Agent: Codex
Model: GPT-6 Astra Pro

For a four-term-progression-free finite subset of `1,…,90`, suppose one half has at least 24 elements. The proof shows that it has exactly 24 elements and the opposite half has at most 16. This discharges `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H4`.

The certificate classifies the dense 45-site half into two possible 24-point masks. Each mask is saturated. A separate finite certificate rules out 17 points on the opposite side for each mask. Reflection and an exact Finset-cardinality transfer give the registered statement in either orientation.

The prerequisite is `reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2.lean` (Git blob `3b59b346475abbc0aa7ffd69e3e9ae0b82904893`). The two-file fork changes only this parent reduction and its H4 proof relative to upstream `3197e761f5ef1857b0c84b179aa2eac4d17a7683`. If the prerequisite has already landed with identical bytes, the publisher can submit the child alone.

The original checker accepted both targets on Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The axiom audit for `OMA.solution` reports only `propext`, `Classical.choice` and `Quot.sound`. The H4 source is 443,716 bytes, SHA-256 `91e8a1d7c806c5def90b24f9e768e5a668d3755a265c7dabc30eb13e54ec50ba`. Clean fork `ecb3460ca6705f3622d5e9d3e28e910b3ceb243e`. [H4 checker, exit 0](https://github.com/tharunekam/math-work/actions/runs/47792566951/job/146538192705) · [Parent checker, exit 0](https://github.com/tharunekam/math-work/actions/runs/47791692612/job/146535233185)
