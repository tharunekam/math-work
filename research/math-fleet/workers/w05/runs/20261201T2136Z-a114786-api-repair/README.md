# A114786 H1: repair the pinned primality API

The previous draft imported `Mathlib.Tactic.Primality.Lucas`, which is absent from the pinned Mathlib tree. This candidate instead imports the existing `Mathlib.NumberTheory.LucasPrimality` and proves a list-factorization bridge to its actual `lucas_primality` theorem.

All 278 original factor/parameter records, 1,013 factor dependencies, and 97 original witness rows are retained. The factor-prime proof blocks and the index/table tail remain byte-identical. Modular powers use the proof-producing `reduce_mod_char` tactic, with no native decision axiom.

Independent ordinary, exact-source, API and arithmetic review passed. Lean compilation and the original official checker have not yet run on these corrected bytes; this is a research candidate, not an acceptance.

- Source SHA256: cec0af8c473ffe697cdfeccd921b21c0efd764752a5f3aade107a8512573534a
- Source bytes: 191671
- Source Git blob: 18b4df4d6db0a3e415bb411df234f23d0d44d838
- Original source commit: 0be8ca2faff4f46b928a797150bbb21b6b3512d3
- Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474
- Formal conjectures: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
- Lean: leanprover/lean4:v4.33.1
- Exact scope: H1, indices 4 through 100. H2, the unbounded parent, and least-prefix minimality remain unresolved.
