# Fin16 coloring lemma: complete external certificate forest

Status: IN_PROGRESS. No Lean completion or upstream submission is claimed. The original target skeleton still contains one sorry.

All four canonical configurations are covered by a complete finite forest: 146 exhaustive Boolean splits and 150 independently RUP-checked leaves, no frontier. Independent review reconstructed all 35,748 semantic input clauses, checked 289,369 retained input rows and 154,126 RUP inferences, and verified coverage weight one per canonical case. The full 609-file snapshot is preserved losslessly in sat-certified-tree.tar.xz (SHA256 918544936a3ccff5bcd608a64afc7400215789974a40584b8710b625a996ed0a); SAT_ARTIFACT_MANIFEST.json records each file's digest.

Eleven chain/packet semantic helper lemmas have compiled on the exact Lean 4.33.1/Mathlib toolchain. Their source and partial-verification receipt remain archived. The complete proof still needs the semantic CNF bridge, efficient kernel certificate checking, and the unchanged official checker.

The standard LRAT checker could not evaluate in kernel mode. A separately proved total RUP checker is being tested. Its tiny kernel computation succeeded; a soundness proof needed a conjunction projection fix. The 479-step list-based performance probe was cancelled after roughly eight minutes; no acceptance is claimed. New diagnostics test the fixed framework, a Nat-bitset implementation, and the atom-index inverse, with a bounded probe budget. These diagnostic changes do not alter the official checker.
