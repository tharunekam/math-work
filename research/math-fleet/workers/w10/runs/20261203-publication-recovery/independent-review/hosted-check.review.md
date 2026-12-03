# Independent review of the successful hosted check

**Result: pass — one fresh kernel acceptance is verified.** GitHub Actions run `47052755983`, triggered by `f242bdbdac3723b5d9cca11cf1ecc5bda5da9b85`, ran the reviewed, unchanged official checker successfully on the exact recovered Green14 leaf. This establishes one newly checked known substep; it does not establish an upstream merge or a solution of the entire root problem.

| Evidence | Verified value |
| --- | --- |
| Artifact ZIP SHA-256 | `ddf28796d6cc9b85cc5495b269f4b3dd336667607a6915976a60a07843190766` |
| Original verdict SHA-256 | `106344e6f0c10cc40bf14252ea6a9b309d2df17d189b4eca22e072bf3072c901` |
| Original result SHA-256 | `b8a283c3703759c36937a252bd846fb7c12a9881f4a289846db1b0f6f3ff5b5e` |
| Proof SHA-256 | `937326fe7c16afc999a46dd01b35ef33e5c3450a1dec8ac405d1d54113b02551` |
| Proof size | 69,285 bytes |
| Official checker | Exit 0; accepted; 362.483 seconds |
| Cache acquisition | Exit 0; 72.557 seconds |
| Reported axioms | `propext`, `Classical.choice`, `Quot.sound` |

The reviewer independently recomputed the ZIP hash, compared every ZIP entry with its extracted counterpart, and verified the complete forty-file inventory and all thirty-nine checksum entries. The request, driver and workflow match the previously reviewed hashes. All nine archived/canonical source files match the exact reviewed bytes. All eleven consumed checker/policy inputs and all nine dependency revisions agree before and after the run. The original verdict, current lint result and driver result agree on the exact filename-derived target, prerequisite, import and `OMA.solution` declaration. The original verdict contains the official audit marker and the permitted axiom report.

The runtime reports Lean 4.33.1 with full compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and the expected nine packages. The manager actually installed was elan 4.5.0 (`36ddaff58`). Raw artifact bytes were not modified. Complete hashes and identities are in `hosted-check.review.json`.

## Four prerequisite reductions in a proposed five-file batch

The four original reduction receipts remain authentic historical acceptances, and this hosted run confirms that their unchanged sources compile as the leaf's imports in the current pinned environment. **It does not supply four fresh per-reduction official verdicts.**

The official checker builds imported reduction libraries with historical `autoImplicit = true` options. When checking a reduction as a submitted candidate, it uses `autoImplicit = false` and `relaxedAutoImplicit = false`, verifies that reduction's own `main` implication against a root-qualified target, and audits the axioms of that `main` theorem. The leaf's `OMA.solution` axiom audit need not depend on those `main` declarations.

Obtain individual current official verdicts for the four reductions, from the outer R2 parent to the immediate parent of this leaf, before describing all five files as currently checked. The normal `tools/oma.sh submit` path performs a per-file check before queueing; its batch logic permits prerequisites already queued in the same batch. This is a concrete remaining checker distinction, not a request to repeat the successful leaf run.

## Publication interpretation

The original driver result's HTTP 403 blocker wording is preserved. The pinned current `tools/oma.sh` explicitly treats unavailable or non-200 earlier-order lookups as advisory and does not hold files back solely for that reason. Disclose that lookup uncertainty and follow the current publisher workflow. Canonical reconciliation, the clean upstream-based batch, correct fork publication, PR reconciliation after ambiguous responses, and actual merge observation remain separate steps.
