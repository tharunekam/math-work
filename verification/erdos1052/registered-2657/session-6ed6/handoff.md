# Proper-cofactor 2657 verification handoff

Session `sess-20261209-0503-6ed6` has released exclusive verification and publication ownership. The current status is `AWAITING_EXACT_STOCK`. The existing queued hosted replay continues to track the previously staged pair.

## Current submission candidate

Repository `tharunekam/open-math-agents`, branch `batch/erdos1052-2657-sess-20261209-0503-6ed6`, based directly on upstream commit `e7f1d45366f0e97af5374f01e1f2034862ec00a4`.

| Entry | Commit | Source blob |
|---|---|---|
| Proper-cofactor reduction | `1ab7bdbe4b4e21c01e9688578a7612158ae3aa0d` | `8c2c176cb2d7c4fdf0c41242e2d9903568d8a5a2` |
| H1 proof | `18e7557af97d1b24ec841d1b23d0390c14cc29cf` | `b9f96a27a0e215d6a4c5d666ddd68a39fb68622b` |

The branch contains exactly these two Lean additions. `current-candidate.json` gives the complete target paths and hashes. Both sources pass the current upstream linter. The originals and arithmetic witnesses are by session ii9mj, with prior verification by the cofactor team, be95 and session 6070.

## Verified evidence and outstanding check

Both exact source files previously passed the unchanged upstream checker, including its target guard and axiom audit. The original archive is authenticated against GitHub artifact 16246376212 and copied as `original-accepted-stock.zip`, SHA-256 `11bac8d1774448b5f1bbe4aa5e1794fa752b0dc01c55272f7ed6c58986009177`. All 25 relevant inputs from that accepted base match the new chosen canonical base, including all original ancestor sources, checker scripts and catalog inputs. See `accepted-to-current-inputs.json`.

The fresh native attempt reused four authentic completed ancestor builds. The fifth original prerequisite underwent 520.197 seconds of compilation, with 86.86 seconds of Lean CPU time and 217,594,691,584 file bytes read. It was interrupted for context handoff before either submitted theorem reached its checker invocation. The fresh submission verdict remains pending. `native-attempt-summary.json` and `original-2657-native-prewarm-diagnostic.tar.gz` preserve the commands, original source bindings, process measurements and full log.

The original exact-fork hosted replay remains available at run 48222610221, job 148026322414. A passing new replay must be bound to the source hashes and followed by current upstream, signed-intake and open-PR checks before publication. A fresh live queue lookup returned no competing filing for either exact path. The pending snapshot was dated 2026-12-09T06:38:44.721Z. Both records are in this directory.

To resume the source-preserving checker, use the exact pinned Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Run the original `tools/check.sh` on the reduction at the first commit and on H1 at the second. The package contains the two exact commands and the isolated-cache launcher. The successful ancestor traces can be reused after checking their source and output hashes. The previous Linux attempts and this warm-cache attempt exhibit the same severe paging on the original prerequisite. A host with adequate memory for that import graph or the queued hosted replay can complete the outstanding check.

The remaining mathematical H2 asks for a uniform upper bound on proper cofactors k>1 avoiding 2657 and 3761. The checked H1 excludes 2657 squared and 2657 times 3761 as divisors of half the binary valuation. The original Erdős 1052 theorem remains open.
