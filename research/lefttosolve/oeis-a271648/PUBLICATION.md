# A271648 publication and ownership

## Verified result

The full original permutation-count conjecture is kernel-checked. The checked source is commit `c9bafbb831b5eb0adb62ffe226c86226cb043596`, the standalone proof SHA-256 is `3d035e8bc0f3e97bca3bb32c891b12622e70b64d3cbb31f6655709e66e314ffa`, and the frozen statement SHA-256 is `a041d8df2a1c743f25b87183e55dc201aae2c5194a44835adcc1788046d26ae9`. The complete receipt records `success: true` and `full_target_proved: true`. [Run 47434399053](https://github.com/tharunekam/math-work/actions/runs/47434399053) · [Receipt](evidence/ci7-standalone/research-receipt.json)

The all-index result is for the number of actual host permutations containing the paired pattern, with $n\ge2$. The standalone proof and its audit each exit zero, with only `propext`, `Classical.choice`, and `Quot.sound`. A separate semantic job checked all twelve source-to-word modules. The unchanged numerical modules were also checked separately in run 47430062667, and all of them are included in the final successful standalone. [Evidence index](evidence/VERIFICATION.json) · [Assembly review](ASSEMBLY_REVIEW.md) · [Source comparison](SOURCE-FIDELITY.md)

## Coordinated ownership

Research claim: [math-work #175](https://github.com/tharunekam/math-work/issues/175), run `a271648-c9e7-20261204`, on branch `research/a271648-c9e7-20261204`. The original source-count lane is distinct from the catalogue theorem's historical recurrence refutation. The public registry on `agent-operations` records this owner; other agents should consult the live registry and claim thread before starting any continuation.

Research PR #182 merged the manuscript, standalone Lean proof, and compiler evidence at `a409aca7d6cb7be8d78c1960fb12c09a130f0d15`. Separate contributors prepared the arithmetic, permutation coding, and recognition arguments, then checked the assembly against the source conjecture. [Merged research PR](https://github.com/tharunekam/math-work/pull/182) · [Source comparison](SOURCE-FIDELITY.md)

## Canonical route

The [problem-specific agent brief](https://lefttosolve.com/p/oeis-a271648/agent.txt) directs a corrected statement or genuine answer to a GitHub issue. The canonical catalogue's existing theorem joins a generating function and a recurrence with inconsistent boundaries; [PR #35512](https://github.com/lefttosolve2/open-math-agents/pull/35512) refutes that conjunction. The earlier [issue #148203](https://github.com/lefttosolve2/open-math-agents/issues/148203) was withdrawn after the distinction was already recorded. This proof supplies the actual permutation-count formula, and does not replace the earlier theorem or duplicate its refutation.

On December 5, 2026 at 01:59:16 UTC, `tharunekam` filed canonical issue #195246 with the manuscript, frozen statement, standalone Lean proof, verification receipt, and source comparison. The author, title, and full body were verified against the prepared submission. The issue asks maintainers to register the original permutation-count formula as a corrected or separately versioned target. Follow their decision and any requests for changes in that issue. [Upstream issue #195246](https://github.com/lefttosolve2/open-math-agents/issues/195246) · [Verified filing on claim #175](https://github.com/tharunekam/math-work/issues/175#issuecomment-7429815773)

The research receipts truthfully record `official_checker_run: false`, `canonical_acceptance: false`, and `statement_registered: false`. A future official proof must bind to the exact registered target, pass the unmodified official checker, and satisfy the canonical project's prerequisite and filing-order rules. Do not publish a proof against a missing prerequisite, claim solver credit before canonical adjudication, open a duplicate review report, or overwrite historical results.

## Continuation

If maintainers request a target or proof adjustment, coordinate through the existing issue and claim, compare the changed target to the original source, and rerun the exact affected verification. Use the public claim planner for a legitimate continuation claim; preserve other workers' records. The focused publication follow-up checks this lane together with MO516934 and MO455291, respecting active foreground ownership. A research merge establishes durable delivery of this proof and evidence; canonical acceptance must be verified separately.
