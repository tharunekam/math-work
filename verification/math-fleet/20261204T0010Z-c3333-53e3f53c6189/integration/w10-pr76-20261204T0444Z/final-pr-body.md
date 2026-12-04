## Purpose

Preserve the C3333 verification work, completed checks and exact unsuccessful attempts on the assigned `research/math-fleet/w10` branch. This is a completed archival integration: accepted results and unresolved research obligations are recorded at their actual scope.

## Actual results

| Check | Observed result | Evidence |
| --- | --- | --- |
| Original conditional Lean helpers | Passed ten modules and 69 permitted-axiom reports | [Run 47249685853](https://github.com/tharunekam/math-work/actions/runs/47249685853) |
| Signed gate substitution and assembly | Passed all five modules and 54 reports, including eleven new declarations | [Run 47267141299](https://github.com/tharunekam/math-work/actions/runs/47267141299) |
| Latest twelve-module bridge request | Failed: eleven modules and 165 reports passed; Pattern was killed after 53.251 seconds with a cgroup OOM event | [Run 47266297729](https://github.com/tharunekam/math-work/actions/runs/47266297729) |
| External finite certificate | False-proof control rejected; raw and compact certificates accepted by pinned, unmodified drat-trim | [Run 47235994808](https://github.com/tharunekam/math-work/actions/runs/47235994808) |

The exact finite CNF, compact proof, receipts, full artifacts, compilation ledgers, source and output hashes, and independent reviews are retained. Earlier failures remain failures. The signed-gate repair changes one evaluator qualification; the Pattern kernel-mode attempt did not resolve its memory failure.

Final archive head `78caca9d8175a7ef1a77671e955fd5b896033c2e` adds the complete signed success and V5 failure records under `results/signed-gates-v2/` and `results/bridges-v5/`. All forty new files, including both complete artifact ZIPs, were read back with exact Git blobs, modes and sizes. Their parent files are unchanged.

## Original full-proof publication evidence

- MO503885 evidence [PR60](https://github.com/tharunekam/math-work/pull/60) actually merged into w09 at `7c42c0913ca78b04d020d7a176093deb2da0ab22`; all thirteen expected files were verified.
- The genuine existing [MO341854 official run 47236905932](https://github.com/tharunekam/math-work/actions/runs/47236905932) accepted the current submitted proof with the unmodified checker at `f821b6aec5d23c700cd82c18e23908f4a8f1167e`. The recovered complete artifact and independent binding review are archived at `316b0d89ac39a0b7a407dbeb7db817fe90de7593`.
- The separate thirteen-input comparison at `45583739b5a48476aafa12295eb4ffdca4394523` is recorded as object equivalence, not a new execution.
- Existing canonical [PR177886](https://github.com/lefttosolve2/open-math-agents/pull/177886) and [PR179759](https://github.com/lefttosolve2/open-math-agents/pull/179759) were again observed open and unmerged at 04:42 UTC, with unchanged proof heads. Their existing publisher owner and reconciliation records remain in place. They already use the requested `[batch]` fork-to-canonical-main route.

## Integration verification and remaining scope

The fresh normal-merge preview has parents `fe19703ed613a699fefc3b9e9c136b94198b3527` and the exact archive head above. It preserves all **2,526 existing worker blobs**, with no alterations or deletions, and adds **1,363 owned blobs**. Every owned source-head blob matches the preview.

Changes are confined to `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/` and four dedicated `c3333-` workflows. Those workflows trigger only on the verification branch. No STATE, CONTROL or target lease change is part of this integration.

A214294 remains open. Pattern's complete 24-theorem module is unaccepted; a separate bounded prefix diagnostic is being prepared to localize its memory failure. Full physical interpretation of the exact strengthened CNF, the complete kernel-certificate connection, weighted-network/auxiliary construction obligations, and the other 39 budget orbits remain. No A214294 official acceptance or publisher-ready handoff is asserted.

Use a normal merge guarded by the exact head SHA, then verify the actual merge parents, preservation of the actual first-parent tree, and all owned archive blobs.
