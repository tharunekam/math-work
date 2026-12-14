# Exact original row 841 — proved

Session: `sess-20261214-0600-9a73`.

Status: `PROVED` and `COMPLETED_RELEASED` for `h3_row841_segmented_completion_9a73`. This is the original packet841, `.sixHoles`, base10321, table index32. Its exact original position, packed Boolean acceptance and search-closure theorems are proved with no added hypotheses, placeholders, or custom axioms. Registered H3 assembly remains a separate scope.

## Checked proof

Import `lemmas.E1052Session9a73.Row841.Final`. Use `E1052Session9a73.Row841.position`, `.accepted`, and `.closed`; the final theorem has type `(searchMode 10321 53 .sixHoles).unresolved = 0`. The original hexadecimal-literal position and acceptance types are separately compiled and replayed in `FinalAudit.lean`. See [the integration handoff](../row841-integration-handoff.md) for the exact literal rewrites and complete24-module production closure. The two audit modules bring the checked closure to26 modules.

The proof transports the unchanged original residual computation through120 exact frontier transitions, consuming3837 actions. The certificate encodes3833 explicit base9 digits; the final4 zero-code actions are included. It establishes both an empty final frontier and zero remaining code, then applies the original `test_of_residual` and `single` theorems. Checkpoints preserve all pending right siblings and their original order/depth.

## Verification

[Full run49235246875](https://github.com/tharunekam/math-work/actions/runs/49235246875), job151468441588, attempt1, checked immutable source commit `5ff89a09e05b3a7130d4c9562bd5d4485df0fa12` and completed on2026-12-14 at07:40UTC. All54 commands passed: installation/version plus26 strict source compiler and native checker pairs. Every custom module was newly compiled from its frozen source bytes and replayed by a separate `leanchecker -v <module>` process. This is per-module native replay, not a new `--fresh` transitive checker invocation.

Compiler: Lean4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; official release archive SHA256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`. The proof uses only Lean Init dependencies, so Mathlib is not loaded in this row gate. The exact strict compiler flags and commands are recorded in `hosted-gate/full-evidence/commands.json`. The source scan rejects proof placeholders, custom axioms and unsafe evaluation constructs. All254 unique named axiom reports use only the standard permitted `propext`, `Classical.choice`, and `Quot.sound` axioms;14 final reports are repeated consistently in the literal audit.

The authentic final receipt has SHA256 `30c45385603bd6216b1aa9645ddb213a329c48c4fd60f7ff4b735e0e083ffd84`, status `ROW841_ACCEPTED`, and `original_row_841_proved=true`. All149 critical export files and their raw command streams are committed under `hosted-gate/full-evidence/`. The full artifact16726858531 is8057996 bytes, SHA256 `fa50c35d8e1facf8fb06a80fa5122a98c4b1ce131e00024804f66bd9dcd8b9a9`. Root and an independent reviewer downloaded and verified its456 indexed files, including the native sources/objects and authenticated nested pilot artifact. The independent review is under `hosted-gate/runs/49235246875/independent-review.json`.

All commands stayed within the unchanged3500MiB/300-second/one-thread policy. Maximum recorded sampled-or-wait4 RSS was1362538496 bytes; the slowest command took32.542219 seconds. Raw resource samples and complete objects are preserved in the workflow artifact.

## Ownership and next work

Row841 needs no further proof search. Assembly owner `b3e8` can integrate the verified exports using the handoff; no assembly file or peer proof was modified by this session. Whole registered H3, stock upstream verification, publication and leaderboard credit are not asserted here. This session next owns only the separate row692 proof scope. The earlier killed local060 experiments remain documented as historical failures; successful full hosted checking supersedes them for acceptance and does not rewrite their receipts.
