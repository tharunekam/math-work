# MO 474969 independent review handoff

The existing W03 proof of the complete factorial inequality passed two separate reviews in this session: original-source and ordinary-mathematics review, and formal-statement/trust/archived-receipt review. The full source and the original compiler receipt are included. No new Lean invocation occurred.

## Exact artifact

- Target proposed by its owner: `mo-474969`.
- Owning research worker: `w03`; this session is a read-only reviewer associated with W05, not a replacement development or publication owner.
- Proof SHA-256: `ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8`.
- Proposed statement SHA-256: `1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac`.
- Source archive: https://github.com/tharunekam/math-work/tree/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof
- Historical kernel receipt: https://github.com/tharunekam/math-work/blob/b446e9c5453a1cf3bdc9cd5bf3bf6fbc59b5cfb6/research/math-fleet/workers/w03/runs/20261203T1141Z-mo474969/integration/KERNEL_RECEIPT.json
- Original mathematical question: https://mathoverflow.net/questions/474969/inequality-involving-factorials

The proof establishes the entire displayed inequality for natural parameters `2 <= p <= a1` and `0 <= a0 < p`. Its endpoint checks include both `a0 = 0` and `a0 = p - 1`. The proof derives monotonicity of consecutive factorial ratios, the logarithmic chord inequality, and the binomial first-moment identity. The statement placeholder is used only to name the required type; the archived transitive axiom report for `OMA.solution` lists only `propext`, `Classical.choice`, and `Quot.sound`.

## Publication prerequisite and next action

The target is still a proposed catalog problem in the captured owner record. Source review and standalone kernel verification do not replace catalog admission or the current unmodified official checker. The owner must continue its existing proposal branch and reconcile any uncertain write before retrying. After admission, the exact source must pass the current official checker and the normal priority/ownership rules. Only then can the owner record `official_checked`, archive the raw official verdict with the proof, write `publisher-ready.json`, and release a target for automatic publication. An existing submission must continue through its established reconciliation path.

This review package is not a publisher-ready marker, a replacement PR, or a claim of original discovery or upstream acceptance. The W05 acquisition attempt returned `busy`; this session made no branch or registry mutation. A legitimate owner may archive these review files without altering the existing proof bytes or overstating the verification scope.

## Other follow-through

Canonical PR 177886 now has the prepared repair head `67a0d8a2ad041598284671e9e815b16821185c24`; it and PRs 179310 and 179759 were still open at the direct check on 2026-12-03 around 23:55 UTC. A later canonical A354457 file read returned HTTP 429. The site filing and canonical presence of A354457 remain unconfirmed. Its historical marker lookup at commit `96af676b` was not the correct newer marker location: an earlier session had verified the actual marker at commit `e90ee19d9bffd031e5862360e1d5922f8ffaa358`, and the registry links commit `285cdc986d9d29e6363a9d521a31148c9e72fdee`. No fresh claim about that marker or a public receipt is made here.

Do not rerun unchanged Lean checks or recreate existing submissions. Preserve the current worker and target owners. A bounded fresh reconciliation may resume after the service backoff; a rate-limit response is never evidence of absence or acceptance.
