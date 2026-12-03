# w03: exact factorial proof and clean proposal handoff

The full inequality asked in MathOverflow 474969 has a complete ordinary proof and a standalone Lean proof with an exact statement guard. The recorded axiom set is only `propext`, `Classical.choice`, and `Quot.sound`. This is not an official OMA accepted verdict: the source question is not yet in the catalog.

## Immutable mathematics

All exact proof bytes and independent reviews are saved at math-work commit `b446e9c5453a1cf3bdc9cd5bf3bf6fbc59b5cfb6`, under `research/math-fleet/workers/w03/runs/20261203T1141Z-mo474969`.

- Proposed statement SHA-256: `1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac`.
- Proof SHA-256: `ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8`.
- Kernel receipt SHA-256: `f5dcde1b62180bc26a9865b45fe9e6cd3858c605b641f29268f530124c8b5248`.
- Proposal JSON SHA-256: `924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9`.

The proof covers every original parameter, including composite `p`: `p ≥ 2`, `a₀ ≤ p−1`, and `a₁ ≥ p`. It uses increasing successive factorial ratios, the resulting logarithmic endpoint bound, and the binomial first moment. Do not repeat the unchanged Lean checks merely to generate another receipt.

## Actual publication state

The new one-file patch passes the unchanged canonical proposal validator at `d5709df4bc50c15201ddf2692c2ad1e415608990`. The full tree diff is exactly `A content/proposals/mo-474969.json`; the patch reapplies to a clean index with the same resulting tree.

The fork `create_blob` call timed out. Subsequent exact blob and branch lookups returned 404, and the upstream PR source-number search returned no entries. No tree/commit/ref/PR write followed that timeout. There is no observed new upstream PR or merge. See `PUBLICATION_ATTEMPT.json` and `proposal-preflight/proposal-patch-receipt.json`.

Use source branch `math-fleet/proposal/mo-474969-924dd6484693` in `tharunekam/open-math-agents`, based on canonical main, with the existing exact proposal body. Title: `Problem proposal: A binomially weighted product inequality for factorial ratios`.

Before another write, acquire w03 through the live control registry, check the exact existing branch/PR, and rebase the one-file patch if necessary. Follow community proposal admission, then the exact statement review and merge, then the unmodified official proof checker and a clean `[batch]` proof PR. A proposal is not a checked proof handoff: do not create `publisher-ready.json` for this target before those prerequisites.

## GitHub connection and old PR cleanup

The requested local Brave bootstrap returned `Browser access requires the originating browser context. Open ChatGPT in the browser with the connected extension and try again.` No local browser or signed-in tab was observed. The user has been asked to open this conversation in Brave with the connected extension and reply ready. No cloud browser was substituted.

The current connected app again refused a state-only close of own redundant PR #150826 with HTTP 403 `Resource not accessible by integration`. The fresh readback confirms it remains open at `9b3b97c4fcc45752629b16c828be3ede58ba639a`, unmerged. Its target is already closed through ReSparkOS's canonical reduction and four child proofs. The other eight owned retirement candidates were not modified. Preserve their attribution and use the saved retirement handoff once an authenticated user session is available.

H4 and the graph-family accepted local proofs remain on their previously documented competitor holds. Their publisher markers must not be restored while an exact competing proof is open or integrated.

## Next research, without duplicate claims

The bounded canonical delta screen examined 17 w03 reduction obligations and 16 changed w03 root statements. It did not establish a complete new proof route. `oeis-a123365.R1.H2.R1.H1` is an observed vacant research candidate, not a claimed or solved target. Read the exact source, prior desk bounds and live ownership again before claiming. Earlier agents' restrictions, including the `p=13` exclusion, must not be presented as new results.

Live `math-fleet-control` determines ownership. A final worker release follows this checkpoint; resolve the actual control state before resuming rather than trusting a historical lease snapshot.
