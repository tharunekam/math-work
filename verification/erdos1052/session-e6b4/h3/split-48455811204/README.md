# Registered H3: independent setup verification and a provisional adapter patch

**The setup packet passed independent verification. This is not a proof verdict.** [Run 48455811204](https://github.com/tharunekam/math-work/actions/runs/48455811204/job/148843470882) started the stock step at 02:35:18 UTC after the setup upload. This snapshot does not assert a final result.

## Original candidate, checked and preserved

The 16,890,377-byte setup ZIP (artifact 16360316827) has SHA-256 `7743e3333508056373c8ac9806647acdbb7fc2b9bd95ea9a31d64ee00bd1d5c0`, matching GitHub metadata. The independent reader rehashed the actual 127 payload files. This includes the 497,371-byte original candidate, all 16 canonical inputs, the two prime-case inputs and related outputs, the pinned configuration and 81 staged/native records across all nine ancestors. All nine trace payloads have synthetic=false. The two focused prime cases reported only the three permitted axioms. This does not independently replay the Lean kernel or establish the registered theorem.

The proof-only tree, constructed by a separate native Git index from canonical base `679604ac18d66967a381c1e89c5b0d2c67712bf9`, equals `846df36de296f46a9c2b66673709da23f4107d16`. The index calculation in original-tree.json used the blob identity alone. The archive reader separately verified the proof payload. It reconstructed the complete ephemeral Git commit content and obtained the exact reported ID `26f190a3827d7f7e489807e1c7abeb5c316344ce`. Its object content is recorded in setup/receipt.json.

From this directory, use Python 3.11+ with assertions enabled and a fresh output path:

```sh
python3 setup/reassemble.py setup.zip
python3 setup-audit.py setup.zip setup/metadata.json
```

Compare the output to setup/receipt.json. The ZIP is split into 17 ordered Git blobs, each independently bound in setup/parts.json. The reader processes archive members as data without executing or extracting untrusted paths. The setup artifact is not the final stock result. A later checker result requires its own authenticated verdict and job status.

## Provisional changes: temporary review only

The inline initial-state theorem and balance theorem match earlier standalone failed versions after blank lines are removed. See the [ccd4 handoff](https://github.com/tharunekam/math-work/blob/c5f7cb9447816a214b4605bae52967de821ed46c/verification/erdos1052/registered-start/session-ccd4/h3-owner-handoff.json). The standalone balance repair passed [48452142678](https://github.com/tharunekam/math-work/actions/runs/48452142678). Initial-state v2 still failed on a coercion. V3 supplies a separate definitional equality between the stripped monoid-hom application and the nested residual before reassociation; consult [standalone](https://github.com/tharunekam/math-work/actions/runs/48456114392) and [live-state](https://github.com/tharunekam/math-work/actions/runs/48456114381) results before relying on it. These are standalone checks, not a full H3 result.

The patch applies only to a temporary copy of those two proof bodies. Signature bytes, the numeric prefix, mask, cell tables, final OMA.solution and all other bytes are unchanged. The reverse substitution reproduces the original candidate. A native temporary checkout on the same base reproduced the exact SHA-256 `5a0756e999e364534980e1d66aa747ef00af51e20a9c833b3d95a3c5b66e9289`, Git blob `802ad0ee82346ae48a9277b3480d910f3791656b`, size 497,562 bytes and one-file tree `e78736570b84ca98cdbecba74600378250558d46`. Official static lint passed for the exact H3 target. There is no Lean or stock acceptance for this derivative. It has not replaced the registered source or triggered a proof run.

The direct substitution was tested in memory and on a native temporary checkout. The separate derive.py utility reproduces the operation from the two pinned standalone inputs. Use original Registered.lean from research commit 31cb3dfb plus lemmas/WitegRegisteredStart.lean and lemmas/WitegRegisteredBalance.lean at c5f7cb94, and a new output path. The script verifies all Git blob identities, exact old and new bodies, unchanged signatures, reversibility, output hash and size. It does not compile or publish.

## Ownership

Preserve all original mathematical credit, including the forest, certificate, bridge and prime repair authors. The standalone adapter repairs are ccd4's work; e6b4 owns the full numeric gate and this integration review only. The 5849 specialization and direct-row lanes remain separate. No upstream publication, root completion or uniform bound is asserted.
