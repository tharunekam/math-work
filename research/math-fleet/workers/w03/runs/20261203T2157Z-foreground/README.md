# MO474969 foreground checkpoint

**Prepared:** 2026-12-03 22:15:36 UTC. This packet is local and ready for root to preserve on the assigned research branch.

## Exact outcome

**The full mathematical problem and its standalone Lean proof are complete.** The proof covers every natural parameter choice with `2 <= p <= a1` and `a0 <= p - 1`, including composite `p`.

**The proposal is not admitted. The official OMA verdict is null. There is no proposal PR, statement PR, proof PR, or canonical merge.** A passing proposal validator does not change those facts.

The preserved solution is `OMA.solution`. Its standalone receipt checks the exact proposed statement, the unchanged proof importing that statement, and a separate exact type guard. The solution depends only on `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appears in its dependency report. The proposed statement retains the expected placeholder body, so statement compilation and the completed solution are separately identified in the receipt.

## Preserved proof and admission evidence

| Artifact | File in this packet | SHA-256 |
| --- | --- | --- |
| Exact standalone kernel receipt | `proof/KERNEL_RECEIPT.json` | `f5dcde1b62180bc26a9865b45fe9e6cd3858c605b641f29268f530124c8b5248` |
| Complete Lean proof | `proof/proofs/mo-474969.lean` | `ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8` |
| Proposed Lean statement | `proof/statements/mo-474969.lean` | `1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac` |
| Full current-base admission preflight | `admission/PREFLIGHT_RECEIPT.json` | `49701c8557e57060d571573d1c8d30134d466966a45ff3fa318b5b9f58df4cc6` |
| Exact proposal JSON | `admission/mo-474969.json` | `924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9` |

The proof files were recovered from immutable complete packet [816d8f722f5e6c597f2baff932e52a7037374f77](https://github.com/tharunekam/math-work/tree/816d8f722f5e6c597f2baff932e52a7037374f77/research/math-fleet/workers/w03/runs/20261203T1141Z-mo474969) and byte hashes matched the receipt. The later preserved continuation packet remains [2871acf53544b5a8deac1c21bb2a7f594f24d762](https://github.com/tharunekam/math-work/tree/2871acf53544b5a8deac1c21bb2a7f594f24d762/research/math-fleet/workers/w03/runs/20261203T1345Z-ownership-continuation). No proof development or Lean execution was repeated during this checkpoint.

The current-base preflight at **22:07:35 UTC** checked canonical `37eb90517bc40d91aab4112d53f71fa90b2eed4e`. All four exact catalog inputs, including compressed MathOverflow data, lack MO474969. All three exact proposal/statement/proof paths are absent. The proposal schema and author-specific check pass, and the patch adds exactly the intended JSON. Root later observed canonical main `bda041a318987dad01ab7df5277d49e25093ac27`; this packet does not mislabel the earlier checked base as that later head.

## Publication observations

Root's branch-form error occurred at **22:01:24.334 UTC**, not 22:05. A separate capability read at approximately **22:05 UTC** confirmed the official site API is live with receipt intake open. Its accepted paths are Lean-only, so it cannot transport community-proposal JSON.

At 22:10–22:11 UTC, root reconciled the exact fork branch to404 and the all-state upstream PR search to zero results. A base-tree request then returned422 with an incremental-construction recommendation. Root tried the distinct small leaf request: two direct entries, 2,115 bytes, no base tree. It returned an internal error, and the exact expected-leaf read timed out.

**The leaf object's existence is indeterminate. No dependent commit, ref, or PR request followed. Repeated tree calls stopped.** Root also attempted an independent exact-leaf fetch from a new empty bare repository at approximately **22:14 UTC**; it hit a **20-second curl low-speed timeout**. No further mutation followed. The last observed branch absence precedes the leaf attempt; the packet does not invent a later successful readback.

All three complete incremental request files and their preparation receipt are preserved under `publication/incremental-trees/`. Their expected final root is `02c0cfc83cc7a36e863f141f862ec27c2e1b13e2`, matching the independently checked one-file patch. The preparation receipt describes its own earlier preparation state; the later remote attempt is recorded separately in `publication/OBSERVATIONS.json`.

## Next concrete step

Root should preserve this packet on the assigned math-work research branch. The MO474969 publication step remains creation of the exact one-file proposal PR through a working authenticated GitHub route, with exact ref/PR reconciliation first. The new live Lean-submission route does not solve proposal admission.

Once filed, the proposal still needs its qualified independent reviews, no eligible objection, and the minimum 48-hour open interval. Faithful statement admission/review and an official proof check follow. No ready source file, schema pass, standalone Lean receipt, or signed queue receipt substitutes for those stages.

**MO425658 is excluded:** exact open **PR178070** already contains the identical complete counterexample. **MO379101 is also excluded** because full-proof PRs are open. No replacement target is selected by this packet. The next candidate check is a read-only source-faithfulness comparison for admitted **MO506044**; no proof development or outcome is claimed.

## Packet map

- `CHECKPOINT.json`: concise machine-readable status, immutable proof provenance, admission facts, and next step.
- `publication/OBSERVATIONS.json`: root-attributed live transport chronology and indeterminate leaf status.
- `audit/`: exact copies of the publication/API audit, with canonical source blob hashes. Their original sibling-path references refer to the source audit layout; this packet's copies are mapped in `preserved-files.json`.
- `admission/`: canonical validator receipt, exact-path inspection, proposal JSON, and one-file patch.
- `proof/`: original complete proof, proposed statement, and kernel receipt.
- `source/`: fresh primary-source and duplicate-search audit.
- `preserved-files.json`: byte hashes and original source paths for copied artifacts.
- `MANIFEST.json` and `SHA256SUMS`: packet-wide integrity records.

No coordination state or authentication material is included. All actions during assembly were local artifact writes or bounded read-only retrievals.
