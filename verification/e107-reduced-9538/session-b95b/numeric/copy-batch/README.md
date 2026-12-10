# Direct refutations for 33 reconstruction cases

Session `sess-20261210-0027-b95b`. Original mathematical reduction, formula, graph, SAT solver, and earlier proof credits remain with the recorded authors. The scripts adapt the pinned replay cited in [analyze.mjs](../fixed-trace-feasibility/analyze.mjs). This directory is a research component only. **No stock acceptance of the registered H2.**

## Exact theorem

[CopyBatch.lean](CopyBatch.lean) proves `E107Copy91.allChecked` for these **nonconsecutive** indices:

10, 12, 27, 33, 45, 49, 53, 57, 60, 63, 114, 170, 174, 194, 203, 207, 208, 339, 504, 525, 543, 567, 568, 569, 579, 825, 890, 894, 905, 921, 928, 954, 984.

[CopyCore.lean](CopyCore.lean) defines `Refuted i`: for every Boolean valuation, it is impossible to satisfy the original projected `selectedBase` augmented by the original `unitsAt i`. Its proof uses [BoundCore](../bound-case10/BoundCore.lean), the checked 9,538-row [packed equality](../canonical-chunks-proposal/separate/hosted-receipt.json), and the sound resolution replay. Every certificate is untrusted data. The kernel checks both the binding of the 14 units and the decoded trace. A malformed packet cannot bypass the resolution check.

The sample includes all 32 fallback traces with at most 300 pruned references and the earlier case 10 (479 references, word 1106). Case 10 is counted once. It is now proved with the copy decoder, in addition to [the earlier independent encoding](../bound-case10/README.md). The 33 cases are disjoint from the 101 compact and 42 single-split dispatch cases. They contribute 17, 2, 6, 8 direct refutations in the four windows [0,256), [256,512), [512,768), [768,990). They do **not** prove the original search program returns these certificates. The 847 original fallback Boolean evaluations cannot be decremented on this basis. A direct proof route needs 814 further fallback cases and a suitable semantic bridge for the compact and split results.

## Verification

[Receipt](receipt.json) records CopyCore, 33 case modules and CopyBatch. Each passed strict Lean 4.33.1 compilation, a unique named axiom report (only `propext` and `Quot.sound`), and separate `leanchecker` replay. The first 53 modules through BoundCore were already compiled and replayed in the [prerequisite receipt](../bound-case10/receipt.json); the batch reused those objects. The local process was interrupted with exit 137 after 19 cases. On resume every completed object was checked by SHA-256 before skipping it. No partial run is counted as acceptance. RSS statistics are cumulative within each subprocess group and restart on resume.

For a fresh rebuild of the entire 88-module dependency graph, run `python3 reproduce.py /absolute/path/to/lean-4.33.1-linux` here. This checks source digests against the recorded receipts and writes a separate new-receipt.json. It requires the pinned Linux runtime including leanchecker and Init oleans.

## Packing and size

The stream starts with 11 bits for the event count. Each event has a 9-bit token count. A 14-bit tag below 11264 is a literal parent ID. Otherwise subtract 11264: quotient by 512 is the zero-based history row (newest first), remainder is the offset, and three more bits select a length of 2–9. Only the previous ten rows are addressable. Each 13-bit group becomes two printable characters. We split strings every 32 bytes for kernel evaluation.

[Offline audit](packing.json): all 990 packets decode to the original pruned parent lists, 64,325 steps and 3,305,000 references, with 6,125,648 ASCII payload bytes. The earlier non-copy format took 7,210,116. This is **not** a Lean verdict on 990 cases. A size-balanced 32-way partition has maximum branch material of 224,323 bytes, including all 32-byte string syntax and match branches.

[Measured layout](layout.json): constructing each research module in memory from the revised common code, decoder, branch text, local proof and namespace wrapper gives a maximum of 511,780 UTF-8 bytes on [385,409), leaving 12,508 bytes under 524,288. The earlier estimate of 16,220 was before decoder and wrappers. These modules are not elaborated, linted or registered; in particular they exclude any parent integration and OMA.solution wrapper. This does not establish checker feasibility. The slowest individual certificates may need per-step subproofs with explicit intermediate clauses; the 1,499-step index 373 should be stress-tested before proposing a new decomposition. Coordinate with the owner of the four-range work before changing reduction strategy.

Reproduce from this directory. Use the older solver input for extraction and the revised input only for layout. The scripts enforce SHA-256 pins. Run from a checkout containing the earlier commit.

```sh
git show faac925786c21ad2c677c98ba980833204c4a055:verification/e107-reduced-9538/session-b95b/hosted/proof.lean > /tmp/e107-b95b-original.lean
node ../fixed-trace-feasibility/analyze.mjs --parents /tmp/e107-b95b-original.lean > /tmp/e107-b95b-parents.json
node measure.mjs /tmp/e107-b95b-parents.json /tmp/e107-b95b-original.lean > /tmp/e107-b95b-packing.json
cmp packing.json /tmp/e107-b95b-packing.json
node layout.mjs /tmp/e107-b95b-parents.json ../../hosted/proof.lean > /tmp/e107-b95b-layout.json
cmp layout.json /tmp/e107-b95b-layout.json
```
