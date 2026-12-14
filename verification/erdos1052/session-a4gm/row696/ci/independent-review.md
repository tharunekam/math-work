# Independent static review of the exact row696 CI gate

Session: `sess-20261214-0603-a4gm`  
Reviewer: `swarm_audit`  
Status: **STATIC REVIEW COMPLETE; NO PROOF ACCEPTANCE**

## Result and limits

The corrected controls at immutable review commit `3ff174ac054085a3d9fbbf368457599b008703cd` have no remaining blocker identified by this static review. This conclusion covers source inspection, exact source-byte bindings, fixed gate inventory, theorem statements, failure handling, and the narrow concurrency repair. The executor was offline: no Python syntax execution, YAML runtime validation, Lean compilation, or kernel replay was performed during this review.

The review branch remains inactive through its branch filter and `launch.json` with `enabled: false`. Activating the workflow must produce actual successful receipts before any row acceptance is claimed. The controls themselves, the native witnesses, and this review are not proof receipts.

## Exact reviewed controls

| File under `verification/erdos1052/session-a4gm/row696/ci/` unless stated otherwise | Bytes | SHA-256 |
| --- | ---: | --- |
| `verify.py` | 28527 | `a98c7ca94b246ece154737d5668c64566d03ba7a09909a712e64e3ba84590df3` |
| `manifest.json` | 17063 | `51ecbdc53e9a6eeba0a52c3569ce25ca281e50f188ee268c7699211e86212e3c` |
| `launch.json` | 316 | `d3c55dd6ec8b18ae71ebc8e79f2882d18eed1f4545c3371d2b3f4c804d4b057e` |
| `SegmentAxioms.lean` | 1742 | `9c13df5c819acc97bb553b97bde4c3709b6b8e110662dcd45be4d4b6b6c0afb6` |
| `.github/workflows/e1052-row696-a4gm.yml` | 5608 | `b1aef45cb7e2540f629fa971612f8d01aaf931eb89583aff4a6e6865348603cc` |
| `README.md` | 2832 | `73078d672e152bfb6f6b020bb4d08f2851bdfcc0be6a7be659f914fd0b3f365f` |

These bytes were read back directly from the immutable Git commit. The workflow's later activation necessarily changes the launch file and event control commit; the active run must retain the reviewed driver, manifest, workflow, proof inputs and gate logic, and its actual control hashes must be checked against this review.

## Source and toolchain binding

The candidate is fixed at `09ccdd3ccdd4555a4adcddbf3d36eba887226d6a`. The original numeric source and original row are fixed at `61fa3e91347285df3e135ed9ecc204f34b9a0f56`. The driver compares all three actual checkout HEADs with the event control commit, candidate pin, and original pin. Every staged source must match its manifest byte count and SHA-256. A missing, symlinked, escaping, or changed source fails the run.

The original `PureNumericDefault` source is pinned to `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`; the original row source is `40b63a7470fd85bb7ff0d77aff11ff8e28c92a5ad5ff60d747f31dd81e5253cf`. The unchanged residual composition, cached adapter and packed worklist hashes also match the previously checked baseline. The complete checkpoint source is pinned to `e0d47fc22fb79e4528d4f545c9d4a445326535f752379a1a82d338e01d87445e`.

The object root must start empty. Imports are restricted to the pinned Lean Init closure and previously staged non-core modules in the fixed inventory. Every non-core module is rebuilt and replayed in this same run. Original source provenance is retained; no cached proof objects are silently adopted.

The Lean 4.33.1 Linux release archive is authenticated against SHA-256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235` before extraction. The driver invokes the release's absolute compiler and checker paths, records both binary hashes, and requires the exact version string with Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The independent environment reviewer found no bootstrap or checkout-schema blocker. The recorded Mathlib and Formal Conjectures revisions are provenance; these modules import Init and this is not an official stock-checker run.

## Complete mathematical coverage

The reviewed `Accepted.lean` has 12,574 UTF-8 bytes and SHA-256 `da07672b38d0a004dfae77c9158a54683442e357ae8c15438f86320238496966`. Independent inspection checks all 33 ordered segment imports, 33 exact edge conversions, and 32 correct cumulative joins. The run keeps the original predicate, base 18593, exponent 53, ordinary mode, cutoff, configuration, price construction and initial cursor. Its final cursor is exactly `([], 0)`.

The partition is 25 segments of 32 actions, one segment of 5, and seven segments of 1: total 812. At 805 actions the packed word is already zero but seven states remain. All seven zero-word actions are retained. The manifest metadata checks both that intermediate state and the final empty/zero state; zero word alone never means acceptance.

The final original-test extraction retains all four original configuration guards and applies the proved packed-to-original bridge. Semantic closure follows through the unchanged `WitegNumericInstructions.single` theorem.

The independent `ExpectedTypes.lean` is exactly 1,915 bytes, SHA-256 `6ce80b6fb2675f3864195ccd569afeee328cc23a35f49f3a5417b2df2b6f1200`. Its three complete statements restate original table index 594/base 18593 with the full unchanged hexadecimal certificate, the literal original numeric Boolean test, and `(WitegForest.searchMode 18593 53 .ordinary).unresolved = 0`. Both literal occurrences were checked against the immutable original row and manifest. The contracts do not use the candidate cell alias in their goal types.

## Required actual gates

| Group | Modules | Strict compiles | Target replays |
| --- | ---: | ---: | ---: |
| Original and generic bridge modules | 8 | 8 | 8 |
| Binding and Checkpoints | 2 | 2 | 2 |
| Seg000 through Seg032 | 33 | 33 | 33 |
| Accepted, ExpectedTypes, SegmentAxioms | 3 | 3 | 3 |
| Total | 46 | 46 | 46 |

The separate exact version check makes 93 required proof-tool gates. Source checkout and toolchain-install commands are recorded separately. The final acceptance condition requires the exact fixed inventory, every module's positive compile and replay flags, exactly 93 distinct expected command labels, successful actual exit codes, final source/object digests, and all 39 named axiom reports. An empty or partial command list cannot satisfy this condition.

Compilation uses one thread, synchronous elaboration, warnings as errors and the fixed 1800 MiB Lean heap limit. Ordinary compiler output and stderr must be empty. Only the two explicit axiom-audit modules may emit their required named reports.

Every native replay invokes `leanchecker --verbose <module>` and requires its actual zero exit, exact target line, empty stderr and unchanged object. This is target-only replay. No successful `--fresh` replay of the complete row closure is claimed.

ExpectedTypes must print exactly these six ordered names:

1. `E1052SessionA4gm.Row696.position`
2. `E1052SessionA4gm.Row696.accepted`
3. `E1052SessionA4gm.Row696.closed`
4. `E1052SessionA4gm.Row696.ExpectedTypes.literal_position`
5. `E1052SessionA4gm.Row696.ExpectedTypes.literal_original_acceptance`
6. `E1052SessionA4gm.Row696.ExpectedTypes.literal_semantic_closure`

SegmentAxioms must additionally print exactly `checked000` through `checked032` in that namespace and order. The parser handles multiline axiom lists, rejects leftover text, wrong order, extra or missing reports and duplicate axioms, and allows only `propext`, `Classical.choice`, and `Quot.sound`. A separate source scan rejects proof-hole, native-decision and custom-axiom tokens outside comments and strings.

## Failure preservation and concurrency repair

Draft `80d3a30a6bdf5e8743ed6bba63edc39837c374ca` had a concrete concurrency defect: a worker could add keys to a command/module receipt dictionary while the other worker serialized it. Both the author and this reviewer found the issue independently. Corrected commit `3ff174ac054085a3d9fbbf368457599b008703cd` puts new command keys and final command/module result mutations under the shared reentrant lock. The mathematical proof inventory, source pins, limits and success conditions are unchanged. This repairs evidence recording without weakening any checker.

Only two independent segment lanes run concurrently; each lane compiles and replays one module sequentially. Every child group is monitored by the same runner with fixed wall-time and RSS limits. A failed or interrupted command, unexpected output, timeout, memory-watchdog event or failed peer lane prevents acceptance. A lane failure sets the shared stop event, and the runner attempts termination of its known child group. Actual exit codes and raw stdout, stderr and RSS streams remain recorded.

Module status is accepted only after both physical compiler and checker commands and their output/hash checks pass. Global row acceptance is assigned only after all fixed gates finish. Any exception resets row acceptance to false and writes failure information. Temporary receipt files are atomically replaced under the shared lock.

The workflow creates a non-accepting placeholder receipt before checkout or bootstrap. Its export and artifact steps run even on failure, preserve partial outcomes, and retain source snapshots, object hashes, raw streams and RSS samples. No prior failed local attempt is overwritten or reclassified. The earlier explicit original kernel-memory error, the later external SIGKILL with unknown cause, and the fresh Binding timeouts remain distinct historical events.

## Scope of this review

This review supports running the concrete corrected CI gate. It does not assert that the candidate compiles or that the row is accepted. A future accepted result requires the authenticated actual run and its complete receipts. No registered H3 proof, full 922-row assembly, original Erdős theorem, official stock verdict, upstream filing or merge is claimed. Ownership of registered assembly and all inherited mathematical/certificate credit remain unchanged.
