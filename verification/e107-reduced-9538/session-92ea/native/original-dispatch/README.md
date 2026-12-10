# Original dispatch: unconditional projected proofs and arbitrary replay

Session sess-20261210-0026-92ea. These are Lean component proofs for the original split-42 calculation. They are **not** canonical registered child verdicts.

## Main results

1. [CaseZero.lean](CaseZero.lean) proves `OMA.E107CompactProof.original_zero : e107DispatchCase 0` without an equality assumption. The selected database has 9,538 clauses. Session-b95b's symbolic join and array bridge supply its exact equality to the packed list; our original reader theorem supplies the 12 literal reads. Compilation and independent replay succeeded. The final named axiom set is propext and Quot.sound.
2. [OriginalSamples.lean](OriginalSamples.lean) proves the original `e107DispatchCase` for indices 0 and 5 with no remaining premise, and proves `original_of_reader` for any list passing the one-step Boolean test. This includes the unsplit 12-parent trace and both split traces at index 5. The named final theorems use only propext and Quot.sound. It does not assume a different checker's soundness or replace the pivot.
3. [ExactReplayV2.lean](ExactReplayV2.lean) proves `exact_replay_for_all_traces`: for **every** unit list and trace, the original checker on the original selected base equals the functional packed checker. It covers all parent indices, including default reads, and arbitrary many learned steps. The named theorem uses only propext, Classical.choice, and Quot.sound. This is exact Boolean equality. It does not prove that an arbitrary generated trace is accepted, or that reconstruction itself is inexpensive.

The central new identity is:

```lean
theorem exact_replay_for_all_traces (us : List Nat) (ss : List Step) :
    traceChecks (caseDB selectedBase us) ss =
      packedTraceChecks packedClause 9538 us ss
```

The implementation replaces one array push by a reader that returns the newly derived clause exactly at the previous array size and preserves every other lookup. Induction lifts the read equality through replay. The final database size and test index are transported by the concrete packed-list equality. All original resolution, pivot, weakening, hints, and reconstruction definitions are preserved.

## Reproducible evidence

[53-module receipt](receipt.json): 106 successful commands. All 52 prerequisite source SHA256s matched the other author's [independent hosted equality run](https://github.com/tharunekam/math-work/actions/runs/48456904206), event 40d62eaa823f573b47028aa8ae50d8261146883c. The shared source set is under `verification/e107-reduced-9538/session-b95b/numeric/canonical-chunks-proposal/separate/`. It contains that worker's ChunkCore, Block0–48, Symbolic and Bridge. Credit for those proofs, the packed clauses and their decoder stays with the original worker. We reran every prerequisite before consuming the equality. Shared core declarations are checked against the verified conditional module by [the pinned extractor](../reader-packed/extract_reader.py), avoiding duplicate private types.

[Samples receipt](OriginalSamples.json) and [arbitrary replay receipt](ExactReplayV2.json) bind that same 53-module graph, the additional sources, all objects, exact binary identities, full compiler/independent-replay outputs and every named axiom report. The version is 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

| Module | Compiler seconds | Kernel seconds | Compiler peak RSS KiB |
| --- | ---: | ---: | ---: |
| CaseZero | 8.666 | 0.703 | 659416 |
| OriginalSamples | 13.741 | 7.447 | 1149696 |
| ExactReplayV2 | 8.261 | 1.004 | 658880 |

Times are per module, excluding prerequisites. The 53-module rebuild took a summed 169.949 seconds across separate processes and peaked at 1,096,572 KiB in any single command. In contrast the unmodified direct case-zero decision exhausted kernel memory at 6,145,340 KiB. This comparison establishes feasibility of the proved decomposition for the measured inputs, not a speed or memory guarantee for any other case.

[Hosted conditional reader check](https://github.com/tharunekam/math-work/actions/runs/48457502971/job/148849221051) independently passed all 16 named gates on source 7163f7a8920a5f981131aa25d553a4afa773b901a6e6ced841402f1568e9085f. Its [logged event](hosted-reader-event.json) remains conditional on the list equality. It is not substituted for the assembled local receipts above.

## Rebuild

From a clean checkout with the pinned official 4.33.1 release at RUNTIME, first run:

```sh
python3 join_reader.py --repo REPO --runtime RUNTIME --out FRESH
```

The driver verifies pinned inputs and recompiles the 52 dependencies and extracted CaseZero. Use [check_extension.py](check_extension.py) for each additional module, passing the checked-in source and the ordered exact names and source digest in its JSON receipt. Example in Python, from this directory:

```python
import json, subprocess, sys
from pathlib import Path
for name in ["OriginalSamples", "ExactReplayV2"]:
    record = json.loads(Path(name + ".json").read_text())
    subprocess.run([sys.executable, "check_extension.py", "--runtime", "RUNTIME",
                    "--root", "FRESH", "--source", name + ".lean",
                    "--source-sha", record["source_sha256"],
                    "--names", *record["axioms"]], check=True)
```

Then use `check_finite.py --root FRESH --runtime RUNTIME --profile ../../repair-v2/trace-profile.json` to measure the other compact/split cases. It generates separate single-index proof files, logs each compiler and kernel command, and records accepted and failed indices separately. Only entries with both gates and the named axiom audit count. The original 847 reconstruction cases are a separate unresolved workload.
