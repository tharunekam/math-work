# Matched-pilot profile interpretation

The completed matched diagnostic exited 0 after 647.425 seconds. Its stderr contains `import took 629s`. This directly identifies the dominant stage for this invocation. The final sample at elapsed 630.181 seconds still had no stdout or stderr bytes; the sampler included Lake/shell startup before Lean's import timer began. The 30-second sample cannot tell the exact instant at which the import diagnostic appeared.

## Emission behavior in Lean 4.33.1

* `Lean/Shell.lean:389,405` selects JSON rendering and enables the simple profiler. The two switches control separate facilities. JSON output has no per-command progress record or automatic banner.
* `Lean/Elab/Frontend.lean:338–344` reports diagnostics before waiting for final state. `Lean/Language/Basic.lean:388–393,414–451` traverses snapshots in preorder and emits one JSON line per non-silent diagnostic. Fetching an earlier unfinished snapshot can delay a later diagnostic.
* `Lean/Util/Profile.lean:16–38` defines a default threshold of 100 ms and exclusive timings. An individual profile span is reported when its action returns. Native `time_task.cpp.o` in the pinned compiler constructs and destroys a timer around the operation in `lean_profileit`. There is no periodic partial measurement of a single running import or proof.
* `Lean/Environment.lean:2441` wraps the import and environment finalization in one span. Header processing in `Lean/Language/Lean.lean:488–506` performs that operation outside the per-command isolated output capture, explaining the plain import message on stderr. Command elaboration uses isolated streams and turns captured output into information diagnostics in `Lean/Language/Lean.lean:765–780`. Most individual declaration timings therefore arrived as JSON lines on stdout. The cumulative table goes to stderr at the end in `Lean/Shell.lean:573`.
* Before the receipt, silence alone could not identify the phase, distinguish continuous progress from waiting, or determine memory pressure. A sampled Linux main thread in S state did not measure each task worker's state. The terminal import profile resolves this run specifically.

## Table and certificate costs

Lean queues executable-code processing for ordinary data definitions under `Lean/Elab/PreDefinition/Basic.lean:134,222` and `Lean/CoreM.lean:730–749`. This adds to literal elaboration and kernel checking. The matching pilot is a plain file with no module keyword; `Lean/Compiler/LCNF/Main.lean:169,196–214` describes the LCNF and IR stages. The command specified neither a C nor LLVM artifact, so final C/LLVM emission in `Lean/Shell.lean:560–572` did not run. The observed LCNF and IR totals for all declarations were approximately 1.87 seconds. The 20 witness-table declarations each had observed elaboration spans of 144–358 milliseconds. These observations exclude table code generation as the dominant cost of this run.

| Leaf (15 inputs) | Direct bounded proposition | Explicit Boolean loop |
| --- | ---: | ---: |
| Prime transitions, base 2715 | 1.26 s | 1.46 s |
| Witness rows, base 2929 | 0.834 s | 0.805 s |

All four leaves type-checked with the intended signatures. Direct leaves used propext; Boolean leaves used propext and Quot.sound. The local join proof passed as well. These successful partial checks have no official full-H1 verdict. The 629-second import and remaining 18.425 seconds of wall time pertain to this one diagnostic; load on subsequent runs may differ. The original exit 137 still lacks a direct attribution.
