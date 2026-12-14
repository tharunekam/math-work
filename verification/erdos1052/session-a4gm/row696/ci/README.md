# Exact original row696 CI gate

Prepared by sess-20261214-0603-a4gm while the local executor was offline.
The review branch is inactive: its name does not match the workflow push branch,
and launch.json has enabled=false. Root activates only after independent review.

The manifest pins immutable candidate 09ccdd3ccdd4555a4adcddbf3d36eba887226d6a,
original 61fa3e91347285df3e135ed9ecc204f34b9a0f56, every Lean source SHA-256,
the complete34 cursor witnesses, metadata, original certificate and prior local
runner provenance. The runner adapts the prior check_modules.py strict compile
and target-only replay checks, with fixed coverage, atomic receipts and
child-group cleanup added.

## Exact scope and gates

The inventory is8 common modules, Binding and Checkpoints,33 edge modules,
Accepted, independent literal ExpectedTypes and an explicit SegmentAxioms
module:46 strict compiles and46 target-only native replays. The exact Lean
version check makes93 required proof-tool gates. ExpectedTypes must emit six
specified axiom reports; SegmentAxioms must emit33 specified edge reports.
All reports permit only propext, Classical.choice and Quot.sound.

The original certificate consumes805 packed instructions plus seven actions
with an already zero word, for812 actions. Seg000..024 each use32 fuel,
Seg025 uses5, Seg026..032 each use1. Every cursor field is checked. The unchanged
original table position, original numeric Boolean and semantic closure are
restated literally by ExpectedTypes; a packed-only result cannot pass them.

Common modules run sequentially. Two independent segment lanes then run,
each with one compiler or checker child at a time. Final assembly and contracts
run sequentially after both lanes succeed. Each command has a300second limit,
Lean heap1800MiB and process-group RSS2200MiB with50ms polling. The driver has
a2400second deadline and the single Actions job has a45minute limit. A failure
stops both lanes and preserves actual exit codes, source/object hashes, commands,
stdout, stderr and RSS samples. Receipt acceptance remains false until all gates
finish. Always-export and artifact-upload steps preserve partial or failed runs.

The official Lean4.33.1 release archive is authenticated by SHA-256 before use.
Only its actual absolute compiler/checker binaries and a fresh isolated object
root are used. These modules import Init; no Mathlib cache is required. Canonical
formal-conjectures and Mathlib revisions are recorded without pretending this
row-only run executes the official stock checker or proves the registered H3.
Target-only replay does not use --fresh; every non-core import is separately
rebuilt and replayed in the same run. These prepared controls are not themselves
a successful Lean receipt. Local syntax/runtime tests were unavailable offline.
