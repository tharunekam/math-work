# Exact original row696 CI gate

Prepared by sess-20261214-0603-a4gm while the local executor was offline.
The output-contract review revision is eb5c4209d99bccb6721f470ebafa2d0209355b57.
The complete gate subsequently passed in run49234332540/job151465468235 at
controls7abd5f501931eede65cc762793fdd7e5a9e49f9b. All93 required gates exited0,
all42 named reports passed, and the original row is PROVED/RELEASED.
The actual receipt and all raw exports are under `runs/49234332540/`,
published at3c3650f73dfcfc92977bc7b1300c92d7cd8adf3b; independent reconciliation
is at2d4e2d9942ac0f6a935c2e4e399ecd8385843a6a. Receipt SHA-256:
fc5b3261abbd7d2690a78bf6a18b6d15ffdf84844276629698128e6217bdd08f.
The original failed run is preserved unchanged.

The manifest pins immutable candidate 09ccdd3ccdd4555a4adcddbf3d36eba887226d6a,
original 61fa3e91347285df3e135ed9ecc204f34b9a0f56, every Lean source SHA-256,
the complete 34 cursor witnesses, metadata, original certificate and prior local
runner provenance. The runner adapts the prior check_modules.py strict compile
and target-only replay checks, with fixed coverage, atomic receipts and
child-group cleanup added.

## Exact scope and gates

The inventory is 8 common modules, Binding and Checkpoints, 33 edge modules,
Accepted, independent literal ExpectedTypes and an explicit SegmentAxioms
module: 46 strict compiles and 46 target-only native replays. The exact Lean
version check makes 93 required proof-tool gates. ExpectedTypes must emit six
specified axiom reports; SegmentAxioms must emit 33 specified edge reports.
The unchanged inherited PackedWorklist module also emits three named reports;
the gate requires those exact names, for 42 total reports. All reports permit
only propext, Classical.choice and Quot.sound.

Run 49233087245 stopped after PackedWorklist compiled successfully because the
initial harness expected empty output. That failed run is preserved unchanged.
This revision accepts only its three exact ordered standard-axiom reports; no
proof source, compiler/kernel gate, resource bound or source pin is changed.

The original certificate consumes 805 packed instructions plus seven actions
with an already zero word, for 812 actions. Seg000..024 each use 32 fuel,
Seg025 uses 5, Seg026..032 each use 1. Every cursor field is checked. The unchanged
original table position, original numeric Boolean and semantic closure are
restated literally by ExpectedTypes; a packed-only result cannot pass them.

Common modules run sequentially. Two independent segment lanes then run,
each with one compiler or checker child at a time. Final assembly and contracts
run sequentially after both lanes succeed. Each command has a 300 second limit,
Lean heap 1800 MiB and process-group RSS 2200 MiB with 50 ms polling. The driver
has a 2400 second deadline and the single Actions job has a 45 minute limit.
A failure stops both lanes and preserves actual exit codes, source/object hashes,
commands, stdout, stderr and RSS samples. Receipt acceptance remains false until
all gates finish. Always-export and artifact-upload steps preserve partial or
failed runs.

The official Lean 4.33.1 release archive is authenticated by SHA-256 before use.
Only its actual absolute compiler/checker binaries and a fresh isolated object
root are used. These modules import Init; no Mathlib cache is required. Canonical
formal-conjectures and Mathlib revisions are recorded without pretending this
row-only run executes the official stock checker or proves the registered H3.
Target-only replay does not use --fresh; every non-core import is separately
rebuilt and replayed in the same run. These controls are not themselves
a successful Lean receipt. Local syntax/runtime tests were unavailable offline.
