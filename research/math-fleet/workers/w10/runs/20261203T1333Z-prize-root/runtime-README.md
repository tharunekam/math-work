# Private Lean runtime

Only this session owns `formal`, generated modules, logs, and checker receipts.
The compiler and dependency caches from the existing fleet runtime are mounted
read-only when commands execute. The runner holds a private exclusive lock and
the source cache's shared lock for the full child process lifetime.

## Setup and checks

Run `python3 runtime/setup.py` from the session root. It prepares a clean private
Formal Conjectures checkout and records actual source, dependency, and compiler
pins in `setup-receipt.json`. It does not compile a problem or alter shared files.
Re-run it once the session's `upstream` checker checkout is fully prepared to
record the checker pin and tool hashes.

The runner preserves the caller's working directory:

```sh
runtime/run lean --version
runtime/lean Candidate.lean
runtime/run python3 runtime/prepare-target.py proofs/EXACT_TARGET.lean
```

For official checking, place the candidate at its exact path in `upstream`, then
run from that checkout:

```sh
../runtime/run python3 -I tools/lint.py proofs/EXACT_TARGET.lean data/catalog.json
../runtime/run bash tools/check.sh proofs/EXACT_TARGET.lean ../runtime/receipts/verdict.json
sha256sum proofs/EXACT_TARGET.lean
```

Each official checker invocation may edit this runtime's FC lakefile and generated
modules. Do not run two commands against this runtime concurrently. A busy lock
returns exit 75 after 30 seconds; keep other sessions' files unchanged.

`prepare-target.py` restores only missing, official prerequisite files from the
checker's HEAD and rejects mismatched existing files. The official helper's
default HEAD^1 behavior is intended for CI merge commits and is not used here.

The setup/version receipt is not proof acceptance. Save the exact checked Lean
file, its SHA-256, genuine official verdict, checker pin, source-faithfulness
review, and actual upstream publication evidence separately.
