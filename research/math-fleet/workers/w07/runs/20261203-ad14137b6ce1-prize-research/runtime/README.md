# Private Lean runtime

The session owns this runtime and `../upstream`. The pinned Lean compiler and
dependency cache are shared read-only through `run`; the wrapper holds an
exclusive private lock and a shared cache lock for the full child lifetime.
Use only this wrapper when compiling against the shared cache.

## Commands

Run `python3 runtime/setup.py` from the session root to verify the runtime pins
and refresh `setup-receipt.json`. It does not verify a mathematical proof.

Explore an independent Lean file:

```sh
runtime/lean /absolute/path/Candidate.lean
```

Restore the exact target's official prerequisites from the private checker's
HEAD, without overwriting locally changed prerequisites:

```sh
runtime/run python3 runtime/prepare-target.py proofs/EXACT_TARGET.lean
```

Place the candidate in `upstream/proofs/EXACT_TARGET.lean`, then run from
`upstream`:

```sh
../runtime/run python3 -I tools/lint.py proofs/EXACT_TARGET.lean data/catalog.json
../runtime/run bash tools/check.sh proofs/EXACT_TARGET.lean ../runtime/receipts/verdict.json
sha256sum proofs/EXACT_TARGET.lean
```

The official checker may edit the private FC lakefile and stage prerequisite
libraries. Do not point `OMA_FC` at another session's project. Do not run multiple
commands against this runtime concurrently; lock contention returns exit 75.

`receipts/mathlib-import-smoke.json` records only an `import Mathlib` check, when
present. A proof needs its own accepted official checker verdict, exact candidate
hash, source-faithfulness review, and separate canonical publication evidence.
