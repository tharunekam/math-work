# Fifteen-theorem compiler milestone

Session: `sess-20261211-2258-08fc`.

The immutable `run-15/receipt.json` records six successful synchronous strict
Lean compilations: Normalization (seven public theorems), EulerProducts (five),
Scale (three), and their three explicit contract files (fifteen expected types).
Its SHA256 is
`b4f4109a3fed25a401e7898427e090d520ca89f3e11af0d264c27b60f2d194a1`.

The parent Git checkpoint is
`28c7a512241e0f628c386dd5c2646475792dd827`. These newly written source files are
bound by their previously frozen SHA256 values and computed Git blob IDs;
their inclusion in that parent checkpoint is not asserted.

## What was checked

The driver compared all six new source files with the exact previously frozen
hashes. It compared each of the seven unchanged forest prerequisite files with
the current Git checkpoint, working tree, previous source stage, and pinned
prerequisite receipt. Every source comparison passed. The seven prerequisite
object hashes also matched their original recorded compiler outputs.

All six new compilations used Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with `-j1`,
`-DElab.async=false`, `-DwarningAsError=true`, `-DautoImplicit=false`, and
`-DrelaxedAutoImplicit=false`. The binary hash, exact command arrays, working
directories, selected environment override, elapsed times, exit codes, source
copies, and all source/object hashes are in the receipt. Every stdout/stderr
stream is preserved verbatim under `run-15/logs/`.

All three proof sources produced empty stdout and stderr. The Normalization
and Scale contracts produced exactly their twenty expected named axiom
information messages, using subsets of `propext`, `Classical.choice`, and
`Quot.sound`. The five EulerProducts type contracts compiled silently; their
named axiom audit remains for the full gate. Every contract stderr was empty.

## Explicit limits

`kernel_pending` is **true**. This milestone reused the source-bound original
prerequisite objects and performed compiler checks only. It is not the fresh
full-closure rebuild or independent `leanchecker` replay. No canonical
free-component construction, registered root proof, official stock verdict,
upstream submission, or leaderboard credit is asserted. The complete forest
mass/application modules and the concurrently owned TailSuffix module are
outside this particular frozen checkpoint.

The actual compiled objects remain in the scratch build directory named in the
receipt. Their hashes are preserved here; binary objects are not added to Git.
The subsequent full gate must build fresh objects from the exact committed
source checkpoint and verify all named expected types and axioms independently.

## Reproduction

`driver.py` accepts explicit repository, prior prerequisite stage, prior receipt,
Lean binary, new build directory, and new evidence directory arguments. It
rejects existing build/evidence directories to preserve earlier receipts. The
original invocation is recorded in `run-15/receipt.json`; a fresh run uses:

```sh
python3 driver.py \
  --repository /path/to/math-work \
  --dependencies /path/to/prior-project \
  --prior-receipt /path/to/prior-receipt.json \
  --lean /path/to/lean-4.33.1-linux/bin/lean \
  --build-dir /path/to/new-build \
  --output /path/to/new-evidence
```

The prior source/object pins are explicit in the driver. If prerequisite objects
are unavailable, first reproduce their exact original source-bound compilation
or use the subsequent full gate; do not substitute unbound cached objects.

Original mathematics and source interfaces retain W154 and all inherited forest
contributor attribution. This session adds the scoped normalization, Euler-product
expansion, scaling proofs, and their verification evidence.
