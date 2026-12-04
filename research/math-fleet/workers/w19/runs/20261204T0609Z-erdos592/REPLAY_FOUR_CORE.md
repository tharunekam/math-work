# Reproduce the four-core theorem

The source commit for the four-core proof is
`4156b6043208ea4f112712411f830956b00e91ef` on
`tharunekam/math-work`. The [source binding](verification/FOUR_CORE_SOURCE_BINDING.json)
lists every locally compiled worker module in this proof's dependency closure,
including its root axiom audit, with the corresponding immutable Git blob ID
and SHA-256. The upstream original full Erdős 592 problem is a different
target and this replay does not certify it.

Use the Lean 4.33.1, Formal Conjectures, and Mathlib revisions listed in
the verifier receipts. An existing runtime directory is expected to contain
`lean-4.33.1-linux` and the prepared `formal-conjectures` checkout. From a
clean checkout of the source commit, set the following shell variables to the
locations available on that computer:

```sh
work_root="$(git rev-parse --show-toplevel)"
run_dir="$work_root/research/math-fleet/workers/w19/runs/20261204T0609Z-erdos592"
proof_sha=4156b6043208ea4f112712411f830956b00e91ef
```

Run under the shared runtime lock. The new output directory must be on a
filesystem with enough room; use the real lock helper and runtime paths
provided by the current environment.

```sh
bash "$lock_helper" shared "$lean_runtime" -- python3 \
  "$run_dir/verification/tools/replay-worker-proof.py" W19FourCoreNegative \
  --sources "$run_dir/lean" --sources "$run_dir/finite-model" \
  --runtime "$lean_runtime" --tree "$work_root" --source-commit "$proof_sha" \
  --tmp /tmp --receipt /tmp/w19-four-core-rebuilt.json
```

The script checks compiler and dependency revisions, resolves worker imports,
copies each source to a fresh private build directory, and builds the modules
in dependency order. It puts no previous worker objects on the search path.
It rejects nonzero exits, source warnings, and audited axioms outside
`propext`, `Classical.choice`, and `Quot.sound`. Passing `--tree` makes it
compare every input file byte for byte with the recorded Git revision. Receipts
contain each command, hash, stdout, stderr, and exit status.
