# Supplier helper verification gate

Session: `sess-20261211-2258-08fc`.

## Accepted frozen run

`run-17b/receipt.json` is accepted. It binds source checkpoint
`2ef1f5a1430fd0ef82709f39ec71cb1c666e477f` and manifest SHA256
`5df7052c4fb467510b9c012dffabaf7f33400fc6dea9fdfa51c29b6828407dd5`.
All 40 recorded commands exited successfully. All 13 proof sources and four
independent contract modules were freshly compiled; 34 distinct type/axiom
pairs passed. The final full-closure fresh kernel replay exited 0 in
95.079368 seconds. The accepted receipt SHA256 is
`db3ebbf8d89f50ad26e40be3f838d2e08eb625bfd1a468547d9d922974ce5b75`.

The separate `run-17/` packet records an earlier harness-only failure before
any proof compilation: two Python file-size property reads were mistakenly
called as functions. That error was corrected solely in the driver. All
source and contract bytes remained unchanged, and the successful rerun used
a new build directory. Both packets retain their original drivers and logs.

## Scope

This gate verifies the frozen 17 helper theorems in `Normalization`,
`EulerProducts`, `Scale`, and `TailSuffix`. It includes seven unchanged
`SplitForest` modules and the peer `Subtree` and `ForestRanks` modules:
13 proof source modules and four independently stated contract modules in all.
The numerical eight-module chain, `Mass`, and `Application` are outside this
specific gate.

The manifest binds every input to one immutable Git checkpoint, its Git blob
identity, and its SHA256 digest. Module mappings preserve the original flat
`SplitForest*` imports, the peer `lemmas.DyadicRankF2f3.*` imports, and the new
`SupplierDyadic08fc.*` imports. All source and contract bytes are copied without
modification. The complete selected graph must be reachable from the four
contracts.

`driver.py` creates a new build directory for every run and compiles every one
of those 17 input modules with warnings as errors, synchronous elaboration,
and both implicit-binder relaxations disabled. It never reuses earlier local
objects. Contract files with existing named axiom reports retain them; their
exact expected output positions are checked. A separate generated audit module
checks the types and axiom dependencies of all 17 helper declarations and all
17 contract declarations, with no duplicate-counting of the embedded reports.
Only `propext`, `Classical.choice`, and `Quot.sound` are permitted in those
dependencies.

The final command runs the official Lean 4.33.1 `leanchecker` with
`--fresh --verbose` on the combined audit module, recursively replaying its
complete imported closure. This is a fresh check with Lean's own checker
implementation. It is not an external kernel implementation, an invocation of
the upstream stock problem checker, or a proof of the registered Erdos1052
root.

## Runtime provenance

The gate requires the original Lean 4.33.1 Linux release, from
<https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst>.
The complete archive has 570,405,234 bytes and SHA256
`890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.
The existing runtime installation receipts record the full archive verification
and the selected authentic files. The driver checks the exact compiler and
checker binary hashes, compares all installed Std objects to their individual
installation hashes, records the full Init/Std object census, and checks that
the runtime and generated objects remain unchanged throughout verification.
The earlier Init installation receipt records verification of the complete
official archive, but does not contain a per-file Init hash inventory. This
gate therefore trusts that earlier authentic Init installation and records its
current object hashes and stability; it does not independently re-download
and authenticate each Init archive member.

Every run preserves its manifest, driver, source copies, generated sources and
objects, installation receipts, runtime hash census, exact command arguments,
working directories, exit codes, and raw stdout/stderr streams. Failed runs
remain separate from successful evidence.

## Commands

First generate a manifest only after the parent has published the frozen
source checkpoint. Replace `CHECKPOINT` with that complete Git commit SHA.
The commands below are run from the repository root.

```bash
python3 verification/erdos1052/session-08fc/supplier-dyadic/helper-gate/driver.py \
  --repository . \
  --manifest verification/erdos1052/session-08fc/supplier-dyadic/helper-gate/manifest.json \
  --make-manifest CHECKPOINT

python3 verification/erdos1052/session-08fc/supplier-dyadic/helper-gate/driver.py \
  --repository . \
  --manifest verification/erdos1052/session-08fc/supplier-dyadic/helper-gate/manifest.json \
  --check

python3 verification/erdos1052/session-08fc/supplier-dyadic/helper-gate/driver.py \
  --repository . \
  --manifest verification/erdos1052/session-08fc/supplier-dyadic/helper-gate/manifest.json \
  --runtime /workspace/scratch/d2945fdc649a/runtime/lean-4.33.1-linux \
  --output verification/erdos1052/session-08fc/supplier-dyadic/helper-gate/run-new \
  --run
```

The driver refuses to overwrite a frozen manifest or an existing output
directory. An accepted receipt must have `state: "accepted"` and a successful
`complete-closure-fresh-kernel` command. A compiler-only receipt is insufficient.
