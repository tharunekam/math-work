# Complete positive-density kernel verification

[Successful run 47277324819](https://github.com/tharunekam/math-work/actions/runs/47277324819), job 144854143091, compiled source commit `4b90452ca3da6f12dc4b660da07393cc4907947c` (tree `5534916b1d295347689f96963fc7efe3ed8cf1b8`).

All 36 modules and the final audit exited 0 with zero errors. All 147 declaration reports passed the axiom allowlist. Both unconditional density theorems use exactly `propext`, `Classical.choice`, and `Quot.sound`. The literal full source-faithful conclusion is:

```lean
∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d)
```

The original artifact 15814077237 is preserved as `artifact.zip`: 107,400 bytes, SHA-256 `385b9882cac9d5a8cacd26082db88bedfeec0b36b913a19c80ed5f3805467952`. Every one of its 160 members is preserved byte for byte under `raw/`. The independently reproduced receipt has SHA-256 `c14b3cbbe62a967d34ca5e688af3c2b3de16c624e32e88d9f6bb44ce5c80cc72`.

- `artifact-manifest.json` inventories every original member.
- `source-git-binding.json` matches all 36 source modules, four checker files and the workflow to the exact published Git tree.
- `job.log` is the actual decoded hosted-job log.
- `independent-full-density-review.json` reconstructs the original statement, dependency and audit bindings, checks every exit and transitive axiom report, and records both unconditional roots.
- `receipt-replay-and-warnings.json` records byte-identical receipt reproduction and all 27 linter/deprecation warnings.

The independently reviewed verifier is [../verify-density-artifact.py](../verify-density-artifact.py); it reads this archived ZIP and the earlier median manifest without executing Lean sources. It can be invoked from the repository root as follows:

```sh
python3 cleanup/issue84-divisor-density-proof-review/verification/verify-density-artifact.py \
  cleanup/issue84-divisor-density-proof-review/verification/run-47277324819 \
  4b90452ca3da6f12dc4b660da07393cc4907947c 144854143091
```

This is a complete **unregistered research kernel check**. Official catalogue checking, statement registration, community eligibility and canonical acceptance remain separate and are not asserted. The exact positive lower bound certified here is 1/40320. See [the proof and source review](../../density/README.md) for the original question, earlier attribution and the distinction from the existing even-gap root.

