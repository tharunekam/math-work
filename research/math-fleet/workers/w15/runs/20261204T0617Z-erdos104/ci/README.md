# W15 research-helper verification

This workflow verifies the manifest-listed research source files on `research/math-fleet/w15`. It does not run the official Left to Solve target checker, establish the full Erdős 104 theorem, or submit anything upstream. The `Erdos104.lean` skeleton is excluded from the trigger, sparse checkout, manifest, and runner.

## Inputs and runtime

`manifest.json` binds the exact UTF-8 source bytes and the complete theorem inventory of DirectionBudget, CountsFromDirections, PairSumRigidity, PinAnnuli, PinWindowCounting, DenseDirectionObstruction, PinAssociator, StructuredFamilies, SeparatedPins, DensityPreservingBins, ColoredPins, SinglePin, PinCircleInjective, CoverageCounterexample, and PinConcentration. Integration bundles repeat frozen helper declarations; the manifest inventories every public theorem occurrence. Newly drafted sources remain pending until their exact hashes pass. The first nine files already passed in hosted run 47286869389; its complete evidence is archived in receipts/. After a deliberate helper edit, review the change and run:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 research/math-fleet/workers/w15/runs/20261204T0617Z-erdos104/ci/refresh_manifest.py
```

Pass `--check` to check without writing. The generator refuses unexpected theorem inventory changes. A changed theorem list requires a deliberate review of `DECLARATIONS` in `verify.py`.

The runtime pins are Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean `4.33.1`, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The archived installer is copied unchanged from `cleanup/mo387302-checker-refresh-20261204/inputs/runtime/elan-init.sh` and checked against SHA-256 `a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53` before execution. Checkout and upload action commits match the existing MO387302/A354457 verification templates.

## Checks and evidence

The single job checks the exact event commit, source hashes, runtime files, compiler commit, and dependency commits. It obtains the pinned Mathlib cache and checks helpers serially with `lake env lean -j1 --stdin --json -DautoImplicit=false -DwarningAsError=true`. The original helper bytes are preserved; the checked stdin adds a fresh marker and root-qualified axiom reports. Reports must appear at the exact appended source positions, and every theorem may depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Each command writes its complete stdout and stderr to the artifact together with argv, cwd, exit status, duration, and relevant runtime variables. A timed-out subprocess is terminated as a process group, including a forced group kill if graceful termination does not finish. A helper failure does not prevent checks of the remaining helpers. Runtime failures are recorded for every blocked helper. The final job status is computed after diagnostics are gathered.

The artifact also includes exact source snapshots, augmented audit inputs, the manifest, pinned package metadata, per-helper JSON receipts, a summary, workflow step outcomes, and SHA256SUMS. Upload runs even if verification fails.

## Access and execution

The workflow has only `contents: read`, disables stored checkout credentials, references no custom secrets, and contains no repository mutations or publication actions. Only pushes to the exact worker branch that touch the listed source files, this CI directory, or this workflow can trigger it. There is no scheduled or dispatch trigger. Concurrency is serial, and no running verification is canceled by a newer push.

The root reviewed this package and the new Lean JSON parser passed a native smoke check before its first push. Creating the workflow is a request for hosted verification; only an observed Actions result establishes that a hosted run actually executed.

Focused local checks of the audit parser and timeout diagnostics:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 research/math-fleet/workers/w15/runs/20261204T0617Z-erdos104/ci/test_verify.py
```

## Archiving an observed run

After downloading the Actions ZIP through the connector, run `archive_run.py` with the immutable run ID, commit, actual conclusion and API-supplied ZIP SHA-256. It rechecks every internal checksum, event identity, exact source/audit input, and captured axiom report before emitting per-source receipts. It does not invoke Lean or replace the official full-target checker. The source ZIP remains archived for reproducibility.
