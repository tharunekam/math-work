# Building the finite helper modules

These modules are development results, not a completed Erdős 77 submission. The exact compiler, upstream, Formal Conjectures, and Mathlib revisions are recorded in `CONTINUATION.md` and each successful receipt. The worker toolchain configuration records the original host paths; reconstruct or locate the same pinned environment if those paths no longer exist.

## Import structure

`Support.lean` is a standalone integration of the exact finite Ramsey specification, cloning, deletion, common-neighborhood, and coupled-moment components. It declares those components directly. Do not import standalone `RamseyBounds` or `ThresholdCloning` into the same consumer as `Support`, since they declare the same names from different modules.

For the combined research stack, use these module names and source files:

| Module name | Source | Local helper dependency |
| --- | --- | --- |
| `Support` | `Support.lean` | None |
| `CriticalCoverIntegrated` | `CriticalCoverIntegrated.lean` | `Support` |
| `RamseyCertificate` | `RamseyCertificate.Checkpoint1.lean` | `Support` |
| `MixedPins` | `MixedPins.Checkpoint3.lean` | `Support` |
| `MixedMoments` | `MixedMoments.Checkpoint1.lean` | `MixedPins` |
| `ExtensionPatterns` | `ExtensionPatterns.lean` | `Support` |
| `PatternCover` | `PatternCover.lean` | None |
| `SaturationCensus` | `SaturationCensus.lean` | `ExtensionPatterns`, `PatternCover` |

`CriticalCoverIntegrated` preserves the complete proof body from `CriticalCover.Checkpoint1`; only the local imports change. It permits later consumers to combine critical-graph coverage with mixed-pin results without duplicate declarations. The original standalone checkpoint remains independently valid.

MixedMoments, ExtensionPatterns, and PatternCover now have fresh successful receipts. The SaturationCensus integration gate passed as well; its receipt records both exact dependencies. Consult current STATE before using a later artifact. A clean development diagnostic log alone is not a final verification receipt.

## Rebuild procedure

Use a private build directory. Copy each selected frozen source into that directory under its module name, for example copy `MixedPins.Checkpoint2.lean` to `MixedPins.lean`. Keep the frozen source bytes unchanged. Prepend the build directory to the exact dependency `LEAN_PATH` from the pinned environment.

Compile dependencies before consumers, from inside the private build directory, using the actual Lean executable recorded in the environment:

```sh
lean -j1 -DwarningAsError=true --json -o Support.olean Support.lean
lean -j1 -DwarningAsError=true --json -o CriticalCoverIntegrated.olean CriticalCoverIntegrated.lean
lean -j1 -DwarningAsError=true --json -o RamseyCertificate.olean RamseyCertificate.lean
lean -j1 -DwarningAsError=true --json -o MixedPins.olean MixedPins.lean
lean -j1 -DwarningAsError=true --json -o MixedMoments.olean MixedMoments.lean
lean -j1 -DwarningAsError=true --json -o ExtensionPatterns.olean ExtensionPatterns.lean
lean -j1 -DwarningAsError=true --json -o PatternCover.olean PatternCover.lean
lean -j1 -DwarningAsError=true --json -o SaturationCensus.olean SaturationCensus.lean
```

Use the pinned compiler path explicitly if `lean` on PATH is not that compiler. Preserve the complete stdout, stderr, command, working directory, source hashes, dependency source/olean hashes, actual repository revisions, and exit code. Each source contains axiom audits. Successful current artifacts use only `propext`, `Classical.choice`, and `Quot.sound`.

`check_helper.py --search-path /absolute/private/build SOURCE.lean` captures a development check against previously built dependencies. It verifies the configured repository pins, records the actual Lean version, checks the source did not change during compilation, and rejects warnings, errors, or nonstandard audited axioms. It terminates its own process group on timeout so a failed check does not leave a hidden Lean process. Its optional `--output /absolute/private/build/Module.olean` also exports an importable module, compiling from the source directory to preserve the module name. It does not replace the unchanged official upstream checker.

Cold imports on the original shared host sometimes took over ten minutes under memory pressure, whereas warm edits took about a second. Serialize fresh module checks when memory is constrained; keep independent proof development and written mathematical review progressing. Do not label a still-running or timed-out fresh check as accepted.
