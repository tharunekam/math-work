# Independent check of the A242879 H1 proof in PR 186884

This checkout binds AlexZander-666’s submitted proof at detached commit `f82de0cdeadff3745ab750c400192dcad3193eb4`. Its seven-file PR is broader than this one-file check. The selected path is `proofs/oeis-a242879.R1.H1.lean`, whose SHA-256 is `b049f8f3c6750883adb4b5b022f0c53688ea442303a7f6f64ad9e6d6ac22d153`.

## Reproducing the check

From this directory, `bash launch.sh preflight` verifies the frozen input manifest and exits before running the checker. When the coordinator authorizes exclusive use of the worker runtime, `bash launch.sh run` invokes the exact commit’s stock `tools/check.sh` under the runtime lock. The launcher takes one run per tag to keep an earlier verdict intact. The checker stages the imported module, builds its dependencies, and compiles the submission with its original limits of 60, 1200, and 1800 seconds. The stock checker appends `example : _root_.OMA.R_oeis_a242879_R1.H1 := _root_.OMA.solution` and audits the theorem’s reported axioms.

The launcher remounts the checker, data, sources, Git metadata, Lean distribution and Mathlib packages read-only. Worker-local build and scratch directories supply mutable state. Source snapshots taken before and after checking must both match the 105 entries in `inputs.json`, derived from this head's tree. The manifest includes all 80 tools, all 22 data files, the target proof, the canonical reduction and its underlying statement. The two imported module names each have a single match in the full head tree. Dependency pins and cached module identities appear in `runtime.json`.

A run writes `checkout/foreign-check-v1-run.json`, `checkout/foreign-check-v1-verdict.json`, separate Bash trace, timing, progress and before/after input manifests. Read the exit codes, stock verdict, refusal/acceptance reason, and two manifest hashes together. Public CI, PR disposition and the other six PR files are outside the scope of this independent run.

The sparse checkout uses local Git object alternates. An unselected historical issue-template blob and the parent commit object are absent. The head commit's own raw header records the parent hash, and every selected input, tracked mode, and physical source path was verified against the authentic head and tree.
