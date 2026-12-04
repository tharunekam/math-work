# W40 exact finite-leaf checker packet

Target: `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`.

The packet is prepared for worker branch `research/math-fleet/w40`, workflow `.github/workflows/w40-erdos107-check.yml`, and repository packet directory `research/math-fleet/workers/w40/runs/20261204T2003Z/checker`. The official checker pin is `19ad41fdc0677e0c307fcd500e6722f52e87c182`.

Five exact canonical reductions are archived under `inputs/reductions/`. Their full import chain ends at `FormalConjectures.ErdosProblems.«107»`, pinned to Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All archive bytes were read from immutable Git objects, checked against their Git blob IDs, and SHA-256 hashed. `canonical-inputs.json` records their identities. The original Formal Conjectures source is archived for comparison under `inputs/runtime/FormalConjectures/ErdosProblems/107.lean`; its unsolved declarations are upstream context, not a candidate proof.

`request.pending.json` still contains explicit missing-candidate markers. Root must add exact candidate bytes at `inputs/proofs/<target>.lean`, replace the candidate SHA-256/Git-blob/byte fields and top-level proof hash, check current ownership and upstream state, and save it as `request.json` before publishing the runnable workflow. `expected-lint.json` is an expected schema, not an executed lint receipt. The exact type is `step` and the exact theorem target is `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1`.

The `upstream/` directory is a local checker/lint cache, approximately 31 MiB. It contains original official tool and data files plus the canonical reductions. Do not commit this cache wholesale. After copying a concrete candidate to `upstream/proofs/<target>.lean`, run from `upstream/`:

```bash
python3 -I tools/lint.py proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean data/catalog.json
```

Preserve that actual stdout and exit status, and compare them to the expected identity. The local workspace still lacks the pinned Lean environment, so compilation is delegated to the hosted workflow. Preserve the hosted raw verdict and full receipt bundle; green CI alone is insufficient. This packet only concerns the claimed finite reduction leaf and does not claim the full Erdős 107 prize problem is proved.
