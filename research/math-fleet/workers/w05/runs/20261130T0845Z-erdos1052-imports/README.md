# Erdős 1052 exact reference check

The workflow prepares the ten reduction modules imported by this H2 certificate, then runs the reference snapshot’s unchanged checker on the 433,304-byte candidate. It reads three checkouts of `tharunekam/open-math-agents` with an authenticated read-only token.

| Checkout | Revision | Input |
|---|---|---|
| Support | Triggering commit on `research/math-fleet/w05` | Workflow, runner and input manifest |
| Reference | `7063d4ba1a1921940fc6edf4ea5ff3d2503629d2` | Ten reductions, four catalog data files, `tools/check.sh` and `tools/lint.py` |
| Proof source | `029cea07ef54ee57d186218c9d3fa8e6bcee3062` | `ExactTarget.lean` and the pinned runtime bootstrap |

`PINS.json` records every selected source’s Git blob, SHA-256 and byte count. It also binds the original statement in `FormalConjectures/ErdosProblems/1052.lean`, the Lean toolchain, both Lake configuration files and the Mathlib revision. The candidate SHA-256 is `f69d741959ba4cb9386af0314f1d31f924ff803773443a79f3c00b0115e7812b`. The only external source dependencies are the pinned formal-conjectures, Mathlib and Lean runtime used by the existing bootstrap.

The runner stages a copy at its canonical `proofs/<target>.lean` path and checks that lint identifies the expected statement, import and `OMA.solution`. It compiles the ten sources on a dedicated hosted runtime with a 7,200-second standalone preparation limit. It then invokes `bash tools/check.sh` without changes. The checker enforces its own 1,200-second import-build limit and 1,800-second submission limit. A 3,300-second outer watchdog covers that complete invocation. The environment requests `LEAN_NUM_THREADS=1` during preparation and `2` during checking. The runner records those requests and leaves the checker’s Lean command line intact.

The artifact `erdos1052-w05-exact-reference-check` contains the command and resource record, checkout outcomes, compiler version, logs, all ten compiled module identities after successful preparation, and the raw checker verdict when produced. Acceptance requires the exact theorem and statement, an accepted official verdict, and a named `OMA.solution` axiom report within `propext`, `Classical.choice` and `Quot.sound`. The receipt identifies the input as a staged reference check and records `candidate_head: null`. Publication and a clean proof-branch head check are separate operations.

The workflow belongs at `.github/workflows/erdos1052-w05-imports.yml`. The runner, manifest and this file belong under `research/math-fleet/workers/w05/runs/20261130T0845Z-erdos1052-imports/`. Only a push changing the new workflow or that directory on the named worker branch starts the job.
