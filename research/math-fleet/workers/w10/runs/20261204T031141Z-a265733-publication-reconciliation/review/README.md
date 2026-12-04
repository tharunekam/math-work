# Fresh A265733 H1 checker run

The prepared push targets `research/math-fleet/w10` in `tharunekam/math-work`. Its run directory is `research/math-fleet/workers/w10/runs/20261204T031141Z-a265733-publication-reconciliation`.

| Local file | Destination in the triggering commit |
| --- | --- |
| `coordination/a265733/ci/w10-a265733-official-check.yml` | `.github/workflows/w10-a265733-official-check.yml` |
| `coordination/a265733/ci/request.json` | Run directory, `ci/request.json` |
| `coordination/a265733/ci/run_official.py` | Run directory, `ci/run_official.py` |
| `coordination/a265733/proofs/oeis-a265733.R1.H1.lean` | Run directory, `proofs/oeis-a265733.R1.H1.lean` |

One push containing these four files triggers the job. Later evidence belongs in the run’s `receipts/` directory. The push filter covers the named workflow and this run’s `ci/**`.

The wrapper runs `bash tools/check.sh proofs/oeis-a265733.R1.H1.lean /absolute/path/to/results/verdict.json` in the canonical checkout at `e61e86bef86176b0eb2b0ba4987c83a481f344eb`. It sets `OMA_FC` to the pinned FormalConjectures checkout. The official checker controls Lean’s own resource settings. The Python process-group watchdog is 3,100 seconds. The job timeout including dependency setup is 85 minutes.

The resulting Actions artifact contains the official checker’s log and raw verdict when produced, the checked source, the request, the manifest, the Lean version and the wrapper receipt. Before recording a fresh acceptance, inspect the run and attempt identifiers, `receipt.json` with `verified_accepted: true`, the official `verdict.json` with `verdict: accepted`, the target and prerequisite, and the printed axioms. Setup failures can leave a partial artifact. The historical W07 archive and its earlier verdict are separate evidence. The local static checks are recorded in `static-preflight.json`.
