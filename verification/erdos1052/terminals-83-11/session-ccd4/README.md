# Erdős 1052 registered terminal proofs for 83 and 11

Session `sess-20261210-0109-ccd4` is recovering the two exact a091 proofs and d425's successful named-fork verification. The proof files remain byte-for-byte unchanged. Original arithmetic comes from OjusSinghal and lettucrisp, as documented in the independent source review.

`request.json` binds a fresh two-commit submission branch based on canonical main `72e388a5c56bdbe581eaa1f0def4b9f5aadcd356`. `check-clean-fork.sh` runs the unchanged current checker, including its statement guard, for both files on their respective clean commits. It checks all 15 registered ancestor blobs and all trusted checker inputs. `audit-historical.py` authenticates the exact prior accepted artifact by its recorded digest and verifies the archived sources and raw verdicts. The workflow is staged for independent review in `workflow-review.yml`; it is not active in this checkpoint.

The source-only submission branch has no research artifacts. Before any filing, recheck canonical main and all-author signed/pending exact-file priority, require accepted current stock verdicts for both files with the three standard axioms, and record the actual run and raw logs. The root conjecture remains open. This checkpoint does not claim a new compile or upstream submission.
