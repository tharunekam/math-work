# Reproducing the receipt checks

These are receipt checks only; neither checker invokes Lean. Preserve every archived byte, including carriage returns. The archived artifact is evidence, not a set of live executable repository paths.

For the unchanged independent checker, create a temporary workspace with `w07-continuation/native-46409463567/` containing this directory. Put the original ZIP downloaded from artifact 15377815483 at `actual-artifact.zip` after checking SHA256 `e835960c05b9bfe43bfcbe5def1c9740b9af5c5e85f1c40bcf06e794c0f804c0`. The ZIP is deliberately not duplicated in Git.

Under `w07-continuation/publication-runtime/`, restore the exact workflow at `.github/workflows/math-fleet-w07-erdos1052-replay-verify.yml` and driver at `research/math-fleet/workers/w07/verify_erdos1052_replay.py` from same-repository commit `8c4756b192fb9632ec9657a249bdf158d7caedd7`. Restore `independent_review/TRIAGE_CLEAN_SOURCE_READBACK.json` from this run's sibling `publication-runtime/independent_review/` archive (published at `be9bbfc3aefbf6ff69193d2dc0dc5cd338de163c`).

Under `w03-helper-review/w07-replay-native-46390774112/`, restore `TRIAGE_ACTUAL_REPLAY_RECEIPT_REVIEW.json` and the four artifact files `environment.json`, `source.lean`, `compiled-submission.lean`, and `guard.lean` from same-repository commit `ba4263f8b6f62e4aa282eea5d1dae911552b88c9`, path `research/math-fleet/workers/w03/runs/20261130T035409Z/w07-replay-helper/native-46390774112/`. This is an explicit comparison input, not a substitute for the new run.

Then run `python3 -B w07-continuation/native-46409463567/independent_review/TRIAGE_VERIFY_NATIVE_RECEIPT.py`. It checks the existing artifact and writes its result in the disposable layout; preserve the frozen published result separately. The primary extractor is archived at the run root as `extract_and_bind_actual.py`; it expects the same `w07-continuation/` layout and a previously uncreated `native-46409463567/artifact/` output. No new native run is required to replay either receipt checker.
