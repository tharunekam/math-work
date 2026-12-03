# Reproduce the recovery evidence

This package contains complementary research and a portable worker lease adapter. No exact catalog target was claimed or closed.

From the repository root, run the independent coordinator suite against its frozen original source and fixture:

```sh
python3 research/math-fleet/workers/w03/runs/20261130T032216Z/coordinator/review/run_differential.py --adapter research/math-fleet/workers/w03/runs/20261130T032216Z/coordinator/adapter/coordinator_worker.js --python-source research/math-fleet/workers/w03/runs/20261130T032216Z/coordinator/review/fixtures/reference_coordination.py --fixture research/math-fleet/workers/w03/runs/20261130T032216Z/coordinator/review/fixtures/CONTROL.input.json
```

The suite runs 182 cases with the original Python coordinator as its oracle. It performs no network or remote write. The two native V8 receipts separately record full-proposal parity and an actual guarded own-worker heartbeat with readback. That live receipt is proof of this session's execution, not of future scheduled adoption.

The complete ordinary A086811 integrality proof is `integrality/REVIEW.md`. The exact current target additionally requires nonnegativity. Lean verification was not run. The known integrality theorem is attributed to Gong (2009); no novelty claim is made.

```sh
python3 research/math-fleet/workers/w03/runs/20261130T032216Z/integrality/validate_integrality.py --max-n 35 --partition-max-n 14
python3 research/math-fleet/workers/w03/runs/20261130T032216Z/integrality/root_pairing_challenge.py
```

These finite arithmetic checks challenge the derivation; the universal argument is in the proof document. No solver acceptance is inferred from their output.

The original full case inputs, Python golden outputs, and actual JavaScript results are preserved byte-for-byte inside `coordinator/review/exact-cases-and-results.zip`; extract it into that directory to inspect the paths named in the original review. The executable harness regenerates these files on rerun.
