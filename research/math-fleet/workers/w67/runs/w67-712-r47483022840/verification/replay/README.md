# Pinned W67 Lean replay

From the W67 working checkout, with the official Lean 4.33.1 binary on PATH, run

```sh
python3 research/math-fleet/workers/w67/runs/w67-712-r47483022840/verification/replay/check-core.py --receipt research/math-fleet/workers/w67/runs/w67-712-r47483022840/verification/receipts/core-dec7.json
```

The runner verifies each Git blob before compiling it, builds dependencies in a temporary directory, and executes a separate axiom audit. Every command, full stdout, source commit, version string and exit code is written into the receipt. A particular module may be selected with `--module TerminalFiveHole7758` or `--module TerminalFiveHole8952`; dependencies are included automatically. Use `--lean` to give the path of an installed pinned compiler. Treat a staging or interrupted receipt as partial until its recorded status is VERIFIED. If a source needs repair, commit the correction and update its source pin before replaying. The two terminal matrices prove their integer box contradiction from the supplied row inequalities. The combinatorial derivation of the inequalities is a separate theorem.
