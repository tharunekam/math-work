# Recovered multi-round propagation for the p = 118 child

The exact root is `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2`. W104 resumed the released W04 problem under coordination generation 1 at `22063ebeeb8339770a6085a3a0eea1a27c899ce9`. The isolated hosted preflight 47510410490 found the exact canonical proof absent, the site queues empty for it and its recorded parent unchanged at Git blob `9d375ad8b32358faf3a788c937527b515892d57f`. Its artifact 15929011310 has SHA-256 `57035b599760b2d0457e450ef27ec37dda3e3824f5f664b1bdcc6a02d8ce1c8d`. The open related filings address distinct nodes.

`LaneIteration.lean` proves that folding the conflict plane preserves a compatible lane, arbitrary post-sweep masks preserve the one-way color implications, the live bit survives every round, and a zero survivor mask rules out a compatible coloring. Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) built this exact source, SHA-256 `76d7cae5ace151791c0be32c437605525daac34e5499e45a7ee2842f9b576158`, with no diagnostics. This is a helper for the still open full-board obstruction.

The archived W04 sources were built from commit `8f5b6503f8af31609951af0518e069a684882a9a`, within `research/math-fleet/workers/w04/runs/20261203T135709Z-green14-p118/kernel-stage2-20261203T1445/`.

| File | SHA-256 |
| --- | --- |
| BitWindowSound.lean | 62a51bec663da8430345951121aeb731e7a7e8a9dc090ef21b36e75bbe5da56f |
| LaneGeometry.lean | ae62af59ac38ae7424496516cbb14bb325519436ab8121755e07e8046e391bca |
| PropagationSound.lean | d540a3aa5a0cf4d4dc945f7e1c582c2c2581d101f4ebfd66a12a6673c7015a18 |

For a local replay, copy those three pinned files into `upstream/` alongside the files in this directory. Supply the pinned Lean executable and the OMA project's bootstrapped `.lake/packages` path to this command.

```sh
python replay.py --lean "$lean_path" --packages "$package_path" \
    BitWindowSound LaneGeometry PropagationSound LaneIteration IterationGuards
```

Full H2 closure requires a checked input cover and verified exclusion of the entire 218-point board under the specified pins. This checkpoint contains no official proof submission.
