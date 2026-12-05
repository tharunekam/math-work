# A single packed replay for every terminal cube of an archived residual

W04 archived eight representative p=118 board residuals and their breadth-first decision transcripts. Their prior run visited 45,060 partial assignments. A new native verifier takes only the original 12 root literals, the decisions leading to a residual, and its archived branch-point hints and topology. It constructs both explicit colors at every split and starts each terminal cube from those raw literals. No previously propagated colors are supplied as trusted input. A point-array implementation and a separately written big-integer implementation each closed all 22,534 terminal cubes. The per-residual runs used 6–10 simultaneous sweeps across all of that residual's leaves.

| Prior residual | Terminal cubes | Sweeps |
| --- | ---: | ---: |
| 1146 | 112 | 6 |
| 1047 | 2,197 | 9 |
| 122 | 3,925 | 9 |
| 498 | 694 | 7 |
| 1152 | 738 | 9 |
| 1051 | 3,636 | 8 |
| 731 | 445 | 7 |
| 1343 | 10,787 | 10 |

Copy `packed.py` from W04's original `bitparallel-v1/` directory, and `compact-traces.json`, `selection.json` and all eight `state-*.json` from its `kernel-stage2-20261203T1445/bitparallel-survey-v1/` directory, into `upstream/`. Both are below `research/math-fleet/workers/w04/runs/20261203T135709Z-green14-p118/` at commit `8f5b6503f8af31609951af0518e069a684882a9a`. Run `python3 replay_eight.py`. The receipt contains the exact lane-mask digests and original hint digests.

A separate proof development checks the generic branch-cover calculus and the concrete 112-cube case against the pinned Lean toolchain. `first-kernel-receipt.json` records the accepted stages through the full binary branch-cover theorem. `eight-residuals-native.json` reports the native eight-residual experiment. The complete p=118 board has 924 archived residuals.
