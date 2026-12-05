# AP-only eight-red exclusion on 256 consecutive cells

W02 archived a 201,363-step geometric proof tree for its eight red cells on the subinterval from 20 through 275. Subtracting 20 gives the template cells `[241,228,209,145,170,183,184,149]`. The tree starts with no precolored cells. A red pair excludes all completions to a red three-term arithmetic progression. Every search obligation is a 17-term arithmetic progression contained in the 256-cell window.

The independent Python replay consumed all 402,726 bytes of W02's little-endian certificate. It reconstructed 53,397 conflicts, 102,933 forced choices and 45,033 branch nodes to depth 21. The Lean generator produced 1,463 cut implications with 1,462 dependencies. `APCore.lean` is the kernel checker for these cuts. Its soundness theorem `GreenAP256.refuteChunk` has passed Lean 4.33.1 with `propext` and `Quot.sound`. The complete numerical proof is tracked by [the 16-shard and root workflow](https://github.com/tharunekam/math-work/actions/runs/47504384299).

A window of 256 cells has 23 possible starts inside 278 cells. Forward and reversed windows give 46 distinct negative eight-literal clauses. `placement-comparison.json` checks these against the exact 1,760-row prior catalogue. There are zero equal rows and zero subsumptions in either direction. Placement 43 is the original eight-red clause already kernel checked on W117. The other 45 clauses have new signed literal sets. The geometric transport, concrete rows and original-CNF projection are tracked by [their dedicated workflow](https://github.com/tharunekam/math-work/actions/runs/47504679693).

## Reproduce the partition

Run these commands from this directory with the two input paths below resolved from the repository root.

```bash
python3 generate.py "$W02/progress-2330/lookahead/hitting/eight-proof/ap-only/translated/hitting-certificate.bin" build
python3 make_core.py "$W02/progress-0030/hitting-formal/modular/checked-through-005/PureCut.lean" build/APCore.lean
python3 placements.py "$W02/progress-2330/lookahead/hitting/eight-proof/ap-only/translated/affine.json" build/APPlacements.lean
cmp partition.json build/partition.json
cmp APCore.lean build/APCore.lean
```

`W02` is the directory `research/math-fleet/workers/w02/runs/20261203T2245Z-green17-h4` at W02 commit `45189b33ef86e3cff307f2d750d328e6d536655b`. The binary Git blob is `6582c4ed655e35a725cc49cf61e54d00d2201865`, with SHA-256 `64a3ff0141a4d6f70b41de8fb1c509c39d24e00bcd7079e9730ad57a4800ad8b`. The 1,760-row catalogue has SHA-256 `2a81dcd2c0423692952282f25694c2886665e40701fb7d5f9f52087bf6c03ea9`. Its transport archive is pinned in `final-workflow.yml.in`.

The independent earlier W117 proof used the original 278-variable CNF and its endpoint constraints. Its 221-cut certificate and exact eight-red conclusion are preserved at commit `6c382a00b65478a0b6f543196b02518e946b5286`. This package concerns the separate AP-only certificate needed for the translations. The full `Green14.W_3_17.R1.H1.R1.H4` theorem remains open.
