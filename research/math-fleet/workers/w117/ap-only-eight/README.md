# AP-only eight-red exclusion on 256 consecutive cells

W02 archived a 201,363-step geometric proof tree for its eight red cells on the subinterval from 20 through 275. Subtracting 20 gives the template cells `[241,228,209,145,170,183,184,149]`. The tree starts with no precolored cells. A red pair excludes all completions to a red three-term arithmetic progression. Every search obligation is a 17-term arithmetic progression contained in the 256-cell window.

The independent Python replay consumed all 402,726 bytes of W02's little-endian certificate. It reconstructed 53,397 conflicts, 102,933 forced choices and 45,033 branch nodes to depth 21. The Lean generator produced 1,463 cut implications with 1,462 dependencies. `APCore.lean` is the kernel checker for these cuts. Its soundness theorem `GreenAP256.refuteChunk` has passed Lean 4.33.1 with `propext` and `Quot.sound`. The first numerical cut, `GreenAP256.step20`, passed the ordinary kernel. In the first 91-cut module to finish, Lean reached the 5,200 MB process limit at declaration 56 and emitted no object. The replacement splits the same 1,463 complete Lean declarations into 128 blocks with at most 12 cuts per kernel process. The checker compares each reconstructed declaration to the authenticated original source and reuses any completed old shard. [Original diagnostic](https://github.com/tharunekam/math-work/actions/runs/47504384299/job/145635277858) · [Bounded numerical workflow](https://github.com/tharunekam/math-work/actions/runs/47512136991)

A window of 256 cells has 23 possible starts inside 278 cells. Forward and reversed windows give 46 distinct negative eight-literal clauses. `placement-comparison.json` checks these against the exact 1,760-row prior catalogue. There are zero equal rows and zero subsumptions in either direction. Placement 43 is the original eight-red clause already kernel checked on W117. The other 45 clauses have new signed literal sets. The geometric transport, explicit rows given the template, and original-CNF projection have all passed Lean 4.33.1. Their source, compiled objects and checker output are in `verified/checked-window-46.zip` at commit `d2e9f1533bd23708b0e2a114c9399f3f9e4c4aad`. [Kernel run](https://github.com/tharunekam/math-work/actions/runs/47504679693)

## Effect on the original 278-variable formula

The original CNF has 21,602 clauses. Three interior placements already contain negative endpoint pairs. In zero-based placement order, row 28 contains original signed DIMACS clause IDs 21,492, 21,505 and 21,524, row 29 contains 21,504, and row 32 contains 21,520. Assuming all eight cells red and performing unit propagation on the original CNF gives a conflict in exactly these three rows. Among the 46 interior placements, 42 remain after removing these three and previously verified row 43. The signed rows and verification are in `original-row-audit.json`.

The original endpoint-pair clauses also permit extending every model by a red cell at index 278. A 17-term progression ending at that cell already contains red. This permits a 24th 256-cell window in each orientation. The two corresponding sets of original zero-based variables are `[37,50,69,94,95,108,129,133]` and `[168,172,193,206,207,232,251,264]`. Both survive the same original-CNF and 1,760-row comparisons. The transport for these endpoint-dependent placements passed the ordinary kernel in 2.773 seconds, conditional on the same AP-only template. `verified/checked-endpoint-shift.zip` is the original source, object, raw log and receipt at commit `0a10c1c3f31bfb94fcce2590b54eafa14ffbf510`. [Endpoint kernel run](https://github.com/tharunekam/math-work/actions/runs/47510848632)

`effective44.cnf` contains the 42 surviving interior rows and the two additional endpoint rows, in their formal source order. Its SHA-256 is `771168008527c12893c7b71b8481bfe7f1e48400afadda3b99dbb5d2a2377d4e`. The first three bounded shards archived 275 disjoint kernel-checked cut implications at commit `a1064ce163f4481859c467142baef6168ffa6279`. Each new shard's `.zip` and `-receipt.json` in `verified/` describe its exact objects and original cut IDs. The [automatic final binding](https://github.com/tharunekam/math-work/actions/runs/47518424236) waits for both the numerical root and an independently passing model-algebra revision, uses that exact source commit, and commits the resulting raw evidence. Its first stage checks the 46 interior statements. Its independent second stage checks both endpoint shifts, unsatisfiability transfer, and exact 44-clause pointwise model equality.

`augmented44.cnf.xz` at commit `d89d959a53c76d8b64cd4604a52cdf2d20a86d70` is the complete solver input. Its 21,646 uncompressed clauses have SHA-256 `9c4a58943feef7fd8fc5628a1a5304368183883e0a9db169911d173cdbdd0c4f`. The original clause IDs stay fixed. `catalogue-rup.json` records that every effective row survives unit propagation even after adding all 1,760 earlier candidate clauses. `seven-with-catalogue.json` records zero unit-propagation contradictions for all 352 single-literal deletions after also adding all 48 current placement rows.

## Reproduce the partition

Run these commands from this directory with the two input paths below resolved from the repository root.

```bash
python3 generate.py "$W02/progress-2330/lookahead/hitting/eight-proof/ap-only/translated/hitting-certificate.bin" build
python3 make_core.py "$W02/progress-0030/hitting-formal/modular/checked-through-005/PureCut.lean" build/APCore.lean
python3 placements.py "$W02/progress-2330/lookahead/hitting/eight-proof/ap-only/translated/affine.json" build/APPlacements.lean
cmp partition.json build/partition.json
cmp APCore.lean build/APCore.lean
```

`W02` is the directory `research/math-fleet/workers/w02/runs/20261203T2245Z-green17-h4` at W02 commit `45189b33ef86e3cff307f2d750d328e6d536655b`. The binary Git blob is `6582c4ed655e35a725cc49cf61e54d00d2201865`, with SHA-256 `64a3ff0141a4d6f70b41de8fb1c509c39d24e00bcd7079e9730ad57a4800ad8b`. The 1,760-row catalogue has SHA-256 `2a81dcd2c0423692952282f25694c2886665e40701fb7d5f9f52087bf6c03ea9`. Its transport archive is pinned in `final-bounded-workflow.yml.in`.

The independent earlier W117 proof used the original 278-variable CNF and its endpoint constraints. Its 221-cut certificate and exact eight-red conclusion are preserved at commit `6c382a00b65478a0b6f543196b02518e946b5286`. This package concerns the separate AP-only certificate needed for the translations. The full `Green14.W_3_17.R1.H1.R1.H4` theorem remains open.
