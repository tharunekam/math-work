# Green14 fixed first red point 118

The adaptive checker closed the upper-median and largest residuals in the archived 118-point-case search tree. Every surviving partial coloring was split on both colors of one unassigned point. An independent implementation agreed on the status of every lane and on all 218 forced colors of both colors for each live lane. These are native results for two of 924 residuals. The Lean kernel subsequently verified the exact input and output of one 128-lane batch. The general propagation theorem and the full case remain unverified.

The target is hypothesis H2 of reduction `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1`. Its reduction blob is `9d375ad8b32358faf3a788c937527b515892d57f`. Extend a coloring on points 0 through 216 by setting point 217 red. The endpoint argument needs a finite obstruction with red points 118 and 217 and blue points 108 through 117. Each residual adds explicit commitments from the older proof search. Its ancestor path is in `states.json`.

## Two residuals

| Residual | Earlier native search nodes | Nodes with seven stored split choices | Adaptive splits | Contradictory lanes | Packed batches | Propagation sweeps | Packed propagation | Whole run including independent checks |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1152 | 44,956 | 3,384 | 737 | 738 | 24 | 121 | 0.088 s | 1.268 s |
| 1343 | 79,249 | 52,629 | 10,786 | 10,787 | 183 | 1,121 | 1.082 s | 14.306 s |

Adaptive propagation batches up to 128 partial colorings in one integer. Each native search node in the earlier count records a forced move, split or contradiction. Each adaptive lane represents an entire propagation to a fixed point or contradiction. The two node counts therefore measure different work. A single set of seven splitting points applied uniformly across 128 lanes left 38 partial colorings for residual 1152 and 74 for 1343. Thirteen fixed points left 393 and 816 partial colorings among 8,192, respectively. Adaptive splitting closed every remaining case in its own exhaustive run starting at the residual root.

## Representation and semantic checks

For a width of W, bit W×q+j encodes the color at board point q in lane j. The red and blue integers contain forced-color facts. A live lane stands for all compatible completions of those facts. Shifts by W×d align progression points within every lane. The valid starting positions are 0 through 217−2d for triples and 0 through 217−14d for length-15 rows. The checker masks the anchor before translating a force back to the board. The cap of 218 board blocks applies to every exposed state.

A red pair in a triple forces the third point blue. In a blue row, the checker computes two masks for every valid anchor. The first records all-blue rows. The second records rows with at most one point still possibly red. Concatenation combines subwindows using the identities below, where conjunction and disjunction are applied independently to each lane.

- `all(L ++ R) = all(L) AND all(R)`
- `atMostOneMissing(L ++ R) = (atMostOneMissing(L) AND all(R)) OR (all(L) AND atMostOneMissing(R))`

The four windows of lengths 8, 4, 2 and 1 cover 15 positions. The first mask detects a contradiction. In a row from the second mask, any point still unknown is its unique possible red point, so it can be forced red. The checker uses shifts and Boolean operations without arithmetic digit carries. Folding by whole point blocks preserves a lane's identity. A conflict in one lane removes precisely that lane. Scalar checks covered 184,440 valid anchor/lane combinations and 379,320 expanded board-point/lane combinations, including last anchors, all-blue windows, sparse holes and non-power-of-two widths.

For the adaptive search, after propagation, a point from the stored plan or the first shortest remaining progression supplies a split. The search verifies it is still unassigned and creates both color choices. The measured number of contradictory terminal lanes equals the number of split lanes plus one in both runs. The per-level population and native transcript digest are in the corresponding adaptive receipt.

## Remaining Lean obligations and resource limits

A Lean implementation must connect the initial masks to the registered child H2. Every listed red point must follow from the actual state commitments. The previous `Compatible.reflect` field can establish this from the reflected mask and the board bounds. `Compatible.possible` establishes that an unavailable in-range point is blue. The old endpoint proof must be specialized to the fixed first red point 118.

For propagation, prove that a compatible actual coloring extends each surviving lane, that a removed lane has no compatible coloring, and that every compatible coloring extends a child of an actual split. The elementary bit model requires natural-number shift identities and the explicit AP bounds. The state-to-lane and lane-to-child mapping must be proved across batching and repacking. Invalid input metadata, exhausted fuel or an unresolved queue must never certify closure.

The site cap is 524,288 source bytes, and the official checker grants the candidate 1,800 seconds. The archived shared code plus the 118-only section through the old final wrapper boundary occupies 325,208 bytes before replacement and specialization. A seven-point plan per residual costs 6,468 raw bytes, or 12,936 hexadecimal digits for all 924. Plans alone do not contain the branch proof. Recomputing validated steps keeps the source small. Explicitly storing even one byte for every adaptive split would use 737 bytes on the median sample and 10,786 on the largest. The 524,288-byte cap averages about 567 bytes per residual before any shared soundness proof.

The official candidate budget averages 1.95 seconds per residual before imports and assembly. The two packed native propagation times exclude packing, branch selection, queue reconstruction and Lean kernel reduction. They supply no board-wide upper bound or Lean timing estimate. The bound single-batch measurement below establishes a first kernel cost. Multiple batches in one module and the implementation of queue linkage remain unmeasured.

## Exact kernel measurement

The first 128-lane batch encountered by the adaptive search is batch 10, at depth 9 of residual 1152. One fresh closed proposition states that six propagation sweeps on its literal red/blue inputs return the expected 128-bit surviving-lane field and both complete 218-point output matrices. Lean 4.33.1 checked the equality in 1.47 seconds. The same packed computation took a median 0.007206 seconds over nine native trials, a ratio of about 204 on this fixture. The process took 5.296 seconds including a profiled 3.4-second import, with a peak of 801,268 KiB. Its named axiom report contains only `propext`. Fifty lanes reached contradictions and 78 survived. There was one `linter.defProp` warning and no errors. The input and output hashes, type guard, timing metrics and diagnostics are in `kernel-batch-v1/`.

Multiplying this fixture's 1.47 seconds by one such batch for each of 924 residuals gives 1,358 seconds before any additional batch, import or assembly. It is a workload illustration. The measured residuals required 24 and 183 batches of varying widths and sweep counts. The single-batch kernel equality supports the encoding and rules out assuming native-speed scaling. The current evidence does not justify running a full official attempt. A compact certificate that can be checked substantially more cheaply, or a search with substantial shared subproofs, would change that assessment.

Regenerate the exact source from the native fixture with `python3 -B extract_pilot.py`. It selects an actual batch from the frozen adaptive run and checks its entire output against the row model before writing `PackedPilot.lean`. The checked source is SHA-256 `51851d609e5a67e1624f090e5858fd6e5c6ee21228da7cb60d4b0f684f327ba4`.

## Reproduction

Run these commands in this directory with Python 3. The native evaluations and primitive checks use only the standard library and the included `states.json`.

```sh
python3 -B verify_primitives.py
python3 -B run.py
python3 -B adaptive.py --leaf 1152 --block 128 --reference
python3 -B adaptive.py --leaf 1343 --block 128 --reference
```

To regenerate the selected states and seven-point plans in the original workspace, run `python3 -B build_inputs.py`. It reads the archived Lean source, checks the source digest and encoding, validates every p=118 ancestor edge and the full old assembly, and invokes the retained native planner on two selected states. Its input hashes and complete comparable plan outputs are recorded in `states.json`. Runtime measurements and the times embedded in receipts will vary. The selected states, seven-point choices, population counts, and coverage transcript digests are deterministic.
