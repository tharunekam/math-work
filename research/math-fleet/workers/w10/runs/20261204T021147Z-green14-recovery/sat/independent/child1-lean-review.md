# Green14 child H1 source review

The reviewed theorem is `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`. Its extra red point is 101. This review covers the Lean source and two independently checked finite certificates. Lean elaboration and evaluation of the concrete `checkedPosition` theorem require a separate kernel run.

## Source and index bounds

`Green14Search.ExactH1` in `Green14Endpoint.lean` agrees with the cached canonical source guard after removing whitespace and that guard's single outer pair of parentheses. The canonical binding uses `rfl`. `initialRed` sets exactly 101, 108, 112, 217. `initialBlue` sets exactly 109, 110, 111. The search works on the 218 points from 0 through 217. The extension agrees with the original coloring below 217 and gives 217 the color red.

For every distance `1 ≤ d ≤ 108`, the triple ending at 217 is `(217−2d,217−d,217)`. Its first point ranges from 1 to 215 and its middle point ranges from 109 to 216. Conversely, if a valid positive-step red triple over the extended board ends outside the original `Fin 217`, its last point must equal 217. Its first two red points witness the desired conclusion at offsets `t=0,1`. A valid 15-term progression reaching 217 has a red final point. Every other red triple or blue progression is covered by the original assumptions. No modular wrap occurs at an original point.

## Search and ranked data

`visit_sound` quantifies over every picker and checks the two possible colors at each selected in-bounds site. It follows the red branch first and passes its returned hint state to the blue branch. Exhausted depth, missing hints and out-of-bounds picks produce `none`. A concrete successful result therefore contradicts the existence of a compatible total coloring. `Green14Full.checkedPosition` requires the final state to contain the positive bit position 831407. Since `none` produces 0, its equality supplies `fromClosedSearch` with the required premise.

The 3,248 packed words reproduce all 831,407 chronological rank bits and their zero padding. All 1,575 positive row masks have the original DIMACS order. `shortest` retains the first minimum residual unsatisfied row. Its capped popcount can undercount only when the full count is at least the current best, in which case strict improvement is impossible. The truncated binary rank decoder and lowest-set-bit selection agree with the separately replayed format. Depth 48 exceeds the observed maximum tree depth of 45. On a consistent assignment, any nontrivial propagation round sets a previously unassigned point, so the bound of 218 rounds suffices for this board.

## Computational evidence

The independent rank-only checker consumed all 831,407 meaningful bits and closed 718,941 conflict leaves after 718,940 splits. It tracks counts and XORs of non-falsified literals and uses no watched-clause solver. A second route converted the native solver proof, including its two nonoriginal input markers, to a 530,057-step positive-hint LRAT proof. A separate checker verified every LRAT hint and the final empty clause against the original 13,353-clause child formula. The explicit-hint proof and ranked replay agree on unsatisfiability.

The source-level remaining obligation is evaluating `Green14Full.checkedPosition` and elaborating the canonical guard in the pinned official environment. The verified rank stream occupies 103,926 bytes. A full traversal visits 1,437,881 tree nodes. Each nontrivial initial sweep at a node visits 108 red distances and 15 blue distances, so a naive kernel evaluation entails at least 176,859,363 distance iterations. This count excludes additional sweeps and picker work. The timed C++ replay uses a different propagation implementation and supplies no Lean runtime bound.

`child1-lean-bindings.json` records source hashes, including `RankData.lean`, `RankPicker.lean`, `Green14Search.lean`, `Green14Endpoint.lean`, `Green14Full.lean` and the canonical guard. `review_lean_bindings.py` reproduces the comparisons. `child1-rank-only-replay.json`, `child1-native-replay.json` and `child1-lrat-check.json` record the independent results.
