# Counting excluded periods with a six-cell strip

Nine consecutive black observations at a fixed column carry every one of the 64 right strips into mask 0x4444444444044444. From there, a white input is allowed precisely when its eastern readout has one value. The 806 reachable strip sets have 120 productive classes under equality of future observations. Unioning the strip sets in each class gives 203 certified productive edges and 37 rejected edges.

Every productive class has an integer weight from 3 to 526. The initial state has weight 140. Three times a state's weight never exceeds twice the sum of its successor weights. Induction gives at least (3/2)^n / 4 pairwise distinct accepted continuations at length n. The exact count at n=100 is 2,131,274,240,074,916,304.

The proposed physical theorem excludes the nine black bits followed by any accepted continuation as an eventual period at any column of a configuration with a leftmost black site. This includes the singleton center. The number counts fixed-phase words and includes rotations, powers and words covered by other certificates. The unrestricted singleton conjecture remains open.

The nine-black shield and the masked-Jen exclusion principle are prior results. The physical proof uses WolframInstitute/Rule30PrizeKit commit 86e18fa1a764f0b208cb6de174422dfcc345dfdd, specifically Rule30ShieldDiodeMixtures and the earlier Rule30BlackRuns shield. Run `node audit.mjs` in this directory to reconstruct the observer, verify the local weights and reproduce the independent finite census. The Lean proofs are pending the separately requested stock-4.35.0 verdict.
