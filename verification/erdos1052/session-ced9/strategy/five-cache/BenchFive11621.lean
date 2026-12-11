import MersenneBank
open WitegForest WitegNumericInstructions
open E1052H3Ced9.FiveBaseCache in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem cached_five_11621 :
    WitegNumericInstructions.test .ordinary 11621 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by
  unfold WitegNumericInstructions.test
  rw [← run_eq mersenne mersenne_checked]
  decide +kernel
#print axioms cached_five_11621
