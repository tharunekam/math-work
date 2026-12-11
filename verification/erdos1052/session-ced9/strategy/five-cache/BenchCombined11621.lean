import MersenneBank
import bank11621
open WitegForest WitegNumericInstructions
open E1052H3Ced9.FiveBaseCache E1052H3Ced9.Computation in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem cached_combined_11621 :
    WitegNumericInstructions.test .ordinary 11621 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by
  rw [← E1052H3Ced9.Computation.test_eq bank11621 bank11621_checked]
  unfold E1052H3Ced9.Computation.test
  rw [← run_eq mersenne mersenne_checked]
  decide +kernel
#print axioms cached_combined_11621
