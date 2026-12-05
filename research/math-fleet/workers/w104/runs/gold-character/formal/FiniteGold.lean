import PackedWitness

namespace MathFleet.W104.PackedWitness
open MathFleet.W23.A401119 OMA.S_oeis_a401119
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem model_14 : packedPow 14 33 2 15 (2^14) = 2 := by decide +kernel

private def degree_14_gold_2_cubic_2_inv (a : ℕ) : ℕ :=
  (([(1,1),(5106,5107),(5107,5106),(11092,5411),(11093,13513),(14502,4491),(14503,15386)] : List (ℕ × ℕ)).lookup a).getD 0
theorem degree_14_gold_2_cubic_2 : 6 ≤ diffUnif 14 10927 := by
  have h := canonical_lower_bound 14 33 14 10927 14834 [5969, 5968, 1186, 1187, 12279, 12278] degree_14_gold_2_cubic_2_inv
    (by decide) (by decide) model_14 (by decide +kernel)
  exact (show 6 ≤ ([5969, 5968, 1186, 1187, 12279, 12278] : List ℕ).toFinset.card by decide +kernel).trans h
#print axioms degree_14_gold_2_cubic_2

private def degree_14_gold_4_cubic_2_inv (a : ℕ) : ℕ :=
  (([(1,1),(330,8383),(331,7332),(4792,8793),(4793,6911),(5106,5107),(5107,5106)] : List (ℕ × ℕ)).lookup a).getD 0
theorem degree_14_gold_4_cubic_2 : 6 ≤ diffUnif 14 10939 := by
  have h := canonical_lower_bound 14 33 14 10939 15387 [1187, 1186, 5968, 5969, 5658, 5659] degree_14_gold_4_cubic_2_inv
    (by decide) (by decide) model_14 (by decide +kernel)
  exact (show 6 ≤ ([1187, 1186, 5968, 5969, 5658, 5659] : List ℕ).toFinset.card by decide +kernel).trans h
#print axioms degree_14_gold_4_cubic_2

private def degree_14_gold_6_cubic_2_inv (a : ℕ) : ℕ :=
  (([(1,1),(5106,5107),(5107,5106),(10516,2345),(10517,2081),(15078,8065),(15079,1759)] : List (ℕ × ℕ)).lookup a).getD 0
theorem degree_14_gold_6_cubic_2 : 6 ≤ diffUnif 14 10987 := by
  have h := canonical_lower_bound 14 33 14 10987 14343 [32, 33, 5075, 5074, 10548, 10549] degree_14_gold_6_cubic_2_inv
    (by decide) (by decide) model_14 (by decide +kernel)
  exact (show 6 ≤ ([32, 33, 5075, 5074, 10548, 10549] : List ℕ).toFinset.card by decide +kernel).trans h
#print axioms degree_14_gold_6_cubic_2

end MathFleet.W104.PackedWitness
