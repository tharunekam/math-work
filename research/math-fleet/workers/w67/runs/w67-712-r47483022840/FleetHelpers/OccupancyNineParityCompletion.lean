import Mathlib

namespace FleetHelpers.OccupancyNineParityCompletion

def blocks : Fin 9 → Finset (Fin 12) :=
  ![{2, 3, 4, 5, 8}, {3, 5, 6, 7, 10}, {0, 1, 3, 5, 11},
    {4, 5, 6, 9, 11}, {0, 1, 2, 6, 8}, {2, 3, 7, 8, 9},
    {0, 1, 2, 4, 7}, {0, 1, 4, 9, 10}, {2, 7, 8, 10, 11}]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block_card : ∀ b : Fin 9, (blocks b).card = 5 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pair_coverage : ∀ i j : Fin 12, ∃ b : Fin 9, i ∈ blocks b ∧ j ∈ blocks b := by decide

theorem copy_pair_coverage (a : ℕ) (i j : Fin 12 × Fin a) :
    ∃ b : Fin 9, i.1 ∈ blocks b ∧ j.1 ∈ blocks b :=
  pair_coverage i.1 j.1

theorem weighted_certificate_gain :
    (46980 : ℚ) / 426569 < 6013468800000000000 / 54600831998399933333 := by
  norm_num

end FleetHelpers.OccupancyNineParityCompletion
