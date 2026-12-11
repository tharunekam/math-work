module
public import EndpointScale

@[expose] public section

namespace EndpointProductBand7759

open Finset
open Erdos1191.EndpointTriangle Erdos1191.EndpointScale

/-- A positive actual endpoint value contains a positive label whose lower
endpoint lies within the same horizon. Zero denominators contribute zero. -/
theorem positive_cell_of_value_pos (b : Nat → Nat) (N : Nat)
    (hvalue : 0 < value b N) :
    ∃ d, 0 < d ∧ d ≤ N ∧ 0 < b d ∧ b d ≤ N := by
  classical
  by_contra none
  have value_zero : value b N = 0 := by
    unfold value
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨hdpos, hdN⟩ := Finset.mem_Icc.mp hd
    by_cases zero : b d = 0
    · simp [zero]
    · have beyond : N < b d := by
        by_contra not_beyond
        apply none
        exact ⟨d, by omega, hdN, by omega, by omega⟩
      rw [Nat.div_eq_of_lt beyond, Nat.sqrt_zero]
  omega

/-- A positive value at the previous power of four supplies two distinct
actual marks inside the present horizon. No consistency assumption is needed
for this existence statement. -/
theorem two_le_count_of_previous_value_pos (b : Nat → Nat) (j : Nat)
    (hj : 0 < j) (hvalue : 0 < value b (4 ^ (j - 1))) :
    2 ≤ count b j := by
  classical
  obtain ⟨d, hdpos, hdN, hbpos, hbN⟩ :=
    positive_cell_of_value_pos b (4 ^ (j - 1)) hvalue
  have power_step : (4 : Nat) ^ j = 4 * 4 ^ (j - 1) := by
    calc
      4 ^ j = 4 ^ (j - 1 + 1) := by congr 1; omega
      _ = 4 * 4 ^ (j - 1) := by rw [pow_succ, Nat.mul_comm]
  have lower_mem : b d ∈ markPrefix b (4 ^ j) := by
    apply in_prefix.mpr
    exact ⟨⟨by omega, by omega⟩, ⟨d, hdpos, hbpos, Or.inl rfl⟩⟩
  have upper_mem : b d + d ∈ markPrefix b (4 ^ j) := by
    apply in_prefix.mpr
    exact ⟨⟨by omega, by omega⟩, ⟨d, hdpos, hbpos, Or.inr rfl⟩⟩
  have different : b d ≠ b d + d := by omega
  have pair_subset : ({b d, b d + d} : Finset Nat) ⊆ markPrefix b (4 ^ j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact lower_mem
    · exact upper_mem
  change 2 ≤ (markPrefix b (4 ^ j)).card
  calc
    2 = ({b d, b d + d} : Finset Nat).card := (Finset.card_pair different).symm
    _ ≤ (markPrefix b (4 ^ j)).card := Finset.card_le_card pair_subset

/-- The actual endpoint code has a dyadic count-times-aggregate band whenever
its two specified endpoint values satisfy the given bounds. The lower value
bound itself supplies the two marks needed to remove the predecessor in
`EndpointScale.code_bounds`; no count or positivity hypothesis is added. -/
theorem product_band (b : Nat → Nat)
    (code : Erdos1191.EndpointTriangle.Consistent b) (m M j : Nat)
    (hj : 0 < j)
    (lo : 4 ^ (j - 1) ≤ m * Erdos1191.EndpointTriangle.value b (4 ^ (j - 1)))
    (hi : Erdos1191.EndpointTriangle.value b (4 ^ j) ≤ M * 4 ^ j) :
    4 ^ j ≤ 2 * m * Erdos1191.EndpointScale.count b j *
      Erdos1191.EndpointScale.aggregate b j ∧
    Erdos1191.EndpointScale.count b j * Erdos1191.EndpointScale.aggregate b j ≤
      8 * M * 4 ^ j := by
  have previous : j - 1 + 1 = j := by omega
  have power_step : (4 : Nat) ^ j = 4 * 4 ^ (j - 1) := by
    calc
      4 ^ j = 4 ^ (j - 1 + 1) := by congr 1; omega
      _ = 4 * 4 ^ (j - 1) := by rw [pow_succ, Nat.mul_comm]
  have previous_positive : 0 < (4 : Nat) ^ (j - 1) := Nat.pow_pos (by decide)
  have value_positive : 0 < value b (4 ^ (j - 1)) := by
    by_contra not_positive
    have value_zero : value b (4 ^ (j - 1)) = 0 := by omega
    rw [value_zero, Nat.mul_zero] at lo
    omega
  have count_two : 2 ≤ count b j :=
    two_le_count_of_previous_value_pos b j hj value_positive
  have previous_upper : value b (4 ^ (j - 1)) ≤ count b j * aggregate b (j - 1) := by
    simpa only [previous] using (code_bounds b code (j - 1)).2
  have aggregate_step : aggregate b j = count b j + 2 * aggregate b (j - 1) := by
    simpa only [previous] using step b (j - 1)
  have aggregate_lower : 2 * aggregate b (j - 1) ≤ aggregate b j := by
    rw [aggregate_step]
    omega
  have current_lower := (code_bounds b code j).1
  have predecessor_cover : count b j ≤ 2 * (count b j - 1) := by omega
  constructor
  · calc
      4 ^ j = 4 * 4 ^ (j - 1) := power_step
      _ ≤ 4 * (m * value b (4 ^ (j - 1))) := Nat.mul_le_mul_left 4 lo
      _ ≤ 4 * (m * (count b j * aggregate b (j - 1))) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left m previous_upper)
      _ = (2 * m * count b j) * (2 * aggregate b (j - 1)) := by ring
      _ ≤ (2 * m * count b j) * aggregate b j :=
        Nat.mul_le_mul_left _ aggregate_lower
  · calc
      count b j * aggregate b j ≤ (2 * (count b j - 1)) * aggregate b j :=
        Nat.mul_le_mul_right _ predecessor_cover
      _ = 2 * ((count b j - 1) * aggregate b j) := by ring
      _ ≤ 2 * (4 * value b (4 ^ j)) := Nat.mul_le_mul_left 2 current_lower
      _ ≤ 2 * (4 * (M * 4 ^ j)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 4 hi)
      _ = 8 * M * 4 ^ j := by ring

end EndpointProductBand7759

