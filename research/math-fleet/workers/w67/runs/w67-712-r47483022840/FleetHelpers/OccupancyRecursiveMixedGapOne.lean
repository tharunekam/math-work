import Mathlib

namespace FleetHelpers.OccupancyRecursiveMixedGapOne

theorem common_le {ι : Type*} [DecidableEq ι] (a c : ι → ℕ) {i j : ι}
    (hij : i ≠ j)
    (hi : ∀ x, c x ≤ a x + (if x = i then 1 else 0))
    (hj : ∀ x, c x ≤ a x + (if x = j then 1 else 0)) :
    ∀ x, c x ≤ a x := by
  intro x
  by_cases hx : x = i
  · have hne : x ≠ j := fun hh => hij (hx.symm.trans hh)
    simpa [hne] using hj x
  · simpa [hx] using hi x

theorem unique_common_child {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a c : ι → ℕ) {i j : ι} (hij : i ≠ j)
    (hi : ∀ x, c x ≤ a x + (if x = i then 1 else 0))
    (hj : ∀ x, c x ≤ a x + (if x = j then 1 else 0))
    (hsum : ∑ x, c x = ∑ x, a x) : c = a := by
  have hle := common_le a c hij hi hj
  funext x
  apply Nat.le_antisymm (hle x)
  by_contra hn
  have hlt : c x < a x := Nat.lt_of_not_ge hn
  have hs : (∑ y, c y) < ∑ y, a y :=
    Finset.sum_lt_sum (fun y _ => hle y) ⟨x, Finset.mem_univ x, hlt⟩
  exact (ne_of_lt hs) hsum

theorem clock_factor (u : ℝ) (e : ℕ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1-u^e ≤ 1-u^(e+1) := by
  rw [pow_succ]
  have hh : u^e * u ≤ u^e * 1 := mul_le_mul_of_nonneg_left hu1 (pow_nonneg hu0 e)
  linarith

end FleetHelpers.OccupancyRecursiveMixedGapOne
