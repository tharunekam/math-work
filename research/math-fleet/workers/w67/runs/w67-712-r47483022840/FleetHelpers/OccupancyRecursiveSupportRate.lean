import Mathlib

namespace FleetHelpers.OccupancyRecursiveSupportRate

theorem support_indicator (n : ℕ) :
    (if 0 < n + 1 then 1 else 0 : ℕ) =
      (if 0 < n then 1 else 0) + (if n = 0 then 1 else 0) := by
  split_ifs <;> omega

theorem singleton_indicator (n : ℕ) :
    (if n + 1 = 1 then 1 else 0 : ℕ) + (if n = 1 then 1 else 0) =
      (if n = 1 then 1 else 0) + (if n = 0 then 1 else 0) := by
  split_ifs <;> omega

theorem append_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℕ) (i : ι) :
    (∑ j, (if 0 < a j + (if j = i then 1 else 0) then 1 else 0 : ℕ)) =
      (∑ j, (if 0 < a j then 1 else 0 : ℕ)) + (if a i = 0 then 1 else 0) := by
  calc
    _ = ∑ j, ((if 0 < a j then 1 else 0 : ℕ) +
        (if j = i then (if a i = 0 then 1 else 0) else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simpa using support_indicator (a i)
      · simp [hj]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem mass_conservation (q s h : ℕ) (hs : s ≤ q) (hh : h ≤ s) :
    q - s + h + (s - h) = q := by
  omega

theorem uniform_exponents (s h : ℚ) :
    s - h + (h - 1) = s - 1 ∧
      s - h - 1 + h = s - 1 ∧ h + (s - h) = s := by
  constructor
  · ring
  · constructor
    · ring
    · ring

theorem rate_scale (a b p d : ℚ) (hp : p ≠ 0) :
    (p * d) * (a + b * d / p) = p * d * a + d * d * b := by
  field_simp [hp]
  ring

end FleetHelpers.OccupancyRecursiveSupportRate
