import FiniteGapEnergy

/-! A finite-group lower bound for the number of large squared deviations
of an ordered sum count from a specified constant. -/

noncomputable section

open Finset

namespace Erdos66Work

variable {G : Type*} [Fintype G] [AddCommGroup G]

private theorem row_totals (a : G → ℝ) :
    ∑ n : G, sumWeight a n = ∑ h : G, gapWeight a h := by
  classical
  have shifted (x : G) : ∑ n : G, a (n - x) = ∑ h : G, a (x + h) := by
    let subShift : G ≃ G :=
      { toFun := fun n => n - x
        invFun := fun n => n + x
        left_inv := fun n => sub_add_cancel n x
        right_inv := fun n => add_sub_cancel_right n x }
    let addShift : G ≃ G :=
      { toFun := fun h => x + h
        invFun := fun h => h - x
        left_inv := by
          intro h
          change x + h - x = h
          rw [add_comm x h, add_sub_cancel_right]
        right_inv := by
          intro h
          change x + (h - x) = h
          rw [add_comm x (h - x), sub_add_cancel] }
    exact (Equiv.sum_comp subShift a).trans (Equiv.sum_comp addShift a).symm
  calc
    _ = ∑ x : G, a x * ∑ n : G, a (n - x) := by
      simp only [sumWeight, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ x : G, a x * ∑ h : G, a (x + h) := by
      simp only [shifted]
    _ = _ := by
      simp only [gapWeight, Finset.mul_sum]
      rw [Finset.sum_comm]

/-- The sum rows and the gap rows have equal energy about every constant. -/
theorem centered_sum_energy_eq_gap_energy (a : G → ℝ) (μ : ℝ) :
    ∑ n : G, (sumWeight a n - μ)^2 = ∑ h : G, (gapWeight a h - μ)^2 := by
  have expand (f : G → ℝ) :
      ∑ x : G, (f x - μ)^2 =
        (∑ x : G, (f x)^2) - (2*μ) * (∑ x : G, f x) + ∑ _x : G, μ^2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [expand (sumWeight a), expand (gapWeight a), sumWeight_energy_eq_gapWeight_energy,
    row_totals]

/-- Count the rows exceeding a squared-error threshold using the zero gap
and an upper bound for the squared error on every row. -/
theorem zero_gap_forces_large_rows (a : G → ℝ) (μ u v : ℝ)
    (cap : ∀ n : G, (sumWeight a n - μ)^2 ≤ v) :
    (gapWeight a 0 - μ)^2 ≤ (Fintype.card G : ℝ) * u +
      (((univ : Finset G).filter fun n => u < (sumWeight a n - μ)^2).card : ℝ) * (v-u) := by
  classical
  let bad := (univ : Finset G).filter fun n => u < (sumWeight a n - μ)^2
  have count (t : ℝ) : (∑ n : G, if n ∈ bad then t else 0) = (bad.card : ℝ) * t := by
    have hid : (univ : Finset G).filter (fun n => n ∈ bad) = bad := by
      ext n
      simp
    calc
      _ = ∑ _n ∈ (univ : Finset G).filter (fun n => n ∈ bad), t := by
        rw [Finset.sum_filter]
      _ = _ := by rw [hid, Finset.sum_const, nsmul_eq_mul]
  change _ ≤ (Fintype.card G : ℝ) * u + (bad.card : ℝ) * (v-u)
  calc
    _ ≤ ∑ h : G, (gapWeight a h - μ)^2 :=
      Finset.single_le_sum (f := fun h : G => (gapWeight a h - μ)^2)
        (fun h _ => sq_nonneg _) (mem_univ (0 : G))
    _ = ∑ n : G, (sumWeight a n - μ)^2 := (centered_sum_energy_eq_gap_energy a μ).symm
    _ ≤ ∑ n : G, (u + if n ∈ bad then v-u else 0) := by
      apply Finset.sum_le_sum
      intro n _
      by_cases h : n ∈ bad
      · rw [if_pos h]
        linarith [cap n]
      · rw [if_neg h, add_zero]
        exact le_of_not_gt (fun hg => h (mem_filter.mpr ⟨mem_univ _, hg⟩))
    _ = _ := by rw [Finset.sum_add_distrib, count]; simp [nsmul_eq_mul]

end Erdos66Work

#print axioms Erdos66Work.centered_sum_energy_eq_gap_energy
#print axioms Erdos66Work.zero_gap_forces_large_rows
