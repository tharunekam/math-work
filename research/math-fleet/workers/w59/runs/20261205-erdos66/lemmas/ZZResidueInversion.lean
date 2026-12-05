import FluctuationDensity

/-! A finite inverse estimate for residue masses. Both singleton tests and
subset tests follow by taking indicators as the test function. -/

noncomputable section

open Finset

namespace Erdos66Work

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- A normalized weight's squared deviation from uniform has square at
most the centered energy of its ordered sum rows. -/
theorem residue_mass_energy_bound (p : G → ℝ) (μ : ℝ)
    (mass : ∑ x : G, p x = 1) (uniform : (Fintype.card G : ℝ) * μ = 1) :
    (∑ x : G, (p x - μ)^2)^2 ≤ ∑ n : G, (sumWeight p n - μ)^2 := by
  have hcenter : (∑ x : G, (p x - μ)^2) = gapWeight p 0 - μ := by
    calc
      _ = ∑ x : G, ((p x)^2 - (2*μ)*p x + μ^2) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = (∑ x : G, (p x)^2) - (2*μ)*(∑ x : G, p x) + (Fintype.card G : ℝ)*μ^2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by
        rw [mass]
        simp only [gapWeight, add_zero, pow_two]
        linear_combination μ * uniform
  rw [hcenter, centered_sum_energy_eq_gap_energy]
  exact Finset.single_le_sum (f := fun h : G => (gapWeight p h - μ)^2)
    (fun h _ => sq_nonneg _) (mem_univ (0 : G))

/-- Every linear test of the difference between the original weights
and uniform is controlled by their sum distribution's centered energy. -/
theorem residue_test_fourth_power (p f : G → ℝ) (μ : ℝ)
    (mass : ∑ x : G, p x = 1) (uniform : (Fintype.card G : ℝ) * μ = 1) :
    (∑ x : G, f x * (p x - μ))^4 ≤
      (∑ x : G, (f x)^2)^2 * ∑ n : G, (sumWeight p n - μ)^2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset G) f (fun x => p x - μ)
  calc
    _ = ((∑ x : G, f x * (p x - μ))^2)^2 := by ring
    _ ≤ ((∑ x : G, (f x)^2) * ∑ x : G, (p x - μ)^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) hc 2
    _ = (∑ x : G, (f x)^2)^2 * (∑ x : G, (p x - μ)^2)^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (residue_mass_energy_bound p μ mass uniform) (sq_nonneg _)

end Erdos66Work

#print axioms Erdos66Work.residue_mass_energy_bound
#print axioms Erdos66Work.residue_test_fourth_power
