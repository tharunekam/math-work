import CubicInverseCore

namespace E138Regularity.Higher

open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def orbitRow (F : G → ℂ) (q : G) (L : ℕ)
    (phase : G → ℕ → ℂ) (a : G) : ℂ :=
  ∑ j ∈ range L, F (a + j • q) * phase a j

/-- Every starting point supplies its own unit dual. After translation,
the row multipliers and their phases are evaluated at the same start. -/
noncomputable def transportedOrbitTest (F : G → ℂ) (q : G) (L : ℕ)
    (phase : G → ℕ → ℂ) (x : G) : ℂ :=
  (∑ j ∈ range L,
    unitDual (orbitRow F q L phase (x - j • q)) * phase (x - j • q) j) / (L : ℂ)

theorem transportedOrbitTest_bound (F : G → ℂ) (q : G) (L : ℕ)
    (phase : G → ℕ → ℂ) (hphase : ∀ a j, ‖phase a j‖ ≤ 1) :
    ∀ x, ‖transportedOrbitTest F q L phase x‖ ≤ 1 := by
  intro x
  by_cases hL : L = 0
  · simp [hL, transportedOrbitTest]
  have pos : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  rw [transportedOrbitTest, norm_div, Complex.norm_natCast, div_le_iff₀ pos, one_mul]
  calc
    _ ≤ ∑ j ∈ range L, ‖unitDual (orbitRow F q L phase (x - j • q)) *
        phase (x - j • q) j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range L, (1 : ℝ) := by
      apply sum_le_sum
      intro j _
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (unitDual_norm_le_one _)
        (hphase (x - j • q) j) (norm_nonneg _) zero_le_one
    _ = _ := by simp

/-- The global correlation recovers the full sum of the absolute local
correlations, even when each start has different phase coefficients. -/
theorem transportedOrbitTest_identity (F : G → ℂ) (q : G) (L : ℕ)
    (phase : G → ℕ → ℂ) :
    (∑ x : G, F x * transportedOrbitTest F q L phase x) =
      (∑ a : G, (‖orbitRow F q L phase a‖ : ℂ)) / (L : ℂ) := by
  let w (a : G) := unitDual (orbitRow F q L phase a)
  have shift (j : ℕ) :
      (∑ x : G, F x * (w (x - j • q) * phase (x - j • q) j)) =
        ∑ a : G, w a * (F (a + j • q) * phase a j) := by
    calc
      _ = ∑ a : G, F (a + j • q) *
          (w ((a + j • q) - j • q) * phase ((a + j • q) - j • q) j) :=
        (Equiv.sum_comp (Equiv.addRight (j • q))
          (fun x => F x * (w (x - j • q) * phase (x - j • q) j))).symm
      _ = _ := by simp only [add_sub_cancel_right]; apply sum_congr rfl; intro a _; ring
  simp only [transportedOrbitTest, ← mul_div_assoc, ← sum_div]
  apply congrArg (fun z : ℂ => z / (L : ℂ))
  change (∑ x : G, F x * ∑ j ∈ range L, w (x - j • q) * phase (x - j • q) j) = _
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [shift]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum]
  exact unitDual_mul (orbitRow F q L phase a)

theorem transportedOrbitTest_correlation (F : G → ℂ) (q : G) {L : ℕ} (hL : 0 < L)
    (phase : G → ℕ → ℂ) (η : ℝ)
    (signal : (Fintype.card G : ℝ) * (L : ℝ) * η ≤ ∑ a : G, ‖orbitRow F q L phase a‖) :
    η ≤ (𝔼 x : G, F x * transportedOrbitTest F q L phase x).re := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hG : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have real_sum : (∑ a : G, (‖orbitRow F q L phase a‖ : ℂ)) =
      ((∑ a : G, ‖orbitRow F q L phase a‖ : ℝ) : ℂ) := by push_cast <;> rfl
  rw [Fintype.expect_eq_sum_div_card, transportedOrbitTest_identity, real_sum]
  change η ≤ ((((∑ a : G, ‖orbitRow F q L phase a‖ : ℝ) : ℂ) /
    ((L : ℝ) : ℂ)) / ((Fintype.card G : ℝ) : ℂ)).re
  rw [← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re,
      le_div_iff₀ hG, le_div_iff₀ hL']
  nlinarith only [signal]

end E138Regularity.Higher
