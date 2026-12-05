import Mathlib.Tactic

namespace Erdos66Residues

/-- The squared norm of the nontrivial Fourier coefficient on `ZMod 3`. -/
def energy (a b c : ℝ) : ℝ := a^2 + b^2 + c^2 - a*b - b*c - c*a

theorem energy_nonneg (a b c : ℝ) : 0 ≤ energy a b c := by
  unfold energy
  nlinarith only [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

/-- Squaring a residue distribution by convolution squares its Fourier energy. -/
theorem convolution_energy (a b c : ℝ) :
    energy (a^2 + 2*b*c) (2*a*b + c^2) (2*a*c + b^2) = (energy a b c)^2 := by
  unfold energy
  ring

/-- A quantitative inverse estimate. The same bound holds for each coordinate by cyclic symmetry. -/
theorem coordinate_fourth_le (a b c : ℝ) :
    (2*a-b-c)^4 ≤ 16 * energy (a^2 + 2*b*c) (2*a*b + c^2) (2*a*c + b^2) := by
  rw [convolution_energy]
  have h : 0 ≤ 3 * (b-c)^2 * (4 * energy a b c + (2*a-b-c)^2) := by
    have hE := energy_nonneg a b c
    positivity
  unfold energy at h ⊢
  nlinarith only [h]

/-- Equal total pair masses in the three output classes force equal input masses. -/
theorem uniform_inputs_of_uniform_outputs (a b c : ℝ)
    (h₁ : a^2 + 2*b*c = 2*a*b + c^2)
    (h₂ : 2*a*b + c^2 = 2*a*c + b^2) : a = b ∧ b = c := by
  have h := convolution_energy a b c
  rw [h₁, h₂] at h
  have hz : energy (2*a*c+b^2) (2*a*c+b^2) (2*a*c+b^2) = 0 := by
    unfold energy
    ring
  rw [hz] at h
  have he : energy a b c = 0 := by
    simpa only [pow_two, mul_eq_zero, or_self] using h.symm
  have H : (a-b)^2 + (b-c)^2 + (c-a)^2 = 0 := by
    unfold energy at he
    linarith only [show (a-b)^2 + (b-c)^2 + (c-a)^2 =
      2 * (a^2 + b^2 + c^2 - a*b - b*c - c*a) by ring, he]
  have hab : (a-b)^2 = 0 := by
    linarith only [H, sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
  have hbc : (b-c)^2 = 0 := by
    linarith only [H, sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
  simp only [pow_two, mul_eq_zero, or_self, sub_eq_zero] at hab hbc
  exact ⟨hab, hbc⟩

/-- The parity version has an exact square discrepancy. -/
theorem parity_discrepancy (evenMass oddMass : ℝ) :
    evenMass^2 + oddMass^2 - 2*evenMass*oddMass = (evenMass-oddMass)^2 := by ring

end Erdos66Residues

#print axioms Erdos66Residues.coordinate_fourth_le
#print axioms Erdos66Residues.uniform_inputs_of_uniform_outputs
