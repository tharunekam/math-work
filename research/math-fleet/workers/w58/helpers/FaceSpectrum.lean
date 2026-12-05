import Mathlib

open scoped BigOperators

namespace MathFleet.W58.FaceSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Double-count the energy of all pairs at one Walsh frequency.
The left side includes the diagonal. -/
theorem ordered_pair_energy (a : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, (a i + a j) ^ 2) =
      2 * (Fintype.card ι : ℝ) * (∑ i : ι, (a i) ^ 2) + 2 * (∑ i : ι, a i) ^ 2 := by
  have row (i : ι) :
      (∑ j : ι, (a i + a j) ^ 2) =
        (Fintype.card ι : ℝ) * (a i) ^ 2 +
        (2 * a i) * (∑ j : ι, a j) + ∑ j : ι, (a j) ^ 2 := by
    calc
      _ = ∑ j : ι, ((a i) ^ 2 + 2 * a i * a j + (a j) ^ 2) := by
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Finset.mul_sum]
  simp_rw [row]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Remove the diagonal to get the contribution from distinct ordered directions. -/
theorem off_diagonal_energy (a : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, (a i + a j) ^ 2) - (∑ i : ι, (a i + a i) ^ 2) =
      2 * ((Fintype.card ι : ℝ) - 2) * (∑ i : ι, (a i) ^ 2) +
      2 * (∑ i : ι, a i) ^ 2 := by
  have diag : (∑ i : ι, (a i + a i) ^ 2) = 4 * ∑ i : ι, (a i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [ordered_pair_energy, diag]
  ring

theorem three_coefficients_vanish {a b c : ℝ}
    (hab : a + b = 0) (hbc : b + c = 0) (hca : c + a = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  exact ⟨by linarith, by linarith, by linarith⟩

end MathFleet.W58.FaceSpectrum

#print axioms MathFleet.W58.FaceSpectrum.ordered_pair_energy
#print axioms MathFleet.W58.FaceSpectrum.off_diagonal_energy
#print axioms MathFleet.W58.FaceSpectrum.three_coefficients_vanish
