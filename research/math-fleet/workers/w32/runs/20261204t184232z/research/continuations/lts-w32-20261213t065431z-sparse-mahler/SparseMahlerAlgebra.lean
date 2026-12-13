import Mathlib

namespace Fleet661

/-- Scalar energy expansion behind the maximal-energy shift restriction. -/
theorem sparseMahler_energy_scalar (a h : ℝ) :
    (a - h)^2 - a^2 = h^2 - 2*a*h := by ring

theorem sparseMahler_energy_restrict (A B H C : ℝ)
    (h₁ : B = A + H - 2*C)
    (h₂ : B ≤ A) : H ≤ 2*C := by
  linarith

/-- Each allowed shift consumes at least half the difference energy. -/
theorem sparseMahler_shift_count {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (e B : ℝ)
    (h : ∀ i ∈ S, e ≤ 2 * |c i|)
    (hB : (∑ i ∈ S, |c i|) ≤ B) :
    (S.card : ℝ) * e ≤ 2 * B := by
  calc
    (S.card : ℝ) * e = ∑ _i ∈ S, e := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, 2 * |c i| := Finset.sum_le_sum h
    _ = 2 * ∑ i ∈ S, |c i| := by rw [Finset.mul_sum]
    _ ≤ 2 * B := by linarith

theorem sparseMahler_quadratic_angle (a b : ℝ) :
    (a^2+b^2)^2 - (a^2-b^2)^2 = 4*a^2*b^2 := by ring

theorem sparseMahler_energy_budget (A B E : ℝ)
    (hA : A ≤ E) (hB : B ≤ E) : 2*A + 2*B ≤ 4*E := by linarith

end Fleet661
