import CanonicalPhases

/-!
A discrete curvature estimate from @carterleffen's existing canonical proof gives the
square-root-height bound on the entire large-scale range. The accepted mass closure already
contains `É.afg`. This specialization is the analytic estimate needed at the initial B step.
-/

namespace Fleet687.ClassicalPairs
open Finset

theorem sqrt_height_of_second_difference (φ : ℕ → ℝ) {a b : ℕ} (hab : a + 1 ≤ b)
    {N T A c : ℝ} (hN : 0 < N) (hT : 0 < T) (hA : 0 ≤ A) (hc : 0 < c)
    (hscale : Real.sqrt T ≤ N) (hNT : N ≤ T)
    (hcurve : ∀ n, a ≤ n → n + 2 ≤ b →
      c * T / N ^ 2 ≤ É.Ă φ (n+1) - É.Ă φ n)
    (hrange : É.Ă φ (b-1) - É.Ă φ a ≤ A * (T/N)) :
    ‖∑ n ∈ Icc a b, É.æ (φ n)‖ ≤
      ((A+2) * (6+4/Real.sqrt c)) * Real.sqrt T := by
  let u := T / N
  let v := N / Real.sqrt T
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hu : 1 ≤ u := (one_le_div hN).2 hNT
  have hv : 1 ≤ v := (one_le_div hsT).2 hscale
  have huv : u * v = Real.sqrt T := by
    calc
      u * v = T / Real.sqrt T := by
        dsimp [u, v]
        field_simp [hN.ne', hsT.ne'] <;> ring
      _ = Real.sqrt T := (div_eq_iff hsT.ne').2 (by nlinarith [Real.sq_sqrt hT.le])
  have hs : Real.sqrt (c*T/N^2) = Real.sqrt c * Real.sqrt T / N := by
    rw [Real.sqrt_div (mul_nonneg hc.le hT.le) (N^2), Real.sqrt_mul hc.le T, Real.sqrt_sq hN.le]
  have hinv : 4 / Real.sqrt (c*T/N^2) = (4 / Real.sqrt c) * v := by
    rw [hs]
    dsimp [v]
    field_simp [hN.ne', hsc.ne', hsT.ne'] <;> ring
  have left : É.Ă φ (b-1) - É.Ă φ a + 2 ≤ (A+2) * u := by
    change É.Ă φ (b-1) - É.Ă φ a ≤ A * u at hrange
    nlinarith
  have right : 6 + 4 / Real.sqrt (c*T/N^2) ≤ (6+4/Real.sqrt c) * v := by
    rw [hinv]
    nlinarith
  calc
    _ ≤ (É.Ă φ (b-1) - É.Ă φ a + 2) * (6 + 4 / Real.sqrt (c*T/N^2)) :=
      É.afg φ hab (by positivity) hcurve
    _ ≤ ((A+2)*u) * ((6+4/Real.sqrt c)*v) := by
      apply mul_le_mul left right (by positivity)
      exact mul_nonneg (by linarith) (by linarith)
    _ = ((A+2)*(6+4/Real.sqrt c)) * (u*v) := by ring
    _ = _ := by rw [huv]

#print axioms sqrt_height_of_second_difference
end Fleet687.ClassicalPairs
