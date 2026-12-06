import OMAStatements.S_oeis_a085807
import Mathlib.Analysis.Convex.Jensen

open scoped BigOperators

namespace MathFleet.W853

/-- Weighted angular amplitudes retain their full squared sum even when some coordinates vanish. -/
theorem full_amplitude_mixture :
    ∀ (n : ℕ) (g : ℝ → ℝ) (a u v : Fin n → ℝ) (B : ℝ),
      ConvexOn ℝ (Set.Ici 0) g → AntitoneOn g (Set.Ici 0) → 0 < B →
      (∑ i, (a i)^2) = B^2 →
      g (∑ i, (u i + a i * v i)^2) ≤
        ∑ i, (a i)^2 / B^2 * g ((B * (u i / a i + v i))^2) := by
  intro n g a u v B hg hd hB hscale
  classical
  let w : Fin n → ℝ := fun i => (a i)^2 / B^2
  let p : Fin n → ℝ := fun i => (B * (u i / a i + v i))^2
  have hw (i : Fin n) : 0 ≤ w i := by dsimp [w]; positivity
  have hp (i : Fin n) : 0 ≤ p i := by dsimp [p]; positivity
  have hB0 : B ≠ 0 := ne_of_gt hB
  have hw1 : ∑ i, w i = 1 := by
    simpa only [w, ← Finset.sum_div, hscale, div_self (pow_ne_zero 2 hB0)]
  have hcoord (i : Fin n) : w i * p i ≤ (u i + a i * v i)^2 := by
    by_cases ha : a i = 0
    · simp [w, p, ha, sq_nonneg]
    · apply le_of_eq
      dsimp [w, p]
      field_simp [ha, hB0] <;> ring
  have hj := hg.map_sum_le (t := Finset.univ) (w := w) (p := p)
    (fun i _ => hw i) hw1 (fun i _ => hp i)
  calc
    _ ≤ g (∑ i, w i * p i) := by
      apply hd
      · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hp i))
      · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
      · exact Finset.sum_le_sum (fun i _ => hcoord i)
    _ ≤ _ := by simpa only [smul_eq_mul, w, p] using hj

end MathFleet.W853
