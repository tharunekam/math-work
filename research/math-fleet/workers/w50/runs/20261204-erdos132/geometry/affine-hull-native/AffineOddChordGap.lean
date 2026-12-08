import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Erdos132.AffineHull
open Real

/-- Squared stretch of a Euclidean unit direction at angle x to the major axis. -/
noncomputable def stretchSq (A B x : ℝ) : ℝ :=
  B ^ 2 + (A ^ 2 - B ^ 2) * cos x ^ 2

theorem crossed_stretch_difference (A B x y : ℝ) :
    cos x ^ 2 * stretchSq A B y - cos y ^ 2 * stretchSq A B x =
      B ^ 2 * (cos x ^ 2 - cos y ^ 2) := by
  unfold stretchSq
  ring

/-- The second direction of the outer odd step strictly exceeds the best
direction of the following step when the diameter directions are tied. -/
theorem odd_tied_square_gap {A B θ : ℝ} (hB : 0 < B) (hθ : 0 < θ)
    (hcap : 3 * θ / 2 ≤ π / 2) :
    cos (3*θ/2) ^ 2 * stretchSq A B (θ/2) <
      cos (θ/2) ^ 2 * stretchSq A B (3*θ/2) := by
  have drop : cos (3*θ/2) < cos (θ/2) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have lo : 0 ≤ cos (3*θ/2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hcap⟩
  have square : 0 < cos (θ/2) ^ 2 - cos (3*θ/2) ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ lo (lo.trans drop.le)).mpr drop)
  rw [← sub_pos, crossed_stretch_difference]
  exact mul_pos (sq_pos_of_pos hB) square

theorem stretchSq_nonnegative {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (x : ℝ) :
    0 ≤ stretchSq A B x := by
  have gap : 0 ≤ A^2-B^2 := sub_nonneg.mpr ((sq_le_sq₀ hB (hB.trans hBA)).mpr hBA)
  exact add_nonneg (sq_nonneg B) (mul_nonneg gap (sq_nonneg _))

theorem odd_tied_chords {A B θ : ℝ} (hB : 0 < B) (hBA : B ≤ A) (hθ : 0 < θ)
    (hcap : 3*θ/2 ≤ π/2) :
    2*cos (3*θ/2)*sqrt (stretchSq A B (θ/2)) <
      2*cos (θ/2)*sqrt (stretchSq A B (3*θ/2)) := by
  have cy : 0 ≤ cos (3*θ/2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hcap⟩
  have cx : 0 ≤ cos (θ/2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith⟩
  apply (sq_lt_sq₀ (mul_nonneg (mul_nonneg (by norm_num) cy) (sqrt_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) cx) (sqrt_nonneg _))).mp
  have clear (k u : ℝ) (hu : 0 ≤ u) : (2*k*sqrt u)^2=4*(k^2*u) := by
    rw [mul_pow,sq_sqrt hu]
    ring
  rw [clear _ _ (stretchSq_nonnegative hB.le hBA _),clear _ _ (stretchSq_nonnegative hB.le hBA _)]
  exact mul_lt_mul_of_pos_left (odd_tied_square_gap hB hθ hcap) (by norm_num)

end Erdos132.AffineHull
#print axioms Erdos132.AffineHull.crossed_stretch_difference
#print axioms Erdos132.AffineHull.odd_tied_square_gap
#print axioms Erdos132.AffineHull.odd_tied_chords
