import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A conditional approximation bound for the centered length-five equation

This is a necessary analytic condition. It does not prove the LCM conjecture,
the defect reduction, irrationality, or continued-fraction completeness.
-/

noncomputable section

namespace JSP550CenteredFive

def normalized (z : ℝ) : ℝ := (1-z) * (1-4*z)

def centered (x : ℝ) : ℝ := x * (x^2-1) * (x^2-4)

theorem normalized_lower {z : ℝ} (hz : 0 < z) (hzhi : z ≤ 1/9) :
    (1 - 6*z/5)^5 < normalized z := by
  let t := 1-9*z
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hi : normalized z - (1-6*z/5)^5 =
      z/84375 * (32*t^4 + 1072*t^3 + 14592*t^2 + 64972*t + 3707) := by
    dsimp [normalized, t]
    ring
  have hp : 0 < z/84375 *
      (32*t^4 + 1072*t^3 + 14592*t^2 + 64972*t + 3707) := by positivity
  linarith

theorem normalized_strictAnti {w z : ℝ} (hw : 0 < w) (hwz : w < z)
    (hzhi : z ≤ 1/9) : normalized z < normalized w := by
  have hi : normalized w - normalized z = (z-w)*(5-4*z-4*w) := by
    dsimp [normalized]
    ring
  have hp : 0 < (z-w)*(5-4*z-4*w) := mul_pos (by linarith) (by linarith)
  linarith

theorem normalized_lt_one {w : ℝ} (hw : 0 < w) (hwhi : w ≤ 1/9) :
    normalized w < 1 := by
  have hi : 1-normalized w = w*(5-4*w) := by dsimp [normalized]; ring
  have hp : 0 < w*(5-4*w) := mul_pos hw (by linarith)
  linarith

/-- The abstract normalized equation yields a uniform quadratic error bound. -/
theorem approximation_of_normalized_equation {z w r α : ℝ}
    (hz : 0 < z) (hzhi : z ≤ 1/9) (hw : 0 < w) (hwz : w < z)
    (hr : 0 < r) (hα : 0 < α) (hαhi : α < 5/3)
    (heq : r^5 * normalized w = α^5 * normalized z) :
    0 < α-r ∧ α-r < 2*z := by
  have hcut : 0 < 1-6*z/5 := by linarith
  have hlow := normalized_lower hz hzhi
  have hFz : 0 < normalized z := (pow_pos hcut 5).trans hlow
  have hFzw := normalized_strictAnti hw hwz hzhi
  have hFw : 0 < normalized w := hFz.trans hFzw
  have hFw1 := normalized_lt_one hw (le_of_lt hwz |>.trans hzhi)
  have hα5 : 0 < α^5 := pow_pos hα 5
  have hr5 : 0 < r^5 := pow_pos hr 5
  have hpowup : r^5 < α^5 := by
    have hm := mul_lt_mul_of_pos_left hFzw hα5
    rw [← heq] at hm
    exact (mul_lt_mul_iff_left₀ hFw).mp hm
  have hrα : r < α := lt_of_pow_lt_pow_left₀ 5 (le_of_lt hα) hpowup
  have hpowlo : (α*(1-6*z/5))^5 < r^5 := by
    calc
      (α*(1-6*z/5))^5 = α^5 * (1-6*z/5)^5 := mul_pow _ _ _
      _ < α^5 * normalized z := mul_lt_mul_of_pos_left hlow hα5
      _ = r^5 * normalized w := heq.symm
      _ < r^5 := by simpa using mul_lt_mul_of_pos_left hFw1 hr5
  have hrlow : α*(1-6*z/5) < r :=
    lt_of_pow_lt_pow_left₀ 5 (le_of_lt hr) hpowlo
  constructor
  · linarith
  · have hp : 0 < z*(5/3-α) := mul_pos hz (by linarith)
    nlinarith

theorem centered_eq_normalized {x : ℝ} (hx : x ≠ 0) :
    centered x = x^5 * normalized (1/x^2) := by
  dsimp [centered, normalized]
  field_simp [hx]

/-- All real positive solutions of the centered equation satisfy the error
bound. In particular the smallest natural center `n+3=3` is included. -/
theorem centered_five_approximation {x y α : ℝ}
    (hx : 3 ≤ x) (hxy : x < y) (hα : 0 < α) (hαhi : α < 5/3)
    (heq : centered y = α^5 * centered x) :
    0 < α-y/x ∧ α-y/x < 2/x^2 := by
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hyne : y ≠ 0 := ne_of_gt hypos
  have hx2 : 0 < x^2 := pow_pos hxpos 2
  have hy2 : 0 < y^2 := pow_pos hypos 2
  have hz : 0 < 1/x^2 := div_pos (by norm_num) hx2
  have hw : 0 < 1/y^2 := div_pos (by norm_num) hy2
  have hzhi : 1/x^2 ≤ (1:ℝ)/9 := by
    apply (div_le_div_iff₀ hx2 (by norm_num : (0:ℝ)<9)).mpr
    nlinarith
  have hwz : 1/y^2 < 1/x^2 := by
    apply (div_lt_div_iff₀ hy2 hx2).mpr
    nlinarith [mul_pos (sub_pos.mpr hxy) (show 0<y+x by linarith)]
  have hr : 0 < y/x := div_pos hypos hxpos
  have hpoly : y^5 * normalized (1/y^2) =
      α^5 * (x^5 * normalized (1/x^2)) := by
    simpa only [centered_eq_normalized hxne, centered_eq_normalized hyne] using heq
  have hnorm : (y/x)^5 * normalized (1/y^2) = α^5 * normalized (1/x^2) := by
    calc
      (y/x)^5 * normalized (1/y^2) =
          (y^5 * normalized (1/y^2))/x^5 := by rw [div_pow]; ring
      _ = (α^5 * (x^5 * normalized (1/x^2)))/x^5 := by rw [hpoly]
      _ = α^5 * normalized (1/x^2) := by field_simp [hxne]
  have h := approximation_of_normalized_equation hz hzhi hw hwz hr hα hαhi hnorm
  simpa only [mul_one_div] using h

#print axioms normalized_lower
#print axioms centered_five_approximation

end JSP550CenteredFive
