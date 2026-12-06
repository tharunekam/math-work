import W863SimplexFaces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! A smooth radial cone is constant near its apex. Its global coordinate
denominator stays positive even away from the simplex, and coincides with the
sum of the affine coordinates wherever the angular variable is used. -/

namespace W863ConeCoordinates

open OMA.S_wp_hodge_conjecture W863SimplexInterior W863SimplexFaces
open scoped BigOperators ContDiff

noncomputable def weight (s : ℝ) : ℝ := Real.smoothTransition (4*s-2)
noncomputable def blend (s : ℝ) : ℝ := Real.smoothTransition (4*s-1)
noncomputable def denominator (s : ℝ) : ℝ := 1 - blend s + blend s * s

theorem weight_nonneg (s : ℝ) : 0 ≤ weight s := Real.smoothTransition.nonneg _
theorem weight_le_one (s : ℝ) : weight s ≤ 1 := Real.smoothTransition.le_one _
theorem weight_zero {s : ℝ} (h : s ≤ 1/2) : weight s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem weight_one : weight 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

theorem denominator_pos (s : ℝ) : 0 < denominator s := by
  by_cases low : s ≤ 1/4
  · have b : blend s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [denominator, b]
  · have hs : 0 < s := by linarith
    have hb : 0 ≤ blend s := Real.smoothTransition.nonneg _
    have ht : blend s ≤ 1 := Real.smoothTransition.le_one _
    by_cases one : blend s = 1
    · simpa [denominator, one] using hs
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne ht one)) (mul_nonneg hb hs.le)

theorem denominator_eq {s : ℝ} (h : 1/2 ≤ s) : denominator s = s := by
  have b : blend s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [denominator, b]

theorem contDiff_weight (r : ℕ) : ContDiff ℝ r weight := by
  exact (Real.smoothTransition.contDiff (n := (r : ℕ∞))).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_denominator (r : ℕ) : ContDiff ℝ r denominator := by
  have h : ContDiff ℝ r blend := (Real.smoothTransition.contDiff (n := (r : ℕ∞))).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (contDiff_const.sub h).add (h.mul contDiff_id)

noncomputable def mass {j : ℕ} (u : Param (j+1)) : ℝ := ∑ i, u i

theorem contDiff_mass (j r : ℕ) : ContDiff ℝ r (@mass j) := by
  unfold mass
  fun_prop

noncomputable def direction {j : ℕ} (u : Param (j+1)) : Param j :=
  fun i => u i.succ / denominator (mass u)

theorem contDiff_direction (j r : ℕ) : ContDiff ℝ r (@direction j) := by
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_apply ℝ ℝ i.succ).div ((contDiff_denominator r).comp (contDiff_mass j r))
    (fun u => (denominator_pos (mass u)).ne')

/-- The normalized non-apex barycentric coordinates are used only with positive mass. -/
noncomputable def normalized {j : ℕ} (t : BarySimplex (j+1)) (h : 0 < mass (affine t)) :
    BarySimplex j :=
  ⟨fun i => t.val i.succ / mass (affine t),
    fun i => div_nonneg (t.property.1 i.succ) h.le, by
      rw [← Finset.sum_div]
      exact div_self h.ne'⟩

theorem direction_eq {j : ℕ} (t : BarySimplex (j+1)) (h : 1/2 < mass (affine t)) :
    direction (affine t) = affine (normalized t (by linarith)) := by
  funext i
  change _ / denominator (mass (affine t)) = _ / mass (affine t)
  rw [denominator_eq h.le]

theorem mass_insert {j : ℕ} (i : Fin (j+1)) (u : Param j) :
    mass (i.insertNth 0 u) = ∑ a, u a := by
  change (∑ a, i.insertNth 0 u a) = _
  rw [Fin.sum_univ_succAbove _ i]
  simp

theorem mass_face_zero {j : ℕ} (t : BarySimplex j) :
    mass (affine (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove t)) = 1 := by
  have h : affine (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove t) = t.val :=
    funext fun a => at_retained (0 : Fin (j+2)) t a
  rw [h]
  exact t.property.2

theorem normalized_zero {j : ℕ} (t : BarySimplex j)
    (h : 0 < mass (affine (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove t))) :
    normalized (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove t) h = t := by
  apply Subtype.ext
  funext a
  change (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove t).val a.succ / _ = t.val a
  rw [mass_face_zero, div_one]
  exact at_retained (0 : Fin (j+2)) t a

theorem mass_face_succ {j : ℕ} (i : Fin (j+2)) (t : BarySimplex (j+1)) :
    mass (affine (_root_.stdSimplex.map i.succ.succAbove t)) = mass (affine t) := by
  calc
    _ = mass (i.insertNth 0 (affine t)) := congrArg mass (affine_face_succ i t)
    _ = _ := mass_insert i (affine t)

theorem normalized_succ {j : ℕ} (i : Fin (j+2)) (t : BarySimplex (j+1))
    (h : 0 < mass (affine t))
    (h' : 0 < mass (affine (_root_.stdSimplex.map i.succ.succAbove t))) :
    normalized (_root_.stdSimplex.map i.succ.succAbove t) h' =
      _root_.stdSimplex.map i.succAbove (normalized t h) := by
  apply Subtype.ext
  funext b
  change affine (_root_.stdSimplex.map i.succ.succAbove t) b /
    mass (affine (_root_.stdSimplex.map i.succ.succAbove t)) = _
  rw [mass_face_succ, affine_face_succ]
  by_cases same : b = i
  · subst b
    simp [at_omitted]
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq same
    rw [at_retained]
    simp [normalized, affine]

end W863ConeCoordinates
