import W863ConeCoordinates
import W863SmoothFacePeriod

/-! A smooth cone based at p on every registered smooth simplex in a convex
set. The radial weight vanishes on a neighborhood of the apex, and a globally
positive denominator supplies the global smooth extension required upstream.
The usual continuous chart cone is present in the upstream R2.H1.R1 reduction.
This construction controls smoothness and all the registered faces. -/

namespace W863SmoothCone

open OMA.S_wp_hodge_conjecture W863SimplexInterior W863SimplexFaces W863ConeCoordinates
open scoped BigOperators ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem extension_contDiff {j : ℕ} (s : Simplex j E) (r : ℕ) :
    ContDiff ℝ r (simplexExtension s) := by
  classical
  by_cases hs : IsSmoothSimplex s
  · rw [simplexExtension, dif_pos hs]
    exact hs.choose_spec.1 r
  · rw [simplexExtension, dif_neg hs]
    exact contDiff_const

theorem extension_apply {j : ℕ} (s : Simplex j E) (hs : IsSmoothSimplex s) (t : BarySimplex j) :
    simplexExtension s (affine t) = s t := by
  rw [simplexExtension, dif_pos hs]
  exact hs.choose_spec.2 t

noncomputable def parametrization {j : ℕ} (p : E) (s : Simplex j E) (u : Param (j+1)) : E :=
  (1 - weight (mass u)) • p + weight (mass u) • simplexExtension s (direction u)

theorem smooth_parametrization {j : ℕ} (p : E) (s : Simplex j E) (r : ℕ) :
    ContDiff ℝ r (parametrization p s) := by
  have hw := (contDiff_weight r).comp (contDiff_mass j r)
  exact ((contDiff_const.sub hw).smul contDiff_const).add
    (hw.smul ((extension_contDiff s r).comp (contDiff_direction j r)))

noncomputable def cone {j : ℕ} (p : E) (s : Simplex j E) : Simplex (j+1) E :=
  ⟨fun t => parametrization p s (affine t),
    (smooth_parametrization p s 0).continuous.comp
      (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)⟩

theorem smooth_cone {j : ℕ} (p : E) (s : Simplex j E) : IsSmoothSimplex (cone p s) :=
  ⟨parametrization p s, smooth_parametrization p s, fun _ => rfl⟩

theorem cone_low {j : ℕ} (p : E) (s : Simplex j E) (t : BarySimplex (j+1))
    (h : mass (affine t) ≤ 1/2) : cone p s t = p := by
  change parametrization p s (affine t) = p
  simp [parametrization, weight_zero h]

theorem cone_high {j : ℕ} (p : E) (s : Simplex j E) (hs : IsSmoothSimplex s)
    (t : BarySimplex (j+1)) (h : 1/2 < mass (affine t)) :
    cone p s t = (1-weight (mass (affine t))) • p +
      weight (mass (affine t)) • s (normalized t (by linarith)) := by
  change parametrization p s (affine t) = _
  rw [parametrization, direction_eq t h, extension_apply s hs]

theorem stays_in {j : ℕ} {X : Set E} (conv : Convex ℝ X) (p : E) (hp : p ∈ X)
    (s : Simplex j E) (hs : IsSmoothSimplex s) (inside : ∀ t, s t ∈ X)
    (t : BarySimplex (j+1)) : cone p s t ∈ X := by
  by_cases low : mass (affine t) ≤ 1/2
  · rwa [cone_low p s t low]
  · rw [cone_high p s hs t (lt_of_not_ge low)]
    exact conv hp (inside _) (sub_nonneg.mpr (weight_le_one _)) (weight_nonneg _)
      (sub_add_cancel _ _)

theorem face_zero {j : ℕ} (p : E) (s : Simplex j E) (hs : IsSmoothSimplex s) :
    simplexFace (cone p s) 0 = s := by
  apply ContinuousMap.ext
  intro t
  let T := _root_.stdSimplex.map (0 : Fin (j+2)).succAbove t
  change cone p s T = s t
  have h1 : mass (affine T) = 1 := mass_face_zero t
  have active : 1/2 < mass (affine T) := by rw [h1]; norm_num
  rw [cone_high p s hs T active, normalized_zero t]
  simp [h1, weight_one]

theorem face_succ {j : ℕ} (p : E) (s : Simplex (j+1) E) (hs : IsSmoothSimplex s)
    (i : Fin (j+2)) : simplexFace (cone p s) i.succ = cone p (simplexFace s i) := by
  apply ContinuousMap.ext
  intro t
  let T := _root_.stdSimplex.map i.succ.succAbove t
  change cone p s T = cone p (simplexFace s i) t
  have hmass : mass (affine T) = mass (affine t) := mass_face_succ i t
  by_cases low : mass (affine t) ≤ 1/2
  · rw [cone_low p s T (hmass.le.trans low), cone_low p (simplexFace s i) t low]
  · have h := lt_of_not_ge low
    have hT : 1/2 < mass (affine T) := by simpa only [hmass] using h
    have sf := W863SmoothFacePeriod.smooth_face s hs i
    calc
      _ = (1-weight (mass (affine T))) • p + weight (mass (affine T)) •
            s (normalized T (by linarith)) := cone_high p s hs T hT
      _ = (1-weight (mass (affine t))) • p + weight (mass (affine t)) •
            s (_root_.stdSimplex.map i.succAbove (normalized t (by linarith))) := by
        rw [normalized_succ i t (by linarith) (by linarith), hmass]
      _ = _ := (cone_high p (simplexFace s i) sf t h).symm

end W863SmoothCone
