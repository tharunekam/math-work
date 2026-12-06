import W863SimplexFaces
import W863FacetDerivative
import W863SimplexSlice
import W863CoordinateExterior
import Mathlib.Analysis.Convex.Measure

/-! Periods of smooth faces in the registered integration coordinates. The
extension-independent integral is the argument of AscentSB, Audit.lean lines
175–219 at 1e79be8f4a9373432247a69fae3748a59f9046b6. We use the pointwise
germ comparison and then compute the pullback along each actual simplexFace. -/

namespace W863SmoothFacePeriod

open OMA.S_wp_hodge_conjecture
open W863SimplexInterior W863SimplexFaces W863FacetDerivative W863CoordinateExterior
open MeasureTheory
open scoped BigOperators ContDiff
local notation "Δᵃ" => OMA.S_wp_hodge_conjecture.stdSimplex

theorem convex_domain (j : ℕ) : Convex ℝ (Δᵃ j) := by
  intro u hu v hv a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i))
  · change (∑ i, (a * u i + b * v i)) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu.2 ha)
        (mul_le_mul_of_nonneg_left hv.2 hb)
      _ = 1 := by simpa only [mul_one] using hab

/-- Once the simplex is smooth, any globally defined agreeing parametrization
has the same values and derivatives almost everywhere on the integration domain. -/
theorem eval_extension {n j : ℕ} (form : AmbientForm (HSpace n) j)
    (s : Simplex j (HSpace n)) (hs : IsSmoothSimplex s) (g : Param j → HSpace n)
    (agrees : ∀ t, g (affine t) = s t) :
    simplexPeriod form s = ∫ u in Δᵃ j, form (g u) (fun i => fderiv ℝ g u (axis i)) := by
  unfold simplexPeriod
  have ae : interior (Δᵃ j) =ᵐ[volume] Δᵃ j :=
    interior_ae_eq_of_null_frontier ((convex_domain j).addHaar_frontier volume)
  rw [← setIntegral_congr_set ae, ← setIntegral_congr_set ae]
  apply setIntegral_congr_fun isOpen_interior.measurableSet
  intro u hu
  obtain ⟨value, derivative⟩ := extension_derivative s hs g agrees hu
  simp only [value, derivative, axis]

theorem smooth_face_map {j : ℕ} (d : Fin (j+2)) (r : ℕ∞ω) :
    ContDiff ℝ r (faceAffine d) := by
  have eq : faceAffine d = fun v => linearPart d v + faceAffine d 0 :=
    funext fun v => sub_eq_iff_eq_add.mp (displacement d v)
  rw [eq]
  exact (linearPart d).contDiff.add contDiff_const

theorem smooth_face {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex (j+1) E) (hs : IsSmoothSimplex s) (d : Fin (j+2)) :
    IsSmoothSimplex (simplexFace s d) := by
  obtain ⟨g, hg, agree⟩ := hs
  exact ⟨g ∘ faceAffine d, fun r => (hg r).comp (smooth_face_map d r),
    extension_on_face s g agree d⟩

/-- Evaluate a face with the derivative of the original extension on the
increasing tuple of tangent axes of that face. -/
theorem eval_face {n j : ℕ} (form : AmbientForm (HSpace n) j)
    (s : Simplex (j+1) (HSpace n)) (d : Fin (j+2)) (g : Param (j+1) → HSpace n)
    (hg : ∀ r : ℕ, ContDiff ℝ r g) (agree : ∀ t, g (affine t) = s t) :
    simplexPeriod form (simplexFace s d) =
      ∫ u in Δᵃ j, form (g (faceAffine d u))
        (fun a => fderiv ℝ g (faceAffine d u) (fderiv ℝ (faceAffine d) u (axis a))) := by
  have hs : IsSmoothSimplex s := ⟨g, hg, agree⟩
  rw [eval_extension form _ (smooth_face s hs d) (g ∘ faceAffine d) (extension_on_face s g agree d)]
  apply setIntegral_congr_fun (W863SimplexSlice.closed_domain j).measurableSet
  intro u _
  have dg := (hg 1).differentiable one_ne_zero (faceAffine d u)
  have df := (face_hasFDerivAt d u).differentiableAt
  simp only [fderiv_comp u dg df, Function.comp_apply, ContinuousLinearMap.comp_apply]

end W863SmoothFacePeriod
