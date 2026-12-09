import W863SimplexFTC
import W863SimplexReindex
import W863FacetEvaluation
import Mathlib.Tactic.Ring

/-! # Stokes' theorem in the registered affine coordinates of a simplex

The proof integrates each signed coordinate derivative along its fibers. All
upper endpoints lie on face zero. Its affine changes of variables preserve
Lebesgue measure, so their contributions can be summed inside one integral. -/

namespace W863AffineStokes

open MeasureTheory
open OMA.S_wp_hodge_conjecture (Param AmbientForm)
open W863CoordinateExterior W863SimplexSlice W863SimplexFTC W863SimplexFaces
open scoped BigOperators
local notation "Δᵃ" => OMA.S_wp_hodge_conjecture.stdSimplex

noncomputable def faceIntegral {j : ℕ} (β : AmbientForm (Param (j+1)) j) (d : Fin (j+2)) : ℂ :=
  ∫ u in Δᵃ j, β (faceAffine d u) (fun a : Fin j => fderiv ℝ (faceAffine d) u (axis a))

private theorem continuous_face {j : ℕ} (d : Fin (j+2)) : Continuous (faceAffine d) :=
  continuous_iff_continuousAt.mpr fun u => (W863FacetDerivative.face_hasFDerivAt d u).continuousAt

private theorem continuous_upper {j : ℕ} (i : Fin (j+1)) :
    Continuous (fun u : Param j => Fin.insertNth (α := fun _ : Fin (j+1) => ℝ) i (height u) u) := by
  have eq : (fun u : Param j => Fin.insertNth (α := fun _ : Fin (j+1) => ℝ) i (height u) u) =
      faceAffine (0 : Fin (j+2)) ∘ W863SimplexReindex.act 1 (W863SimplexReindex.place i) :=
    funext fun u => (W863SimplexReindex.lift_place i u).symm
  rw [eq]
  exact (continuous_face _).comp (W863SimplexReindex.continuous_act _)

private theorem signed_integral {d r : ℕ} (f : Fin r → Param d → ℂ)
    (h : ∀ i, IntegrableOn (f i) (Δᵃ d)) :
    (∫ u in Δᵃ d, ∑ i : Fin r, (-1 : ℂ)^i.val * f i u) =
      ∑ i : Fin r, (-1 : ℂ)^i.val * (∫ u in Δᵃ d, f i u) := by
  calc
    _ = ∑ i : Fin r, ∫ u in Δᵃ d, (-1 : ℂ)^i.val * f i u :=
      integral_finsetSum Finset.univ fun i _ =>
        (show Integrable (f i) (volume.restrict (Δᵃ d)) from h i).const_mul _
    _ = _ := Finset.sum_congr rfl fun i _ => integral_const_mul _ _

private theorem lower_integral {j : ℕ} (β : AmbientForm (Param (j+1)) j) (i : Fin (j+1)) :
    faceIntegral β i.succ = ∫ u in Δᵃ j, coefficient β i (i.insertNth 0 u) := by
  unfold faceIntegral
  apply setIntegral_congr_fun (closed_domain j).measurableSet
  intro u _
  exact W863FacetEvaluation.lower β i (faceAffine i.succ u) u

private theorem top_integral {j : ℕ} (β : AmbientForm (Param (j+1)) j)
    (hc : ∀ i, ContDiff ℝ 1 (coefficient β i)) :
    faceIntegral β 0 = ∑ i : Fin (j+1),
      (-1 : ℂ)^i.val * (∫ u in Δᵃ j, coefficient β i (faceAffine (0 : Fin (j+2)) u)) := by
  calc
    _ = ∫ u in Δᵃ j, ∑ i : Fin (j+1), (-1 : ℂ)^i.val * coefficient β i (faceAffine 0 u) := by
      unfold faceIntegral
      apply setIntegral_congr_fun (closed_domain j).measurableSet
      intro u _
      exact W863FacetEvaluation.upper β (faceAffine 0 u) u
    _ = _ := signed_integral _ fun i =>
      ((hc i).continuous.comp (continuous_face _)).continuousOn.integrableOn_compact (compact_domain j)

private theorem coordinate_boundary {j : ℕ} (β : AmbientForm (Param (j+1)) j)
    (i : Fin (j+1)) (hc : ContDiff ℝ 1 (coefficient β i)) :
    (∫ z in Δᵃ (j+1), partialDerivative (coefficient β i) i z) =
      (∫ u in Δᵃ j, coefficient β i (faceAffine (0 : Fin (j+2)) u)) - faceIntegral β i.succ := by
  have up : IntegrableOn (fun u : Param j => coefficient β i (Fin.insertNth (α := fun _ : Fin (j+1) => ℝ) i (height u) u)) (Δᵃ j) :=
    (hc.continuous.comp (continuous_upper i)).continuousOn.integrableOn_compact (compact_domain j)
  have down : IntegrableOn (fun u : Param j => coefficient β i (i.insertNth 0 u)) (Δᵃ j) :=
    (hc.continuous.comp (continuous_face i.succ)).continuousOn.integrableOn_compact (compact_domain j)
  rw [integral_coordinate_derivative i (coefficient β i) hc, integral_sub up down, ← lower_integral β i]
  exact congrArg (fun v : ℂ => v - faceIntegral β i.succ)
    (W863SimplexReindex.integral_upper i (coefficient β i))

/-- Stokes' identity requires differentiability of the form and continuous first derivatives
of the particular coefficients used in the integral. This form of the hypotheses applies
directly to pullbacks by smooth simplex parametrizations. -/
theorem affine_stokes_of_coefficients {j : ℕ} (β : AmbientForm (Param (j+1)) j)
    (hd : ∀ x, DifferentiableAt ℝ β x) (hc : ∀ i, ContDiff ℝ 1 (coefficient β i)) :
    (∫ x in Δᵃ (j+1), extDeriv β x axis) =
      ∑ d : Fin (j+2), (-1 : ℂ)^d.val * faceIntegral β d := by
  let top (i : Fin (j+1)) := ∫ u in Δᵃ j, coefficient β i (faceAffine (0 : Fin (j+2)) u)
  have first : faceIntegral β 0 = ∑ i : Fin (j+1), (-1 : ℂ)^i.val * top i :=
    top_integral β hc
  have boundary : (∑ d : Fin (j+2), (-1 : ℂ)^d.val * faceIntegral β d) =
      faceIntegral β 0 + ∑ i : Fin (j+1), (-1 : ℂ)^(i.val+1) * faceIntegral β i.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  calc
    _ = ∫ x in Δᵃ (j+1), ∑ i : Fin (j+1), (-1 : ℂ)^i.val * partialDerivative (coefficient β i) i x := by
      apply setIntegral_congr_fun (closed_domain _).measurableSet
      exact fun x _ => extDeriv_coordinate_mul β x (hd x)
    _ = ∑ i : Fin (j+1), (-1 : ℂ)^i.val * (∫ x in Δᵃ (j+1), partialDerivative (coefficient β i) i x) :=
      signed_integral _ fun i =>
        (continuous_coordinate_derivative i _ (hc i)).continuousOn.integrableOn_compact (compact_domain _)
    _ = ∑ i : Fin (j+1), (-1 : ℂ)^i.val * (top i - faceIntegral β i.succ) :=
      Finset.sum_congr rfl fun i _ => congrArg (fun c : ℂ => (-1 : ℂ)^i.val * c)
        (coordinate_boundary β i (hc i))
    _ = (∑ i : Fin (j+1), (-1 : ℂ)^i.val * top i) +
        ∑ i : Fin (j+1), (-1 : ℂ)^(i.val+1) * faceIntegral β i.succ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    _ = _ := by rw [← first, boundary]

theorem affine_stokes {j : ℕ} (β : AmbientForm (Param (j+1)) j) (hβ : ContDiff ℝ 1 β) :
    (∫ x in Δᵃ (j+1), extDeriv β x axis) =
      ∑ d : Fin (j+2), (-1 : ℂ)^d.val * faceIntegral β d :=
  affine_stokes_of_coefficients β (hβ.differentiable one_ne_zero) (contDiff_coefficient hβ)

end W863AffineStokes
