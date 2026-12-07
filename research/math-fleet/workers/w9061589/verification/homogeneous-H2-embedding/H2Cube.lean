import UnitCubeLp
import SobolevEstimate

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace W589

/-- A homogeneous three-dimensional Sobolev estimate. -/
theorem cube_h2_embedding {w : Space → Space} (hw : ContDiff ℝ ∞ w) {y : Space} (hy : y ∈ cube) :
    ‖w y‖ ≤ (16 + Real.sqrt 3) * Real.sqrt (∫ x in cube,
      ‖w x‖^2 + ‖fderiv ℝ w x‖^2 + ‖iteratedFDeriv ℝ 2 w x‖^2) := by
  let f := fun x : Space => ‖w x‖
  let g := fun x : Space => ‖fderiv ℝ w x‖
  let h := fun x : Space => ‖iteratedFDeriv ℝ 2 w x‖
  let Q := fun x : Space => (f x)^2 + (g x)^2 + (h x)^2
  have cf : Continuous f := hw.continuous.norm
  have cg : Continuous g := (hw.continuous_fderiv (by simp)).norm
  have ch : Continuous h := ((contDiff_infty.1 hw 2).continuous_iteratedFDeriv').norm
  have cQ : Continuous Q := ((cf.pow 2).add (cg.pow 2)).add (ch.pow 2)
  have iQ : IntegrableOn Q cube := cQ.continuousOn.integrableOn_compact cube_compact
  have root_bound (v : Space → ℝ) (cv : Continuous v) (hv : ∀ x, (v x)^2 ≤ Q x) :
      Real.sqrt (∫ x in cube, (v x)^2) ≤ Real.sqrt (∫ x in cube, Q x) := by
    apply Real.sqrt_le_sqrt
    apply integral_mono ((cv.pow 2).continuousOn.integrableOn_compact cube_compact) iQ
    exact hv
  have hf := (cube_holder_two cf (fun _ => norm_nonneg _) ⟨y,hy⟩).trans
    (root_bound f cf (fun x => by dsimp [Q]; nlinarith [sq_nonneg (g x),sq_nonneg (h x)]))
  have hg := (cube_holder_two cg (fun _ => norm_nonneg _) ⟨y,hy⟩).trans
    (root_bound g cg (fun x => by dsimp [Q]; nlinarith [sq_nonneg (f x),sq_nonneg (h x)]))
  have hh := (cube_five_thirds_le_two ch (fun _ => norm_nonneg _) ⟨y,hy⟩).trans
    (root_bound h ch (fun x => by dsimp [Q]; nlinarith [sq_nonneg (f x),sq_nonneg (g x)]))
  have hsob := cube_sobolev hw hy
  change ‖w y‖ ≤ (∫ x in cube, f x + Real.sqrt 3*g x) +
      15*(∫ x in cube, (h x)^(5/3:ℝ))^(3/5:ℝ) at hsob
  have ifun : IntegrableOn f cube := cf.continuousOn.integrableOn_compact cube_compact
  have igfun : IntegrableOn (fun x : Space => Real.sqrt 3 * g x) cube :=
    ((continuous_const.mul cg : Continuous (fun x : Space => Real.sqrt 3 * g x))).continuousOn.integrableOn_compact cube_compact
  have split : (∫ x in cube, f x + Real.sqrt 3 * g x) =
      (∫ x in cube, f x) + Real.sqrt 3 * (∫ x in cube, g x) := by
    calc
      _ = (∫ x in cube, f x) + (∫ x in cube, Real.sqrt 3 * g x) :=
        integral_add (μ := volume.restrict cube) (f := f)
          (g := fun x : Space => Real.sqrt 3 * g x) ifun igfun
      _ = _ := by rw [integral_const_mul]
  rw [split] at hsob
  change ‖w y‖ ≤ (16+Real.sqrt 3)*Real.sqrt (∫ x in cube, Q x)
  linarith [mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg 3)]

end W589

#print axioms W589.cube_h2_embedding
