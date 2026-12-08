import CoarseStationaryPhase
import OscillatoryTail

/-!
A finite Fresnel coefficient suffices for the B-transform. Giving each
stationary point the same radius in its own quadratic coordinate makes
the coefficient independent of the Fourier frequency.
-/

namespace Fleet687.ClassicalPairs
open Set MeasureTheory Topology

private theorem cisPhase_norm (x : ℝ) : ‖cisPhase x‖=1 := by
  unfold cisPhase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem cisPhase_add (x y : ℝ) : cisPhase (x+y)=cisPhase x*cisPhase y := by
  unfold cisPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def fresnelBlock (s R : ℝ) : ℂ := ∫ x in -R..R, cisPhase (s*x^2/2)

private theorem fresnel_tail {s R : ℝ} (sign : s=1 ∨ s= -1) (hR : 1 ≤ R) :
    ‖∫ x in 1..R, cisPhase (s*x^2/2)‖ ≤ 4 := by
  let E := fun x : ℝ ↦ cisPhase (s*x^2/2)
  have hpos (x : ℝ) (hx : x ∈ uIcc 1 R) : 0<x := by
    rw [uIcc_of_le hR] at hx
    linarith [hx.1]
  have dE (x : ℝ) (_hx : x ∈ uIcc 1 R) :
      HasDerivAt E ((Complex.I*((s*x:ℝ):ℂ))*E x) x := by
    have d : HasDerivAt (fun y : ℝ ↦ s*y^2/2) (s*x) x := by
      convert (((hasDerivAt_id x).pow 2).const_mul s).div_const 2 using 1 <;> simp <;> ring
    convert (d.ofReal_comp.const_mul Complex.I).cexp using 1 <;>
      simp [E,cisPhase] <;> ring
  have dw (x : ℝ) (hx : x ∈ uIcc 1 R) :
      HasDerivAt (fun y ↦ s/y) (-s/x^2) x := by
    convert (hasDerivAt_const x s).div (hasDerivAt_id x) (hpos x hx).ne' using 1 <;> simp <;> ring
  have cv : ContinuousOn (fun x : ℝ ↦ -s/x^2) (uIcc 1 R) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn (fun x hx ↦ (pow_ne_zero _ (hpos x hx).ne'))
  have compat (x : ℝ) (hx : x ∈ uIcc 1 R) :
      ((s/x:ℝ):ℂ)*((Complex.I*((s*x:ℝ):ℂ))*E x) = (Complex.I*(1:ℂ))*E x := by
    have cx : (x:ℂ)≠0 := by exact_mod_cast (hpos x hx).ne'
    rcases sign with rfl | rfl <;> push_cast <;> field_simp [cx] <;> ring
  have sw (x : ℝ) (hx : x ∈ uIcc 1 R) : |s/x| ≤ 1 := by
    have xp := hpos x hx
    rw [uIcc_of_le hR] at hx
    rw [abs_div,abs_of_pos xp,(show |s|=1 by rcases sign with rfl | rfl <;> norm_num)]
    exact (div_le_iff₀ xp).2 (by linarith [hx.1])
  have oneSign : (∀ x ∈ uIcc 1 R, 0 ≤ -s/x^2) ∨ (∀ x ∈ uIcc 1 R, -s/x^2 ≤ 0) := by
    rcases sign with rfl | rfl
    · right
      intro x hx
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
    · left
      intro x hx
      positivity
  simpa [E] using oscillatory_tail E (fun x ↦ (Complex.I*((s*x:ℝ):ℂ))*E x)
    (fun x ↦ s/x) (fun x ↦ -s/x^2) hR (by norm_num : (0:ℝ)<1) dE dw cv
    (by simpa using compat) (fun x _ ↦ cisPhase_norm _) sw oneSign

theorem fresnelBlock_bound {s R : ℝ} (sign : s=1 ∨ s= -1) (hR : 1 ≤ R) :
    ‖fresnelBlock s R‖ ≤ 10 := by
  let E := fun x : ℝ ↦ cisPhase (s*x^2/2)
  have c : Continuous E := by unfold E cisPhase; fun_prop
  have central : ‖∫ x in (0:ℝ)..1, E x‖ ≤ 1 := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (C:=1) (f:=E) (fun x _ ↦ (cisPhase_norm _).le)
  have right : ‖∫ x in (0:ℝ)..R, E x‖ ≤ 5 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 1)
      (c.intervalIntegrable 1 R)]
    have tail : ‖∫ x in 1..R, E x‖ ≤ 4 := fresnel_tail sign hR
    exact (norm_add_le _ _).trans (by linarith)
  have even : (∫ x in -R..0, E x) = ∫ x in 0..R, E x := by
    simpa [E] using (intervalIntegral.integral_comp_neg (a:=0) (b:=R) E).symm
  change ‖∫ x in -R..R, E x‖ ≤ 10
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (-R) 0)
    (c.intervalIntegrable 0 R),even]
  exact (norm_add_le _ _).trans (by linarith)

theorem quadratic_rescale (z θ s R : ℝ) {c : ℝ} (hc : 0<c) :
    (∫ x in z-R/c..z+R/c, cisPhase (θ+s*(c*(x-z))^2/2)) =
      cisPhase θ * ((c⁻¹:ℝ) • fresnelBlock s R) := by
  let E := fun y : ℝ ↦ cisPhase (s*y^2/2)
  have transform := intervalIntegral.integral_comp_mul_sub (a:=z-R/c) (b:=z+R/c) E hc.ne' (c*z)
  rw [show c*(z-R/c)-c*z= -R by field_simp [hc.ne'] <;> ring,
      show c*(z+R/c)-c*z=R by field_simp [hc.ne'] <;> ring] at transform
  calc
    _ = ∫ x in z-R/c..z+R/c, cisPhase θ*E (c*x-c*z) := by
      apply intervalIntegral.integral_congr
      intro x _
      rw [cisPhase_add]
      simp only [E,mul_sub]
    _ = cisPhase θ * (∫ x in z-R/c..z+R/c, E (c*x-c*z)) :=
      intervalIntegral.integral_const_mul _ _
    _ = _ := by rw [transform]; rfl

#print axioms fresnelBlock_bound
#print axioms quadratic_rescale
end Fleet687.ClassicalPairs
