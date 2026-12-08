import CoarseStationaryPhase
import OscillatoryTail

/-!
A monotone first derivative separated from zero gives the oscillatory
tail bound 4/(U lam). A stationary point with |f''| ≥ μ supplies the
separation lam = μ r outside a radius r.
-/

namespace Fleet687.ClassicalPairs
open Set MeasureTheory Topology

theorem first_derivative_integral (f d dd : ℝ → ℝ) {a b U lam : ℝ}
    (ab : a ≤ b) (hU : 0<U) (hlam : 0<lam)
    (df : ∀ x ∈ uIcc a b, HasDerivAt f (d x) x)
    (ddf : ∀ x ∈ uIcc a b, HasDerivAt d (dd x) x)
    (cont : ContinuousOn dd (uIcc a b)) (sep : ∀ x ∈ uIcc a b, lam ≤ |d x|)
    (sign : (∀ x ∈ uIcc a b, 0 ≤ dd x) ∨ (∀ x ∈ uIcc a b, dd x ≤ 0)) :
    ‖∫ x in a..b, cisPhase (U*f x)‖ ≤ 4/(U*lam) := by
  let E := fun x ↦ cisPhase (U*f x)
  have nz (x : ℝ) (hx : x ∈ uIcc a b) : d x ≠ 0 :=
    abs_pos.mp (hlam.trans_le (sep x hx))
  have cd : ContinuousOn d (uIcc a b) := fun x hx ↦ (ddf x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn (fun x ↦ -dd x/(d x)^2) (uIcc a b) :=
    cont.neg.div (cd.pow 2) (fun x hx ↦ pow_ne_zero _ (nz x hx))
  have de (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt E ((Complex.I*((U*d x:ℝ):ℂ))*E x) x := by
    convert (((df x hx).const_mul U).ofReal_comp.const_mul Complex.I).cexp using 1 <;>
      simp [E,cisPhase] <;> ring
  have dw (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y ↦ (d y)⁻¹) (-dd x/(d x)^2) x := (ddf x hx).inv (nz x hx)
  have compat (x : ℝ) (hx : x ∈ uIcc a b) :
      (((d x)⁻¹:ℝ):ℂ)*((Complex.I*((U*d x:ℝ):ℂ))*E x) = (Complex.I*(U:ℂ))*E x := by
    have dx : (d x:ℂ) ≠ 0 := by exact_mod_cast nz x hx
    push_cast
    field_simp [dx] <;> ring
  have uniform (x : ℝ) (hx : x ∈ uIcc a b) : |(d x)⁻¹| ≤ 1/lam := by
    rw [abs_inv,←one_div]
    exact one_div_le_one_div_of_le hlam (sep x hx)
  have units (x : ℝ) (_hx : x ∈ uIcc a b) : ‖E x‖=1 := by
    unfold E cisPhase
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have slopeSign : (∀ x ∈ uIcc a b, 0 ≤ -dd x/(d x)^2) ∨
      (∀ x ∈ uIcc a b, -dd x/(d x)^2 ≤ 0) := by
    rcases sign with pos | neg
    · exact Or.inr (fun x hx ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pos x hx)) (sq_nonneg _))
    · exact Or.inl (fun x hx ↦ div_nonneg (neg_nonneg.mpr (neg x hx)) (sq_nonneg _))
  calc
    _ ≤ 4*(1/lam)/U := oscillatory_tail E _ _ _ ab hU de dw cv compat units uniform slopeSign
    _ = _ := by field_simp [hU.ne',hlam.ne'] <;> ring

theorem stationary_derivative_separation (d dd : ℝ → ℝ) {x y μ : ℝ}
    (xy : x ≤ y)
    (ddf : ∀ z ∈ Icc x y, HasDerivAt d (dd z) z)
    (lower : ∀ z ∈ Icc x y, μ ≤ |dd z|) :
    μ*(y-x) ≤ |d y-d x| := by
  rcases xy.eq_or_lt with rfl | lt
  · simp
  obtain ⟨z,hz,slope⟩ := exists_hasDerivAt_eq_slope d dd lt
    (fun t ht ↦ (ddf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ ddf t ⟨ht.1.le,ht.2.le⟩)
  have eq := (eq_div_iff (sub_ne_zero.mpr lt.ne')).mp slope
  rw [← eq,abs_mul,abs_of_nonneg (sub_nonneg.mpr lt.le)]
  exact mul_le_mul_of_nonneg_right (lower z ⟨hz.1.le,hz.2.le⟩) (sub_nonneg.mpr lt.le)

#print axioms first_derivative_integral
#print axioms stationary_derivative_separation
end Fleet687.ClassicalPairs
