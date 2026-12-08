import StationaryApproximation

namespace Fleet687.ClassicalPairs
open Set MeasureTheory

/-- Every interior frequency uses the same Fresnel block. Only the positive
weight 1/sqrt(kappa) and the stationary value depend on that frequency. -/
theorem stationary_common_fresnel (f d dd : ℝ → ℝ) {a b z U μ M κ : ℝ}
    (up : 0 < U) (mp : 0 < μ) (nonneg : 0 ≤ M) (kp : 0 < κ)
    (left : a ≤ z-U^(-(2:ℝ)/5)/Real.sqrt κ) (right : z+U^(-(2:ℝ)/5)/Real.sqrt κ ≤ b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (ddf : ∀ x ∈ Icc a b, HasDerivAt d (dd x) x)
    (cdd : ContinuousOn dd (Icc a b))
    (negative : ∀ x ∈ Icc a b, dd x ≤ -μ) (stationary : d z=0)
    (curv : iteratedDeriv 2 f z = -κ)
    (smooth : ∀ x ∈ Icc a b, ContDiffAt ℝ 3 f x)
    (third : ∀ x ∈ Icc a b, |iteratedDeriv 3 f x| ≤ M) :
    ‖(∫ x in a..b, cisPhase (U*f x)) - cisPhase (U*f z) *
      (((Real.sqrt U * Real.sqrt κ)⁻¹:ℝ) • fresnelBlock (-1) (U^((1:ℝ)/10)))‖ ≤
      (M/(3*κ^2)+8*Real.sqrt κ/μ)*U^(-(3:ℝ)/5) := by
  let q := U^(-(2:ℝ)/5)
  let r := q/Real.sqrt κ
  let c := Real.sqrt U*Real.sqrt κ
  have sk := Real.sqrt_pos.2 kp
  have su := Real.sqrt_pos.2 up
  have qp : 0 < q := Real.rpow_pos_of_pos up _
  have rp : 0 < r := div_pos qp sk
  have cp : 0 < c := mul_pos su sk
  have curvature : U*iteratedDeriv 2 f z = (-1)*c^2 := by
    rw [curv]
    simp only [c,mul_pow,Real.sq_sqrt up.le,Real.sq_sqrt kp.le]
    ring
  have radius : U^((1:ℝ)/10) = c*r := by
    calc
      _ = Real.sqrt U*q := by
        rw [Real.sqrt_eq_rpow]
        dsimp only [q]
        rw [←Real.rpow_add up]
        norm_num
      _ = _ := by dsimp [c,r]; field_simp [sk.ne'] <;> ring
  have localRange : Icc (z-r) (z+r) ⊆ Icc a b := Icc_subset_Icc left right
  have trial := stationary_interval_approx f d dd up rp mp nonneg cp left right df ddf cdd
    (fun x hx ↦ (show μ ≤ -dd x by linarith [negative x hx]).trans (neg_le_abs _))
    (Or.inr (fun x hx ↦ (negative x hx).trans (neg_nonpos.mpr mp.le))) stationary
    curvature radius (fun x hx ↦ smooth x (localRange hx)) (fun x hx ↦ third x (localRange hx))
  refine trial.trans_eq ?_
  obtain ⟨first,second⟩ := stationary_radius_powers up
  change U*q^4 = _ at first
  change 1/(U*q) = _ at second
  have fourth : (Real.sqrt κ)^4=κ^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt kp.le]
  calc
    M*U*r^4/3+8/(U*(μ*r)) =
        (M/(3*κ^2))*(U*q^4) + (8*Real.sqrt κ/μ)*(1/(U*q)) := by
      dsimp only [r]
      rw [div_pow,fourth]
      field_simp [kp.ne',sk.ne',mp.ne',up.ne',qp.ne'] <;> ring
    _ = _ := by rw [first,second]; ring

#print axioms stationary_common_fresnel
end Fleet687.ClassicalPairs
