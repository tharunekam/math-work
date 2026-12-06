import LinearFieldCore

noncomputable section

open Set Filter
open scoped InnerProductSpace Topology

namespace EuclideanMidpointRigidity.LinearField

variable {d : ℕ}

private theorem continuous_cubic_product {X : Type*} [TopologicalSpace X]
    {c : X → Cubic d} {u v : X → Space d}
    (hc : Continuous c) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ K (c x) (u x) (v x)) := by
  exact ((continuous_subtype_val.comp hc).clm_apply hu).clm_apply hv

private theorem product_smul_coefficient (r : ℝ) (c : Cubic d)
    (u v : Space d) : K (r • c) u v = r • K c u v := rfl

private theorem product_smul_right (r : ℝ) (c : Cubic d)
    (u v : Space d) : K c u (r • v) = r • K c u v := by
  simp [K]

private theorem obstruction_smul_coefficient (r : ℝ) (c : Cubic d)
    (J : Space d →L[ℝ] Cubic d) (v : Space d) :
    obstruction (r • c) J v = r • obstruction c J v := by
  simp only [obstruction, product_smul_coefficient, map_smul, product_smul_right]
  module

private theorem continuous_obstruction (v : Space d) :
    Continuous (fun z : Cubic d × (Space d →L[ℝ] Cubic d) ↦
      obstruction z.1 z.2 v) := by
  have fixed : Continuous (fun _ : Cubic d × (Space d →L[ℝ] Cubic d) ↦ v) :=
    continuous_const
  have value := continuous_cubic_product continuous_fst fixed fixed
  have first := continuous_cubic_product continuous_fst fixed
    (continuous_cubic_product (continuous_snd.clm_apply fixed) fixed fixed)
  have second := continuous_cubic_product (continuous_snd.clm_apply value) fixed fixed
  have third := continuous_cubic_product (continuous_snd.clm_apply fixed) fixed value
  exact ((first.const_smul (2 : ℕ)).add (second.const_smul (5 : ℕ))).sub
    (third.const_smul (4 : ℕ))

set_option maxHeartbeats 2400000 in
/-- A continuously varying derivative field solving the quartic obstruction
has zero derivative at every zero of the cubic field. -/
theorem derivative_eq_zero_at_zero
    (C : Space d → Cubic d) (D : Space d → Space d →L[ℝ] Cubic d)
    (p : Space d) (derivative : HasFDerivAt C (D p) p)
    (continuousD : ContinuousAt D p) (zero : C p = 0)
    (quartic : ∀ᶠ q in 𝓝 p, ∀ v : Space d, obstruction (C q) (D q) v = 0) :
    D p = 0 := by
  apply linear_field_eq_zero (D p)
  intro w v
  let γ : ℝ → Space d := fun t ↦ p + t • w
  have atZero : γ 0 = p := by simp [γ]
  have pathDerivative : HasDerivAt γ w 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have pathLimit : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 p) := by
    simpa only [atZero] using pathDerivative.continuousAt.tendsto
  have alongPath : HasDerivAt (C ∘ γ) (D p w) 0 := by
    have atPath : HasFDerivAt C (D p) (γ 0) := by
      simpa only [atZero] using derivative
    exact atPath.comp_hasDerivAt 0 pathDerivative
  have valueLimit :
      Tendsto (fun t : ℝ ↦ t⁻¹ • C (γ t)) (𝓝[≠] (0 : ℝ)) (𝓝 (D p w)) := by
    simpa only [zero_add, Function.comp_apply, atZero, zero, sub_zero]
      using alongPath.tendsto_slope_zero
  have derivativeLimit :
      Tendsto (fun t : ℝ ↦ D (γ t)) (𝓝[≠] (0 : ℝ)) (𝓝 (D p)) :=
    (continuousD.tendsto.comp pathLimit).mono_left nhdsWithin_le_nhds
  have limit :
      Tendsto
        (fun t : ℝ ↦ obstruction (t⁻¹ • C (γ t)) (D (γ t)) v)
        (𝓝[≠] (0 : ℝ)) (𝓝 (obstruction (D p w) (D p) v)) :=
    (continuous_obstruction v).continuousAt.tendsto.comp
      (valueLimit.prodMk_nhds derivativeLimit)
  have eventuallyZero :
      ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        obstruction (t⁻¹ • C (γ t)) (D (γ t)) v = 0 := by
    have near := (pathLimit.eventually quartic).filter_mono nhdsWithin_le_nhds
    filter_upwards [near] with t ht
    rw [obstruction_smul_coefficient, ht v, smul_zero]
  exact tendsto_nhds_unique limit
    (tendsto_const_nhds.congr' (eventuallyZero.mono fun _ equation ↦ equation.symm))

/-- The first derivative vanishes at a zero of a differentiable quartic solution
when its first derivative is continuous at that point. -/
theorem fderiv_eq_zero_at_zero
    (C : Space d → Cubic d) (p : Space d)
    (differentiable : DifferentiableAt ℝ C p)
    (continuousDerivative : ContinuousAt (fderiv ℝ C) p)
    (zero : C p = 0)
    (quartic : ∀ᶠ q in 𝓝 p,
      ∀ v : Space d, obstruction (C q) (fderiv ℝ C q) v = 0) :
    fderiv ℝ C p = 0 :=
  derivative_eq_zero_at_zero C (fderiv ℝ C) p differentiable.hasFDerivAt
    continuousDerivative zero quartic

end EuclideanMidpointRigidity.LinearField
end
