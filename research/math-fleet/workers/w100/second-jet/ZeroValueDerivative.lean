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

private theorem scaled_value_limit
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : E → V) (A : E →L[ℝ] V) (p w : E)
    (derivative : HasFDerivAt C A p) (zero : C p = 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • C (p + t • w)) (𝓝[≠] (0 : ℝ)) (𝓝 (A w)) := by
  let γ : ℝ → E := fun t ↦ p + t • w
  have atZero : γ 0 = p := by simp [γ]
  have pathDerivative : HasDerivAt γ w 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have atPath : HasFDerivAt C A (γ 0) := by simpa only [atZero] using derivative
  have alongPath : HasDerivAt (C ∘ γ) (A w) 0 :=
    atPath.comp_hasDerivAt 0 pathDerivative
  simpa only [zero_add, Function.comp_apply, atZero, zero, sub_zero] using
    alongPath.tendsto_slope_zero

private theorem homogeneous_constraint_at_limit
    {E V J W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace J]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : E → V) (D : E → J) (A : E →L[ℝ] V) (Q : V × J → W)
    (continuousQ : Continuous Q)
    (scale : ∀ (r : ℝ) (c : V) (j : J), Q (r • c, j) = r • Q (c, j))
    (p w : E) (derivative : HasFDerivAt C A p) (continuousD : ContinuousAt D p)
    (zero : C p = 0) (valid : ∀ᶠ q in 𝓝 p, Q (C q, D q) = 0) :
    Q (A w, D p) = 0 := by
  let γ : ℝ → E := fun t ↦ p + t • w
  have atZero : γ 0 = p := by simp [γ]
  have pathContinuous : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have pathAt : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 (γ 0)) := pathContinuous.continuousAt.tendsto
  have pathLimit : Tendsto γ (𝓝[≠] (0 : ℝ)) (𝓝 p) := by
    rw [← atZero]
    exact pathAt.mono_left nhdsWithin_le_nhds
  have first : Tendsto (fun t : ℝ ↦ t⁻¹ • C (γ t)) (𝓝[≠] (0 : ℝ)) (𝓝 (A w)) :=
    scaled_value_limit C A p w derivative zero
  have second : Tendsto (fun t : ℝ ↦ D (γ t)) (𝓝[≠] (0 : ℝ)) (𝓝 (D p)) :=
    continuousD.tendsto.comp pathLimit
  have both := first.prodMk_nhds second
  have limit : Tendsto (fun t : ℝ ↦ Q (t⁻¹ • C (γ t), D (γ t)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Q (A w, D p))) :=
    continuousQ.continuousAt.tendsto.comp both
  have eventuallyZero : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Q (t⁻¹ • C (γ t), D (γ t)) = 0 := by
    filter_upwards [pathLimit.eventually valid] with t ht
    rw [scale, ht, smul_zero]
  have constLimit : Tendsto (fun _ : ℝ ↦ (0 : W)) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds
  exact tendsto_nhds_unique limit
    (constLimit.congr' (eventuallyZero.mono fun _ h ↦ h.symm))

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
  exact homogeneous_constraint_at_limit C D (D p) (fun z ↦ obstruction z.1 z.2 v)
    (continuous_obstruction v) (fun r c j ↦ obstruction_smul_coefficient r c j v)
    p w derivative continuousD zero (quartic.mono fun _ h ↦ h v)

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
