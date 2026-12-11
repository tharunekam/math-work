import W863ComplexAtlas

/-! Staged complex coordinate factorization for every registered holomorphic
lift, not just chart transitions. The real tangent factorization alone does
not transport the unit-complex action in the off-diagonal period test. -/
namespace W863ArbitraryHolLift

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863ProjectiveAtlas W863ComplexAtlas Set Filter
open scoped Topology ContDiff

variable {n d e : ℕ} {X : Set (HSpace n)}
  {U : Set (HChartSpace e)} {g : HChartSpace e → Fin (n+1) → ℂ}

/-- Normalization of an arbitrary holomorphic lift is complex differentiable
at every point where the selected homogeneous denominator is nonzero. -/
theorem normalized_diff (hg : HolLiftInto X U g) {u : HChartSpace e}
    (hu : u ∈ U) (j : Fin (n+1)) (hj : g u j ≠ 0) :
    DifferentiableAt ℂ (fun t => normalized j (g t)) u := by
  have dg := hg.2.1.differentiableAt (hg.1.mem_nhds hu)
  have coord (i : Fin (n+1)) : DifferentiableAt ℂ (fun t => g t i) u := by
    have hi : DifferentiableAt ℂ (fun v : Fin (n+1) → ℂ => v i) (g u) :=
      differentiableAt_apply (𝕜 := ℂ) i (g u)
    exact hi.comp u dg
  apply differentiableAt_pi.mpr
  intro i
  change DifferentiableAt ℂ (fun t : HChartSpace e => g t i / g t j) u
  simpa only [div_eq_mul_inv] using (coord i).fun_mul ((coord j).fun_inv hj)

/-- On any actual registered chart containing the projected lift value,
the coordinate expression of the arbitrary lift is holomorphic at the point.
No complex inverse-function theorem or choice of a coordinate minor is needed. -/
theorem chart_coordinates (c : Data d X) (hg : HolLiftInto X U g)
    {u : HChartSpace e} (hu : u ∈ U) (hV : projPt (g u) ∈ c.V) :
    let v := fun t => c.coord (projPt (g t))
    v u ∈ c.U ∧ c.geom ∘ v =ᶠ[𝓝 u] (fun t => projPt (g t)) ∧
      DifferentiableAt ℂ v u := by
  let G := fun t => projPt (g t)
  let v := fun t => c.coord (G t)
  have hG : ContinuousAt G u :=
    ((W863HolomorphicCharts.projected hg u hu).contDiffAt
      (hg.1.mem_nhds hu)).continuousAt
  have hU : ∀ᶠ t in 𝓝 u, t ∈ U := hg.1.mem_nhds hu
  have hGV : ∀ᶠ t in 𝓝 u, G t ∈ c.V := hG (c.openV.mem_nhds hV)
  have here : ∀ᶠ t in 𝓝 u, G t ∈ X ∩ c.V := by
    filter_upwards [hU, hGV] with t htU htV
    exact ⟨(hg.2.2 t htU).2, htV⟩
  have cv : ContinuousAt v u :=
    (c.continuousCoord _ here.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hG, here⟩)
  have hp : v u ∈ c.U := (c.section_on here.self_of_nhds).1
  have germ : c.geom ∘ v =ᶠ[𝓝 u] G :=
    here.mono fun t ht => (c.section_on ht).2
  have nz := (c.lift.2.2 (v u) hp).1
  obtain ⟨j,hj⟩ : ∃ j : Fin (n+1), c.z (v u) j ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  have he : projPt (c.z (v u)) = projPt (g u) := germ.self_of_nhds
  obtain ⟨a,_,mul⟩ := (projPt_eq_iff nz (hg.2.2 u hu).1).mp he
  have hgj : g u j ≠ 0 := fun h => hj (by rw [mul j,h,mul_zero])
  have hloc : affineMap c j ∘ v =ᶠ[𝓝 u] (fun t => normalized j (g t)) := by
    filter_upwards [here, hg.1.mem_nhds hu] with t ht htU
    exact normalized_eq j (c.lift.2.2 _ (c.section_on ht).1).1
      (hg.2.2 t htU).1 (c.section_on ht).2
  obtain ⟨L,left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (affineMap_injective c j hp hj)
  have dv := (affineMap_diff c j hp hj).hasFDerivAt.of_comp_of_leftInverse
    cv (normalized_diff hg hu j hgj).hasFDerivAt hloc (f'symm := L) left
  exact ⟨hp,germ,dv.differentiableAt⟩

/-- The real derivative of the projector lift factors through the chart by
the restriction of a complex-linear map. Thus multiplying the source tangent
vectors by a unit complex number commutes with this middle map. -/
theorem chart_tangent_factor (c : Data d X) (hg : HolLiftInto X U g)
    {u : HChartSpace e} (hu : u ∈ U) (hV : projPt (g u) ∈ c.V) :
    let v := fun t => c.coord (projPt (g t))
    v u ∈ c.U ∧ c.geom (v u) = projPt (g u) ∧
      ∃ D : HChartSpace e →L[ℂ] HChartSpace d,
        fderiv ℝ (fun t => projPt (g t)) u =
          (fderiv ℝ c.geom (v u)).comp (D.restrictScalars ℝ) := by
  let v := fun t => c.coord (projPt (g t))
  obtain ⟨hp,germ,hd⟩ := chart_coordinates c hg hu hV
  have hf := ((W863HolomorphicCharts.projected c.lift (v u) hp).contDiffAt
    (c.lift.1.mem_nhds hp)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hcomp : HasFDerivAt (c.geom ∘ v)
      ((fderiv ℝ c.geom (v u)).comp ((fderiv ℂ v u).restrictScalars ℝ)) u :=
    hf.hasFDerivAt.comp u (hd.hasFDerivAt.restrictScalars ℝ)
  have hD := (hcomp.congr_of_eventuallyEq germ.symm).fderiv
  exact ⟨hp,germ.self_of_nhds,fderiv ℂ v u,hD⟩

end W863ArbitraryHolLift
