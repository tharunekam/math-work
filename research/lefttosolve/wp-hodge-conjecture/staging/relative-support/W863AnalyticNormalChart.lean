import W863NormalChart

/-! Analytic regular-level charts, staged pending native verification.
The previous rank-one chart is upgraded to analytic regularity in both
directions and an exact local zero-locus identification. -/
open scoped ContDiff Topology
namespace W863NormalChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The rank-one chart preserves any order of continuous differentiability. -/
theorem normalChart_contDiffAt (s : E → ℂ) (L : E →L[ℂ] ℂ)
    (w z₀ : E) {n : WithTop ℕ∞} (hs : ContDiffAt ℂ n s z₀) :
    ContDiffAt ℂ n (normalChart s L w z₀) z₀ := by
  have h₁ : ContDiffAt ℂ n (fun z : E => z - z₀) z₀ := by fun_prop
  have h₂ : ContDiffAt ℂ n (fun z : E => L z - L z₀) z₀ := by fun_prop
  exact h₁.add ((hs.sub h₂).smul_const w)

/-- At a regular analytic zero, the same local coordinate change has analytic
forward and inverse germs, including an analytic inverse on a neighborhood
of the origin. The local zero set is transported exactly to the hyperplane. -/
theorem exists_analytic_normalChart [CompleteSpace E]
    (s : E → ℂ) (L : E →L[ℂ] ℂ) (w z₀ : E)
    (hs : AnalyticAt ℂ s z₀) (hD : HasFDerivAt s L z₀)
    (hzero : s z₀ = 0) (hw : L w = 1) :
    ∃ e : OpenPartialHomeomorph E E,
      z₀ ∈ e.source ∧ e z₀ = 0 ∧ 0 ∈ e.target ∧
      AnalyticAt ℂ e z₀ ∧ AnalyticAt ℂ e.symm 0 ∧
      (∀ᶠ y in 𝓝 (0 : E), AnalyticAt ℂ e.symm y) ∧
      (∀ z : E, L (e z) = s z) ∧
      e '' (e.source ∩ {z | s z = 0}) = e.target ∩ {y | L y = 0} := by
  let F := normalChart s L w z₀
  have hc : ContDiffAt ℂ ω F z₀ :=
    normalChart_contDiffAt s L w z₀ hs.contDiffAt
  have hD' : HasFDerivAt F
      ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) z₀ := by
    have h1 : ContDiffAt ℂ 1 s z₀ := hs.contDiffAt
    have hstrict := h1.hasStrictFDerivAt' hD (by simp)
    simpa only [F, ContinuousLinearEquiv.coe_refl] using
      (normalChart_strict s L w z₀ hstrict).hasFDerivAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let e := hc.toOpenPartialHomeomorph F hD' hn
  have hF0 : F z₀ = 0 := by simp [F, normalChart, hzero]
  have hx : z₀ ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hD' hn
  have he0 : e z₀ = 0 := hF0
  have hy : (0 : E) ∈ e.target := by
    rw [← he0]
    exact e.map_source hx
  have hi : ContDiffAt ℂ ω e.symm (0 : E) := by
    change ContDiffAt ℂ ω (hc.localInverse hD' hn) 0
    simpa only [hF0] using hc.to_localInverse hD' hn
  have he : ∀ z : E, L (e z) = s z := normalChart_eval s L w z₀ hw
  refine ⟨e, hx, he0, hy, hc.analyticAt, hi.analyticAt,
    (hi.eventually (by simp)).mono (fun y h => h.analyticAt), he, ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hx', hxs⟩, rfl⟩
    exact ⟨e.map_source hx', (he x).trans hxs⟩
  · rintro ⟨hy', hyl⟩
    refine ⟨e.symm y, ⟨e.map_target hy', ?_⟩, e.right_inv hy'⟩
    rw [← he (e.symm y), e.right_inv hy']
    exact hyl

end W863NormalChart
