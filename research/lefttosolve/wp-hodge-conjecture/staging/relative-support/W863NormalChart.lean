import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Conditional regular-level chart. Independent of the other staged files.
No native verification has yet been obtained. -/
namespace W863NormalChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A rank-one correction of translation, retaining the original ambient type. -/
def normalChart (s : E → ℂ) (L : E →L[ℂ] ℂ) (w z₀ : E) (z : E) : E :=
  (z - z₀) + (s z - (L z - L z₀)) • w

/-- The scalar functional in the new coordinates is exactly the section. -/
theorem normalChart_eval (s : E → ℂ) (L : E →L[ℂ] ℂ)
    (w z₀ : E) (hw : L w = 1) (z : E) :
    L (normalChart s L w z₀ z) = s z := by
  simp only [normalChart, map_add, map_sub, map_smul, smul_eq_mul, hw, mul_one]
  abel

/-- The correction has zero derivative at the chosen point: the derivative
of the full coordinate change is the identity, without a kernel subtype. -/
theorem normalChart_strict (s : E → ℂ) (L : E →L[ℂ] ℂ)
    (w z₀ : E) (hs : HasStrictFDerivAt s L z₀) :
    HasStrictFDerivAt (normalChart s L w z₀)
      (ContinuousLinearMap.id ℂ E) z₀ := by
  have hl : HasStrictFDerivAt (fun z : E => L z - L z₀) L z₀ :=
    L.hasStrictFDerivAt.sub_const (L z₀)
  have hd : HasStrictFDerivAt (fun z : E => s z - (L z - L z₀))
      (0 : E →L[ℂ] ℂ) z₀ := by
    simpa only [sub_self] using hs.sub hl
  have hz : (0 : E →L[ℂ] ℂ).smulRight w = 0 := by
    ext x
    simp
  have hc := hd.smul_const w
  rw [hz] at hc
  have ht : HasStrictFDerivAt (fun z : E => z - z₀)
      (ContinuousLinearMap.id ℂ E) z₀ :=
    hasStrictFDerivAt_sub_const z₀
  simpa only [normalChart, Pi.add_apply, add_zero] using ht.add hc

/-- At a regular zero the inverse function theorem gives an open partial
homeomorphism taking the local zero locus exactly onto the local hyperplane.
The equality is of sets, not just inclusion of images. -/
theorem exists_normalChart_zero_image [CompleteSpace E]
    (s : E → ℂ) (L : E →L[ℂ] ℂ) (w z₀ : E)
    (hs : HasStrictFDerivAt s L z₀) (hzero : s z₀ = 0) (hw : L w = 1) :
    ∃ e : OpenPartialHomeomorph E E,
      z₀ ∈ e.source ∧ e z₀ = 0 ∧
      (∀ z : E, L (e z) = s z) ∧
      e '' (e.source ∩ {z | s z = 0}) = e.target ∩ {y | L y = 0} := by
  have h : HasStrictFDerivAt (normalChart s L w z₀)
      ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) z₀ := by
    simpa only [ContinuousLinearEquiv.coe_refl] using normalChart_strict s L w z₀ hs
  let e := h.toOpenPartialHomeomorph (normalChart s L w z₀)
  have he : ∀ z : E, L (e z) = s z := normalChart_eval s L w z₀ hw
  refine ⟨e, h.mem_toOpenPartialHomeomorph_source, ?_, he, ?_⟩
  · change normalChart s L w z₀ z₀ = 0
    simp [normalChart, hzero]
  · ext y
    constructor
    · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
      exact ⟨e.map_source hx, (he x).trans hxs⟩
    · rintro ⟨hy, hyl⟩
      refine ⟨e.symm y, ⟨e.map_target hy, ?_⟩, e.right_inv hy⟩
      rw [← he (e.symm y), e.right_inv hy]
      exact hyl

/-- The same conclusion follows from a nonzero-order continuously complex
differentiable section with the stated derivative, as in analytic charts. -/
theorem exists_normalChart_zero_image_of_contDiffAt [CompleteSpace E]
    (s : E → ℂ) (L : E →L[ℂ] ℂ) (w z₀ : E)
    (hs : HasFDerivAt s L z₀) (hc : ContDiffAt ℂ 1 s z₀)
    (hzero : s z₀ = 0) (hw : L w = 1) :
    ∃ e : OpenPartialHomeomorph E E,
      z₀ ∈ e.source ∧ e z₀ = 0 ∧
      (∀ z : E, L (e z) = s z) ∧
      e '' (e.source ∩ {z | s z = 0}) = e.target ∩ {y | L y = 0} :=
  exists_normalChart_zero_image s L w z₀
    (hc.hasStrictFDerivAt' hs (by simp)) hzero hw

end W863NormalChart
