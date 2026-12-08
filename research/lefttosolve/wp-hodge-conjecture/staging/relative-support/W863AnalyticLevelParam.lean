import W863AnalyticNormalChart
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Composition

/-! Staged conditional parametrization of an analytic regular level by
a linear model of its tangent hyperplane. Not natively checked. -/
namespace W863NormalChart

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Given a continuous linear model of the kernel, the analytic normal
chart produces inverse parametrizations of the local zero locus, with
both maps analytic as ambient germs at the chosen points. -/
theorem exists_analytic_level_param
    (s : E → ℂ) (L : E →L[ℂ] ℂ) (w z₀ : E)
    (hs : AnalyticAt ℂ s z₀) (hD : HasFDerivAt s L z₀)
    (hz : s z₀ = 0) (hw : L w = 1)
    (B : K →L[ℂ] E) (P : E →L[ℂ] K)
    (hB : ∀ k, L (B k) = 0)
    (hPB : ∀ k, P (B k) = k)
    (honto : ∀ y, L y = 0 → ∃ k, B k = y) :
    ∃ (V : Set K) (U : Set E) (φ : K → E) (ψ : E → K),
      IsOpen V ∧ IsOpen U ∧ 0 ∈ V ∧ z₀ ∈ U ∧
      φ 0 = z₀ ∧ ψ z₀ = 0 ∧
      AnalyticAt ℂ φ 0 ∧ AnalyticAt ℂ ψ z₀ ∧
      φ '' V = U ∩ {z | s z = 0} ∧
      (∀ k ∈ V, ψ (φ k) = k) ∧
      (∀ z ∈ U ∩ {z | s z = 0}, φ (ψ z) = z) := by
  obtain ⟨e, hx, he0, hy, ha, hi, _, he, _⟩ :=
    exists_analytic_normalChart s L w z₀ hs hD hz hw
  let V : Set K := B ⁻¹' e.target
  let φ : K → E := fun k => e.symm (B k)
  let ψ : E → K := fun z => P (e z)
  have hV : IsOpen V := e.open_target.preimage B.continuous
  have hV0 : (0 : K) ∈ V := by
    change B 0 ∈ e.target
    simpa only [map_zero] using hy
  have hφ0 : φ 0 = z₀ := by
    change e.symm (B 0) = z₀
    rw [map_zero, ← he0]
    exact e.left_inv hx
  have hψ0 : ψ z₀ = 0 := by
    change P (e z₀) = 0
    rw [he0, map_zero]
  have hφ : AnalyticAt ℂ φ 0 :=
    hi.comp_of_eq (B.analyticAt 0) (map_zero B)
  have hψ : AnalyticAt ℂ ψ z₀ :=
    (P.analyticAt (e z₀)).comp ha
  refine ⟨V, e.source, φ, ψ, hV, e.open_source, hV0, hx,
    hφ0, hψ0, hφ, hψ, ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨k, hk, rfl⟩
      change B k ∈ e.target at hk
      change e.symm (B k) ∈ e.source ∩ {z | s z = 0}
      refine ⟨e.map_target hk, ?_⟩
      change s (e.symm (B k)) = 0
      rw [← he (e.symm (B k)), e.right_inv hk]
      exact hB k
    · intro hz'
      obtain ⟨k, hk⟩ := honto (e z) ((he z).trans hz'.2)
      refine ⟨k, ?_, ?_⟩
      · change B k ∈ e.target
        rw [hk]
        exact e.map_source hz'.1
      · change e.symm (B k) = z
        rw [hk]
        exact e.left_inv hz'.1
  · intro k hk
    change B k ∈ e.target at hk
    change P (e (e.symm (B k))) = k
    rw [e.right_inv hk]
    exact hPB k
  · intro z hz'
    obtain ⟨k, hk⟩ := honto (e z) ((he z).trans hz'.2)
    have hp : P (e z) = k := by
      rw [← hk]
      exact hPB k
    change e.symm (B (P (e z))) = z
    rw [hp, hk]
    exact e.left_inv hz'.1

end W863NormalChart
