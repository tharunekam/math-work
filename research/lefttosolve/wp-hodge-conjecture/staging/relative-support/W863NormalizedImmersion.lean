import W863SegreDifferential
import W863ProjectorFamily
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Staged adapter from the registered projector immersion to an ordinary
complex immersion in normalized homogeneous coordinates. Native check pending. -/
namespace W863NormalizedImmersion

open OMA.S_wp_hodge_conjecture Filter
open scoped Topology

def normalize {n d : ℕ} (r : Fin (n + 1))
    (g : HChartSpace d → Fin (n + 1) → ℂ) (u : HChartSpace d) :
    Fin (n + 1) → ℂ := fun i => g u i / g u r

theorem normalize_pivot {n d : ℕ} (r : Fin (n + 1))
    (g : HChartSpace d → Fin (n + 1) → ℂ) (u : HChartSpace d)
    (hr : g u r ≠ 0) : normalize r g u r = 1 := by
  simp [normalize, hr]

theorem normalize_ne_zero {n d : ℕ} (r : Fin (n + 1))
    (g : HChartSpace d → Fin (n + 1) → ℂ) (u : HChartSpace d)
    (hr : g u r ≠ 0) : normalize r g u ≠ 0 := by
  intro he
  have h := congrArg (fun v : Fin (n + 1) → ℂ => v r) he
  rw [normalize_pivot r g u hr] at h
  simpa using h

theorem normalize_projector {n d : ℕ} (r : Fin (n + 1))
    (g : HChartSpace d → Fin (n + 1) → ℂ) (u : HChartSpace d)
    (hr : g u r ≠ 0) : projPt (normalize r g u) = projPt (g u) := by
  have h : normalize r g u = (g u r)⁻¹ • g u := by
    ext i
    simp [normalize, div_eq_mul_inv, mul_comm]
  rw [h, W863ProjectorFamily.projector_smul (inv_ne_zero hr)]

theorem normalize_differentiableAt {n d : ℕ} (r : Fin (n + 1))
    (g : HChartSpace d → Fin (n + 1) → ℂ) (u : HChartSpace d)
    (hg : DifferentiableAt ℂ g u) (hr : g u r ≠ 0) :
    DifferentiableAt ℂ (normalize r g) u := by
  have hc (i : Fin (n + 1)) :
      DifferentiableAt ℂ (fun t => g t i) u :=
    (differentiableAt_apply i (g u)).comp u hg
  exact differentiableAt_pi.mpr fun i => (hc i).div (hc r) hr

/-- The complex derivative of the normalized lift is injective if the
real derivative of its projective projector is injective. In particular
normalization does not lose a tangent direction. -/
theorem normalize_fderiv_injective {n d : ℕ} (r : Fin (n + 1))
    (g : HChartSpace d → Fin (n + 1) → ℂ) (u : HChartSpace d)
    (hg : DifferentiableAt ℂ g u) (hr : g u r ≠ 0)
    (hinj : Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)) :
    Function.Injective (fderiv ℂ (normalize r g) u) := by
  have hc : DifferentiableAt ℂ (fun t => g t r) u :=
    (differentiableAt_apply r (g u)).comp u hg
  have hn : {v : ℂ | v ≠ 0} ∈ 𝓝 (g u r) :=
    isOpen_compl_singleton.mem_nhds (by simpa using hr)
  have hnear : ∀ᶠ t in 𝓝 u, g t r ≠ 0 := hc.continuousAt hn
  have he : (fun t => projPt (g t)) =ᶠ[𝓝 u]
      (fun t => projPt (normalize r g t)) :=
    hnear.mono fun t ht => (normalize_projector r g t ht).symm
  have hd := normalize_differentiableAt r g u hg hr
  have hp := W863SegreDifferential.differentiableAt_projector
    (normalize r g u) (normalize_ne_zero r g u hr)
  have hD := ((hp.hasFDerivAt.comp u (hd.hasFDerivAt.restrictScalars ℝ))
    .congr_of_eventuallyEq he).fderiv
  intro a b hab
  apply hinj
  rw [hD]
  change fderiv ℝ (@projPt n) (normalize r g u)
      (fderiv ℂ (normalize r g) u a) =
    fderiv ℝ (@projPt n) (normalize r g u)
      (fderiv ℂ (normalize r g) u b)
  rw [hab]

/-- Pointwise consequence of the actual registered chart hypotheses. -/
theorem normalized_chart_immersion {n d : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → Fin (n + 1) → ℂ}
    (hl : HolLiftInto X U g) {u : HChartSpace d} (hu : u ∈ U)
    (hinj : Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)) :
    ∃ r : Fin (n + 1), g u r ≠ 0 ∧
      normalize r g u r = 1 ∧
      Function.Injective (fderiv ℂ (normalize r g) u) := by
  have hn : g u ≠ 0 := (hl.2.2 u hu).1
  have hex : ∃ r : Fin (n + 1), g u r ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨r, hr⟩ := hex
  have hg : DifferentiableAt ℂ g u :=
    (hl.2.1 u hu).differentiableAt (hl.1.mem_nhds hu)
  exact ⟨r, hr, normalize_pivot r g u hr,
    normalize_fderiv_injective r g u hg hr hinj⟩

end W863NormalizedImmersion
