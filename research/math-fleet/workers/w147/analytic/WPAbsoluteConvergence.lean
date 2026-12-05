import AcceptedAbscissa

/-! This import is a research-only projection of the landed source credited to @carterleffen.
The official checker does not stage another contributor's proof as an importable module. -/

open Complex Filter
open scoped Topology

namespace WPAbsoluteConvergence

variable {K : Type*} [Field K] [NumberField K]

theorem abscissa_le_three_halves (E : WeierstrassCurve K) :
    LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) ≤ ((3 / 2 : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    BSDResearch.LSeriesSummable_of_three_halves_lt_re E (s := (y : ℂ)) (by simpa using hy)

/-- The WP matching clause determines every derivative at every point strictly right of 3/2.
Each logarithm-weighted Dirichlet series is itself absolutely summable. -/
theorem moments_of_agreement (E : WeierstrassCurve K) {L : ℂ → ℂ}
    (hL : ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)
    (m : ℕ) (s : ℂ) (hs : 3 / 2 < s.re) :
    LSeriesSummable (LSeries.logMul^[m] ((↑) ∘ E.LFunction)) s ∧
    iteratedDeriv m L s = (-1) ^ m * LSeries (LSeries.logMul^[m] ((↑) ∘ E.LFunction)) s := by
  have hlt : LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) < s.re :=
    (abscissa_le_three_halves E).trans_lt (by exact_mod_cast hs)
  have he : L =ᶠ[𝓝 s] E.LSeries :=
    Filter.eventually_of_mem ((Complex.isOpen_re_gt (3 / 2)).mem_nhds hs) (fun z hz => hL z hz)
  refine ⟨LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hlt), ?_⟩
  exact (he.iteratedDeriv_eq m).trans (LSeries_iteratedDeriv m hlt)

end WPAbsoluteConvergence

#print axioms WPAbsoluteConvergence.abscissa_le_three_halves
#print axioms WPAbsoluteConvergence.moments_of_agreement
