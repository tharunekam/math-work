import W863JetAvoidance
import W863JetSectionDerivative

/-! Staged integration, not native verified. A globally selected coefficient
has a split, surjective complex derivative at every chartwise zero. -/
namespace W863JetGraph

/-- Explicit normal direction for a nonzero scalar functional. -/
theorem complexFunctional_unit_direction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] ℂ) (hL : L ≠ 0) :
    ∃ w : E, L w = 1 := by
  have hex : ∃ x : E, L x ≠ 0 := by
    by_contra h
    apply hL
    apply ContinuousLinearMap.ext
    intro x
    have hx : L x = 0 := by
      by_contra hn
      exact h ⟨x, hn⟩
    simpa using hx
  obtain ⟨x, hx⟩ := hex
  refine ⟨(L x)⁻¹ • x, ?_⟩
  simp [map_smul, smul_eq_mul, hx]

/-- The explicit projection and reconstruction identities underlying the
ordinary inverse function theorem proof of the hypersurface chart. -/
theorem complexFunctional_split_identities {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] ℂ) (w : E) (hw : L w = 1) :
    (∀ x : E, L (x - L x • w) = 0) ∧
    (∀ x : E, (x - L x • w) + L x • w = x) ∧
    (∀ (k : E) (t : ℂ), L k = 0 →
      L (k + t • w) = t ∧ (k + t • w) - L (k + t • w) • w = k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [map_sub, map_smul, smul_eq_mul, hw]
  · intro x
    exact sub_add_cancel _ _
  · intro k t hk
    have ht : L (k + t • w) = t := by
      simp [map_add, map_smul, smul_eq_mul, hk, hw]
    exact ⟨ht, by rw [ht]; exact add_sub_cancel_right k (t • w)⟩

/-- The countable-atlas avoidance lemma applied to the actual derivatives
of the graph functions supplies a single global coefficient. At all its
local zeros the derivative is split surjective. -/
theorem exists_global_regular_graph_sections {d m : ℕ}
    {ι : Type*} [Countable ι]
    (U : ι → Set (Fin d → ℂ))
    (f : ι → (Fin d → ℂ) → Fin m → ℂ)
    (A : ι → (Fin d → ℂ) → Fin m → ((Fin d → ℂ) →L[ℂ] ℂ))
    (toGlobal toLocal : ι → Coeff d m → Coeff d m)
    (hU : ∀ a, IsOpen (U a))
    (hf : ∀ a, DifferentiableOn ℝ (f a) (U a))
    (hA : ∀ a z, z ∈ U a → ∀ i,
      HasFDerivAt (fun w => f a w i) (A a z i) z)
    (hD : ∀ a l i, DifferentiableOn ℝ
      (fun z => A a z i (Pi.single l 1)) (U a))
    (hGlobal : ∀ a, Differentiable ℝ (toGlobal a))
    (hInv : ∀ a y, toGlobal a (toLocal a y) = y) :
    ∃ y : Coeff d m, ∀ a z, z ∈ U a →
      graphSection (f a) (toLocal a y) z = 0 →
      ∃ w : Fin d → ℂ,
        fderiv ℂ (graphSection (f a) (toLocal a y)) z w = 1 := by
  obtain ⟨y, hy⟩ := exists_global_nonsingular_jet_w863 U f
    (fun a z l i => A a z i (Pi.single l 1))
    toGlobal toLocal hU hf hD hGlobal hInv
  refine ⟨y, ?_⟩
  intro a z hz hzero
  have hne := graphSection_regular_of_not_singularJet
    (f a) (toLocal a y) z (A a z) (hA a z hz) (hy a z hz) hzero
  exact complexFunctional_unit_direction _ hne

end W863JetGraph
