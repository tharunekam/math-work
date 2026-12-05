import FleetHelpers.TemplateAtomBound

noncomputable section
namespace FleetHelpers.TemplateMaximum
open scoped BigOperators
open TournamentPattern TemplateAtomBound

/-- For a symmetric tetrahedron-free template, it suffices to check normalized
diffuse boundary points and normalized diffuse interior stationary points. -/
theorem upper_of_boundary_and_stationarity {I : Type*} [Fintype I]
    (E : I → I → I → Prop)
    (s12 : ∀ i j k, E i j k ↔ E j i k) (s23 : ∀ i j k, E i j k ↔ E i k j)
    (hf : free E)
    (boundary : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ 1/3) →
      (∑ i, y i = 1) → (∃ i, y i = 0) → score (entry E) y ≤ 5/9)
    (interior : ∀ y : I → ℝ, (∀ i, 0 < y i) → (∀ i, y i ≤ 1/3) →
      (∑ i, y i = 1) → (∀ i, slice (entry E) y i = score (entry E) y) →
      score (entry E) y ≤ 5/9)
    (x : I → ℝ) (nn : ∀ i, 0 ≤ x i) (mass : ∑ i, x i = 1) :
    score (entry E) x ≤ 5/9 := by
  classical
  have xs : x ∈ stdSimplex ℝ I := ⟨nn,mass⟩
  have hc : Continuous (score (entry E)) := by unfold score; fun_prop
  obtain ⟨y,hy,hmax⟩ := (isCompact_stdSimplex ℝ I).exists_isMaxOn ⟨x,xs⟩ hc.continuousOn
  apply (hmax xs).trans
  by_contra! above
  have maximal (z : I → ℝ) (hn : ∀ i, 0 ≤ z i) (hm : ∑ i, z i = 1) :
      score (entry E) z ≤ score (entry E) y :=
    hmax ⟨hn,hm⟩
  have cap (i : I) : y i ≤ 1/3 :=
    (diffuse_of_counterexample E s12 s23 hf y hy.1 hy.2 maximal above i).le
  apply (not_lt_of_ge ?_) above
  by_cases hzero : ∃ i, y i = 0
  · exact boundary y hy.1 cap hy.2 hzero
  have positive (i : I) : 0 < y i :=
    lt_of_le_of_ne (hy.1 i) (fun h => hzero ⟨i,h.symm⟩)
  apply interior y positive cap hy.2
  intro i
  exact SimplexStationarity.conditional_eq (entry E)
    (fun a b c => congrArg flag (propext (s12 a b c)))
    (fun a b c => congrArg flag (propext (s23 a b c)))
    y hy.1 hy.2 maximal i (positive i)

end FleetHelpers.TemplateMaximum
