import W863ProjectiveCompact
import W863ProjectiveAtlas

/-! Staged finite cover of the actual registered smooth projective charts.
Compactness replaces second countability for the global jet incidence step. -/
namespace W863FiniteJetAtlas

open Set OMA.S_wp_hodge_conjecture W863ProjectiveAtlas

variable {n d : ℕ} {X : Set (HSpace n)}

/-- A finite selection of actual registered charts covers the entire variety,
not merely a dense subset. The ambient relative-open domains are retained. -/
theorem finite_chart_cover (hX : SmoothProj n d X) :
    ∃ s : Finset X, ∀ x ∈ X, ∃ i ∈ s, x ∈ (chosen hX i).V := by
  classical
  let O (i : X) := (chosen hX i).V
  have cover : X ⊆ ⋃ i : X, O i := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩, ?_⟩
    change x ∈ (chosen hX (⟨x,hx⟩ : X)).V
    simpa only [chosen_center] using (chosen hX (⟨x,hx⟩ : X)).base_mem
  obtain ⟨s,hs⟩ := (W863ProjectiveCompact.smoothProj_compact hX).elim_finite_subcover
    O (fun i => (chosen hX i).openV) cover
  refine ⟨s, ?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨his,hix⟩ := mem_iUnion.mp hi
  exact ⟨i,his,hix⟩

/-- With the finite chart selection fixed, only finitely many homogeneous
denominator indices are required. Every point has an actual parameter lift
with a nonzero denominator in one of these charts. -/
theorem finite_normalized_cover (hX : SmoothProj n d X) :
    ∃ s : Finset X, ∀ x ∈ X, ∃ i ∈ s,
      ∃ p ∈ (chosen hX i).U, ∃ j : Fin (n+1),
        (chosen hX i).geom p = x ∧ (chosen hX i).z p j ≠ 0 := by
  obtain ⟨s,hs⟩ := finite_chart_cover hX
  refine ⟨s,?_⟩
  intro x hx
  obtain ⟨i,his,hix⟩ := hs x hx
  obtain ⟨hp,he⟩ := (chosen hX i).section_on ⟨hx,hix⟩
  have hnz := ((chosen hX i).lift.2.2 ((chosen hX i).coord x) hp).1
  obtain ⟨j,hj⟩ : ∃ j : Fin (n+1),
      (chosen hX i).z ((chosen hX i).coord x) j ≠ 0 := by
    by_contra! h
    exact hnz (funext h)
  exact ⟨i,his,(chosen hX i).coord x,hp,j,he,hj⟩

end W863FiniteJetAtlas
