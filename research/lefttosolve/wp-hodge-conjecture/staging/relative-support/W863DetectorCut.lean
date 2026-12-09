import W863RegisteredHyperplane

/-! Staged detector-tail construction. A hyperplane which is the first row of
an avoiding tuple decreases the registered support bound without any smoothness
or local parametrization assumption on the section. -/
namespace W863DetectorCut

open OMA.S_wp_hodge_conjecture W863Avoidance W863RegisteredHyperplane
open scoped BigOperators

variable {n m : ℕ}

/-- The remaining rows of an avoiding tuple detect the first-row section. -/
theorem smallSupport_section_of_avoids {X : Set (HSpace n)}
    (hX : ProjAlg n X) (u : Coeffs n (m+1) → ℂ) (hu : Avoids X u) :
    SmallSupport n m (section X (fun i => u (0,i))) := by
  refine ⟨projAlg_section hX _, fun j i => u (j.succ,i), ?_⟩
  intro z hz hY
  have hmem := (section_mem_iff X (fun i => u (0,i)) z hz).mp hY
  obtain ⟨j,hj⟩ := hu z hz hmem.1
  revert hj
  refine Fin.cases ?_ ?_ j
  · intro hj
    exact (hj hmem.2).elim
  · intro j hj
    exact ⟨j,hj⟩

/-- Any registered support of positive bound admits an algebraic hyperplane
cut of one lower bound. The coefficient is not asserted to be regular. -/
theorem exists_smallSupport_section {X : Set (HSpace n)}
    (hX : SmallSupport n (m+1) X) :
    ∃ c : Fin (n+1) → ℂ, SmallSupport n m (section X c) := by
  obtain ⟨L,hL⟩ := hX.2
  let u : Coeffs n (m+1) → ℂ := fun p => L p.1 p.2
  have hu : Avoids X u := by
    intro z hz h
    exact hL z hz h
  exact ⟨fun i => u (0,i), smallSupport_section_of_avoids hX.1 u hu⟩

end W863DetectorCut
