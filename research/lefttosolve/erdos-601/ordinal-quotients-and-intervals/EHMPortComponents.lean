import FinitePortComponents
import EHMInteractionCliques

/-! # External edge endpoints in boundary counterexamples -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

/-- In a counterexample at the first EHM boundary, only countably many
rows can have their external edge endpoints covered by finitely many
internal connected components. The finite bound may vary by row. -/
theorem countably_many_finitely_covered_port_rows {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G)
    (largeRows : (ω_ 1) ^ (ω + 1) ≤ typeLT V)
    (noFull : (ω_ 1) ^ (ω + 2 : Ordinal.{0}) ∉ independentSpectrum G) :
    ({i : I | ∃ k : ℕ, PortClasses G i k} : Set I).Countable := by
  have each (k : ℕ) : ({i : I | PortClasses G i k} : Set I).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply Cardinal.lt_aleph_one_iff.mp
    apply lt_of_not_ge
    intro many
    obtain ⟨r,inj,owned,clique,_⟩ := common_neighbors_in_ehm_interaction_clique
      G rayless largeRows noFull {i | PortClasses G i k} many
    exact rayless (hasRay_of_finitely_many_port_classes G r inj clique k owned)
  apply (Set.countable_iUnion each).mono
  rintro i ⟨k,h⟩
  exact Set.mem_iUnion.mpr ⟨k,h⟩

end OrdinalRay

#print axioms OrdinalRay.countably_many_finitely_covered_port_rows
