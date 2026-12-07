import MarkedSeedCore
import Mathlib.Data.Finset.Card

namespace Erdos132.MarkedSeedTemplates

theorem alternatives {V : Type*} [DecidableEq V] (E : V→V→Prop)
    (sym : ∀a b,E a b→E b a) (ir : ∀a,¬E a a) :
    PathSeed E ∨ MatchingSeed E ∨ (∃c,∀a b,E a b→a=c ∨ b=c) ∨
      ∃S : Finset V,S.card≤4 ∧ ∀a b,E a b→a∈S ∧ b∈S := by
  rcases list_alternatives E sym ir with path|matching|star|⟨points,small,cover⟩
  · exact Or.inl path
  · exact Or.inr (Or.inl matching)
  · exact Or.inr (Or.inr (Or.inl star))
  · refine Or.inr (Or.inr (Or.inr ⟨points.toFinset,(List.toFinset_card_le points).trans small,?_⟩))
    intro a b edge
    simpa only [List.mem_toFinset] using cover a b edge

end Erdos132.MarkedSeedTemplates
#print axioms Erdos132.MarkedSeedTemplates.alternatives
