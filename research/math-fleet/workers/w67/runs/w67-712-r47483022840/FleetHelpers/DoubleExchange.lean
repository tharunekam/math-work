import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace FleetHelpers.DoubleExchange

open Finset
variable {α : Type*} [DecidableEq α]

/-- If inserting the two new edges separately is safe, a tetrahedron after
both exchanges must contain both new edges, with every other triple in the
original family. -/
theorem common_four_set (H : Finset (Finset α)) (e f p q : Finset α)
    (h₁ : ¬ (insert e (H.erase p)).ContainsCompleteHypergraph 3 4)
    (h₂ : ¬ (insert f (H.erase q)).ContainsCompleteHypergraph 3 4)
    (hb : (insert e (insert f ((H.erase p).erase q))).ContainsCompleteHypergraph 3 4) :
    ∃ S : Finset α, S.card = 4 ∧ e ∈ S.powersetCard 3 ∧ f ∈ S.powersetCard 3 ∧
      ∀ a ∈ S.powersetCard 3, a ≠ e → a ≠ f → a ∈ H := by
  classical
  obtain ⟨S,hS,hb⟩ := hb
  have he : e ∈ S.powersetCard 3 := by
    by_contra hn
    apply h₂
    refine ⟨S,hS,?_⟩
    intro a ha
    have hne : a ≠ e := fun h => hn (h ▸ ha)
    rcases mem_insert.mp ((mem_insert.mp (hb ha)).resolve_left hne) with h | h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_erase.mpr
        ⟨(mem_erase.mp h).1, (mem_erase.mp (mem_erase.mp h).2).2⟩))
  have hf : f ∈ S.powersetCard 3 := by
    by_contra hn
    apply h₁
    refine ⟨S,hS,?_⟩
    intro a ha
    have hne : a ≠ f := fun h => hn (h ▸ ha)
    rcases mem_insert.mp (hb ha) with h | h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_erase.mp ((mem_insert.mp h).resolve_left hne)).2)
  refine ⟨S,hS,he,hf,?_⟩
  intro a ha hae haf
  have ht := (mem_insert.mp ((mem_insert.mp (hb ha)).resolve_left hae)).resolve_left haf
  exact (mem_erase.mp (mem_erase.mp ht).2).2

end FleetHelpers.DoubleExchange
