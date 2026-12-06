import FleetHelpers.MissingTriplePacking

/-! Adding an ordinary triple costs at most one directed pair. -/

namespace FleetHelpers.OneOrdinaryEdge

open Finset FleetHelpers.MissingTriplePacking

variable {V : Type*} [DecidableEq V]

/-- Repair every new fork after inserting a single ordinary edge by erasing at
most one arrow. The centre of a fork on a fixed triple is unique. -/
theorem repair (H : Finset (Finset V)) (A : Finset (V × V)) (t : Finset V)
    (old : Admissible H A) :
    ∃ B ⊆ A, A.card ≤ B.card + 1 ∧ Admissible (insert t H) B := by
  classical
  by_cases bad : ∃ i j k : V, (i,j) ∈ A ∧ (i,k) ∈ A ∧ j ≠ k ∧ ({i,j,k} : Finset V) = t
  · obtain ⟨i,j,k,ij,ik,jk,ht⟩ := bad
    have sep : i ≠ j := by
      rintro rfl
      exact old.noOpp i i ij ij
    refine ⟨A.erase (i,j),erase_subset _ _,?_,?_⟩
    · rw [card_erase_of_mem ij]
      omega
    · constructor
      · intro a b hab hba
        exact old.noOpp a b (mem_erase.mp hab).2 (mem_erase.mp hba).2
      · intro a b c hab hac bc htriple
        obtain ⟨nb,ab⟩ := mem_erase.mp hab
        obtain ⟨nc,ac⟩ := mem_erase.mp hac
        rcases mem_insert.mp htriple with inserted | he
        · have eqv : ({a,b,c} : Finset V) = {i,j,k} := inserted.trans ht.symm
          have ai : a ∈ ({i,j,k} : Finset V) := eqv ▸ mem_insert_self a _
          have ia : i ∈ ({a,b,c} : Finset V) := eqv.symm ▸ mem_insert_self i _
          have ja : j ∈ ({a,b,c} : Finset V) := by rw [eqv]; simp
          simp only [mem_insert,mem_singleton] at ai ia ja
          have same : a = i := by
            by_contra ne
            have up : (a,i) ∈ A := by grind
            have down : (i,a) ∈ A := by grind
            exact old.noOpp a i up down
          grind
        · exact old.noFork a b c ab ac bc he
  · refine ⟨A,Subset.rfl,by omega,old.noOpp,?_⟩
    intro a b c ab ac bc he
    rcases mem_insert.mp he with ht | ht
    · exact bad ⟨a,b,c,ab,ac,bc,ht⟩
    · exact old.noFork a b c ab ac bc ht

/-- The uniform score strictly increases whenever an ordinary edge can be
added while keeping the ordinary family tetrahedron-free. -/
theorem improve (H : Finset (Finset V)) (A : Finset (V × V)) (t : Finset V)
    (uniform : H.IsUniform 3) (sizeThree : t.card = 3) (fresh : t ∉ H) (old : Admissible H A)
    (free : ¬(insert t H).ContainsCompleteHypergraph 3 4) :
    ∃ B ⊆ A, Admissible (insert t H) B ∧ (insert t H).IsUniform 3 ∧
      ¬(insert t H).ContainsCompleteHypergraph 3 4 ∧
      2*H.card + A.card < 2*(insert t H).card + B.card := by
  obtain ⟨B,sub,size,ok⟩ := repair H A t old
  have unif : (insert t H).IsUniform 3 := by
    intro e he
    rcases mem_insert.mp he with h | h
    · exact h.symm ▸ sizeThree
    · exact uniform e h
  refine ⟨B,sub,ok,unif,free,?_⟩
  rw [card_insert_of_notMem fresh]
  omega

/-- An optimal finite score is supported on an ordinary saturated hypergraph. -/
theorem maximal_saturated (H : Finset (Finset V)) (A : Finset (V × V))
    (uniform : H.IsUniform 3) (old : Admissible H A)
    (optimal : ∀ F : Finset (Finset V), ∀ B : Finset (V × V), F.IsUniform 3 →
      ¬F.ContainsCompleteHypergraph 3 4 → Admissible F B →
      2*F.card+B.card ≤ 2*H.card+A.card)
    (t : Finset V) (sizeThree : t.card = 3) (fresh : t ∉ H) :
    (insert t H).ContainsCompleteHypergraph 3 4 := by
  classical
  by_contra free
  obtain ⟨B,_,valid,uf,hf,better⟩ := improve H A t uniform sizeThree fresh old free
  exact (not_lt_of_ge (optimal _ B uf hf valid)) better

end FleetHelpers.OneOrdinaryEdge
