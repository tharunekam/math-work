import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib

namespace FleetHelpers.CliqueSections
open Finset
variable {U V : Type*}

def completeSections (H : Finset (Finset (U ⊕ V))) (r : Nat) (S : Finset U) (T : Finset V) :=
  ∀ A⊆S,∀ B⊆T,A.card+B.card=r → A.disjSum B∈H

theorem fixedSet (H : Finset (Finset (U ⊕ V))) (r : Nat) (S : Finset U) (T : Finset V) :
    (S.disjSum T).powersetCard r ⊆ H ↔ completeSections H r S T := by
  classical
  constructor
  · intro h A ha B hb card
    apply h
    apply mem_powersetCard.mpr
    exact ⟨disjSum_subset.mpr (by simpa using And.intro ha hb),by simpa using card⟩
  · intro h E hE
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hE
    have left : E.toLeft⊆S := (subset_disjSum.mp sub).1
    have right : E.toRight⊆T := (subset_disjSum.mp sub).2
    simpa only [toLeft_disjSum_toRight] using h E.toLeft left E.toRight right (E.card_toLeft_add_card_toRight.trans card)

theorem completeIff (H : Finset (Finset (U ⊕ V))) (r k : Nat) :
    H.ContainsCompleteHypergraph r k ↔
      ∃ S : Finset U, ∃ T : Finset V, S.card+T.card=k ∧ completeSections H r S T := by
  constructor
  · rintro ⟨Q,count,clique⟩
    refine ⟨Q.toLeft,Q.toRight,Q.card_toLeft_add_card_toRight.trans count,?_⟩
    exact (fixedSet H r _ _).mp (by simpa only [toLeft_disjSum_toRight] using clique)
  · rintro ⟨S,T,count,sections⟩
    exact ⟨S.disjSum T,by simpa using count,(fixedSet H r S T).mpr sections⟩

end FleetHelpers.CliqueSections
