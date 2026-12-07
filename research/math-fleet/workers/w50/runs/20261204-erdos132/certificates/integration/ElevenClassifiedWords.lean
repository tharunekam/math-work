import ElevenCatalogueClosure
import AmalgamationLevel9

namespace Erdos132.ElevenMaximalRoot
open Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables.CatalogueWord (Listed word GlobalRootExcluded)
open Erdos132.PatternRestriction (Realizable Colouring)
open OMA.S_erdos_132 (rareDistances)

theorem classified_physical_roots (n : Nat) (lo : 6≤n) (hi : n≤9) : ClassifiedAt n := by
  have sizes : n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases sizes with rfl|rfl|rfl|rfl
  · intro d h
    obtain ⟨j,a,b,e⟩ := Erdos132.DenseSixRetained.physical d h
    exact ⟨j,Or.inl ⟨rfl,a,b⟩,e⟩
  · intro d h
    obtain ⟨j,a,b,e⟩ := Erdos132.Amalgamation.seven_models d h
    exact ⟨j,Or.inr (Or.inl ⟨rfl,a,b⟩),e⟩
  · intro d h
    obtain ⟨j,a,b,e⟩ := Erdos132.Amalgamation.eight_models d h
    exact ⟨j,Or.inr (Or.inr (Or.inl ⟨rfl,a,b⟩)),e⟩
  · intro d h
    obtain ⟨j,a,b,e⟩ := Erdos132.Amalgamation.nine_models d h
    exact ⟨j,Or.inr (Or.inr (Or.inr ⟨rfl,a,b⟩)),e⟩

theorem two_rare_of_listed_words
    (exclusions : ∀ n j, Listed n j → GlobalRootExcluded n (word n j))
    (A : Finset Plane) (size : A.card=11) : 2≤(rareDistances A).card :=
  two_rare_of_root_exclusions classified_physical_roots exclusions A size

end Erdos132.ElevenMaximalRoot
#print axioms Erdos132.ElevenMaximalRoot.classified_physical_roots
#print axioms Erdos132.ElevenMaximalRoot.two_rare_of_listed_words
