import NineShortMatchingGeometry
import ThirteenCatalogueReduction

namespace Erdos132.ThirteenCatalogueReduction

open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.OddScarceCore (MatchingOn)
open Erdos132.NineCoreUnrestricted (HasPattern)
open Erdos132.NineShortMatchingIndex (PrimaryPresented)
open Erdos132.ScarceColourCover (spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 9000000 in
theorem signed_keys :
    Erdos132.NineCoreUnrestricted.Catalogue.keys = Erdos132.NineShortMatchingIndex.selected :=
  by decide +kernel

private theorem presented_of_key {k w : Nat} [NeZero k] {B : Finset Plane}
    (g : Fin 9 ≃ B) (shape : HasPattern (k:=k) B g.toEmbedding w)
    (h : (k,w)∈Erdos132.NineCoreUnrestricted.Catalogue.keys) : NinePresented B := by
  obtain ⟨entry,member,eq⟩ := List.mem_map.mp h
  have first : entry.k=k := congrArg Prod.fst eq
  have second : entry.word=w := congrArg Prod.snd eq
  subst k
  subst w
  exact ⟨entry,member,g.toEmbedding,shape⟩

/-- Physical appearance in the broad 635-word geometry classification is enough
for the signed 470-row chart search whenever an actual short matching exists. -/
theorem primary_matching_presented {B : Finset Plane} (primary : PrimaryPresented B)
    (marked : ∃ d : ℝ, MatchingOn B d ∧ (pairMultiplicity B d=1 ∨ pairMultiplicity B d=2)) :
    NinePresented B := by
  obtain ⟨r,member,instance_,g,shape⟩ := primary
  letI : NeZero r.k := instance_
  obtain ⟨d,matching,small⟩ := marked
  apply presented_of_key g shape
  rw [signed_keys]
  exact Erdos132.NineShortMatchingIndex.selected_of_matching r member g shape matching small

/-- The two geometric coverage premises use the original 635 nine-site words
and the complete 10,099 extension words. All matching-specific restrictions
are consequences. -/
theorem consequent_of_primary
    (ten : ∀ {A B : Finset Plane}, A.card=13 → (spectrum A).card≤7 → B⊆A →
      B.card=10 → (spectrum B).card≤6 → TenPresented A)
    (nine : ∀ {B : Finset Plane}, B.card=9 → (spectrum B).card≤6 → PrimaryPresented B)
    {A : Finset Plane} (size : A.card=13) : 3≤(rareDistances A).card :=
  consequent ten (fun n levels short => primary_matching_presented (nine n levels) short) size

end Erdos132.ThirteenCatalogueReduction

#print axioms Erdos132.ThirteenCatalogueReduction.signed_keys
#print axioms Erdos132.ThirteenCatalogueReduction.primary_matching_presented
#print axioms Erdos132.ThirteenCatalogueReduction.consequent_of_primary
