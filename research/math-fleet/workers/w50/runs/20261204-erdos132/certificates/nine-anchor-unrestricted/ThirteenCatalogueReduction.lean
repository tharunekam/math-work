import NineCoreCatalogue
import ThirteenConcreteCores
import PhysicalWordOrbits

namespace Erdos132.ThirteenCatalogueReduction

open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane)
open Erdos132.ScarceColourCover (spectrum)
open Erdos132.OddScarceCore (MatchingOn)
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.NineCoreUnrestricted (HasPattern)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Physical coverage of a thirteen-site extension by one of the 10,099
enumerated words. The witnesses choose a site order, and the comparison of edge lengths uses only equality. -/
def TenPresented (A : Finset Plane) : Prop :=
  ∃ w : Nat, (∃ group ∈ Erdos132.WordFrequency.census, ∃ piece ∈ group, w ∈ piece) ∧
    ∃ f : Vertex ↪ Plane, univ.map f=A ∧
      ∀ e g : Edge, code w e=code w g ↔ radius f e=radius f g

/-- The intrinsic shape of a nine-site set belongs to the signed 470-row catalogue. -/
def NinePresented (B : Finset Plane) : Prop :=
  ∃ e ∈ Erdos132.NineCoreUnrestricted.Catalogue.entries.toList,
    ∃ g : Fin 9 ↪ B, @HasPattern e.k e.nonzero B g e.word

theorem ten_rare {A : Finset Plane} (listed : TenPresented A) :
    3 ≤ (rareDistances A).card := by
  obtain ⟨w,member,f,same,shape⟩ := listed
  rw [←same]
  exact Erdos132.EqualityPattern.three_rare f shape (Erdos132.WordFrequency.verified member)

theorem nine_rare {B A : Finset Plane} (inside : B⊆A) (size : A.card=13)
    (listed : NinePresented B) : 3 ≤ (rareDistances A).card := by
  obtain ⟨e,_,g,shape⟩ := listed
  let f : Fin 9 ↪ A :=
    ⟨fun i => ⟨(g i).val,inside (g i).property⟩,
     fun _ _ h => g.injective (Subtype.ext (congrArg Subtype.val h))⟩
  have ambient : @HasPattern e.k e.nonzero A f e.word := shape
  exact e.forces A size f ambient

private theorem spectrum_subset {A B : Finset Plane} (inside : B⊆A) :
    spectrum B ⊆ spectrum A := by
  classical
  intro r h
  obtain ⟨e,member,eq⟩ := mem_image.mp h
  obtain ⟨first,second,ne⟩ := mem_offDiag.mp member
  exact mem_image.mpr ⟨e,mem_offDiag.mpr ⟨inside first,inside second,ne⟩,eq⟩

/-- A counterexample on thirteen sites would force one of two coverage failures.
In the nine-site alternative, the short matching is intrinsic to those nine sites. -/
theorem missing_certificate {A : Finset Plane} (size : A.card=13)
    (few : (rareDistances A).card≤2) :
    (∃ B ⊆ A, B.card=10 ∧ (spectrum B).card≤6 ∧ ¬TenPresented A) ∨
    ∃ B ⊆ A, B.card=9 ∧ (spectrum B).card≤6 ∧
      (∃ d : ℝ, MatchingOn B d ∧ (pairMultiplicity B d=1 ∨ pairMultiplicity B d=2)) ∧
      ¬NinePresented B := by
  classical
  have absent : ¬TenPresented A := fun h => by have := ten_rare h; omega
  by_cases wide : 7≤(spectrum A).card
  · rcases Erdos132.ThirteenGeometricCores.unconditional_cores size wide few with ten | nine
    · obtain ⟨B,sub,n,levels⟩ := ten
      exact Or.inl ⟨B,sub,n,levels,absent⟩
    · obtain ⟨B,sub,n,levels,_u,_,t,_,_,_,_,_,_,matching,_,mult⟩ := nine
      have restrict : MatchingOn B t :=
        fun v hv x hx y hy => matching v (sub hv) x (sub hx) y (sub hy)
      exact Or.inr ⟨B,sub,n,levels,⟨t,restrict,mult⟩,
        fun h => by have := nine_rare sub size h; omega⟩
  · obtain ⟨B,sub,n⟩ := exists_subset_card_eq (s:=A) (n:=10) (by omega)
    have le := card_le_card (spectrum_subset sub)
    exact Or.inl ⟨B,sub,n,by omega,absent⟩

/-- Discharge the two classification premises separately. Neither premise
assumes a multiplicity conclusion. -/
theorem consequent
    (ten : ∀ {A B : Finset Plane}, A.card=13 → (spectrum A).card≤7 → B⊆A →
      B.card=10 → (spectrum B).card≤6 → TenPresented A)
    (nine : ∀ {B : Finset Plane}, B.card=9 → (spectrum B).card≤6 →
      (∃ d : ℝ, MatchingOn B d ∧ (pairMultiplicity B d=1 ∨ pairMultiplicity B d=2)) →
      NinePresented B)
    {A : Finset Plane} (size : A.card=13) : 3≤(rareDistances A).card := by
  apply Erdos132.NineCoreUnrestricted.of_narrow A size
  intro narrow
  by_contra fail
  have few : (rareDistances A).card≤2 := by omega
  rcases missing_certificate size few with h | h
  · obtain ⟨B,sub,n,levels,unlisted⟩ := h
    exact unlisted (ten size narrow sub n levels)
  · obtain ⟨B,_sub,n,levels,short,unlisted⟩ := h
    exact unlisted (nine n levels short)

end Erdos132.ThirteenCatalogueReduction

#print axioms Erdos132.ThirteenCatalogueReduction.ten_rare
#print axioms Erdos132.ThirteenCatalogueReduction.nine_rare
#print axioms Erdos132.ThirteenCatalogueReduction.missing_certificate
#print axioms Erdos132.ThirteenCatalogueReduction.consequent
