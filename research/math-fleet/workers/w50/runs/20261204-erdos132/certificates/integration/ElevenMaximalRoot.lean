import ElevenDeletion
import SparseDiameterCore
import MaximalRootSignatures

namespace Erdos132.ElevenMaximalRoot

open Finset Erdos132.PlanarGram Erdos132.NineTenReduction
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- The geometric inputs for the exhaustive eleven-site rooted search.
The short palette is global across all projections. Every site outside
the root has a diameter spoke into it, and all outside signatures are distinct. -/
theorem necessary (A : Finset Plane) (size : A.card=11) (few : (rareDistances A).card≤1) :
    ∃ D ∈ spectrum A, ∃ palette : Finset ℝ, ∃ B ⊆ A,
      palette=(spectrum A).erase D ∧ palette.card=4 ∧ 6≤B.card ∧ B.card≤9 ∧
      2≤pairMultiplicity A D ∧ pairMultiplicity A D≤7 ∧
      (∀ p ∈ B, ∀ q ∈ B, p≠q → dist p q ∈ palette) ∧
      (∀ p ∈ A, p ∉ B → ∃ q ∈ B, dist p q=D) ∧
      Function.Injective (fun x : Plane => fun p : B => dist x (p : Plane)) := by
  classical
  obtain ⟨D,hD,largest,five,only,lo,hi,_⟩ := ElevenDeletion.necessary A size few
  obtain ⟨⟨o,u⟩,pair,edge⟩ := mem_image.mp hD
  obtain ⟨_,_,ou⟩ := mem_offDiag.mp pair
  change dist o u=D at edge
  have pos : 0<D := edge ▸ dist_pos.mpr ou
  have bound (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : dist x y≤D := by
    by_cases same : x=y
    · simpa only [same,dist_self] using pos.le
    · exact largest _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,same⟩,rfl⟩)
  obtain ⟨S,hS,six,avoid⟩ := SparseDiameterCore.core (A:=A) (D:=D) (m:=5)
    (by decide) (by simpa using size) bound (by simpa using hi)
  have free (x : Plane) (hx : x∈S) (y : Plane) (hy : y∈S) : dist x y≠D := by
    intro eq
    by_cases same : x=y
    · exact pos.ne (by simpa only [same,dist_self] using eq)
    · exact avoid (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,same⟩,eq⟩)
  obtain ⟨B,sub,hSB,safe,extend⟩ := MaximalRootSignatures.maximal_root A S D pos hS free
  let palette := (spectrum A).erase D
  have four : palette.card=4 := by rw [show palette=(spectrum A).erase D by rfl,card_erase_of_mem hD,five]
  have incl : spectrum B ⊆ palette := by
    intro d hd
    obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp hd
    obtain ⟨xB,yB,ne⟩ := mem_offDiag.mp xy
    exact mem_erase.mpr ⟨safe x xB y yB,mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub xB,sub yB,ne⟩,rfl⟩⟩
  have maxNine : B.card≤9 := by
    by_contra! large
    obtain ⟨T,tB,ten⟩ := exists_subset_card_eq (show 10≤B.card by omega)
    have low := (NineTenComplete.nine_and_ten.2 T ten).1
    have high := card_le_card ((spectrum_mono tB).trans incl)
    omega
  have minSix : 6≤B.card := by
    have lower := card_le_card hSB
    omega
  have within (x : Plane) (hx : x∈B) (y : Plane) (hy : y∈B) (ne : x≠y) : dist x y∈palette :=
    incl (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩)
  exact ⟨D,hD,palette,B,sub,rfl,four,minSix,maxNine,lo,hi,within,extend,
    MaximalRootSignatures.distinguish B palette within (by omega)⟩

end Erdos132.ElevenMaximalRoot
#print axioms Erdos132.ElevenMaximalRoot.necessary
