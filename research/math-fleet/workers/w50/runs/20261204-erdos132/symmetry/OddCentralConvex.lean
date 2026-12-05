import AntipodalDeletion
import CentralAbout
import OMAReductions.R_erdos_132_R1_H1_R1

namespace Erdos132.CentralSaturation

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open OMA.R_erdos_132_R1_H1_R1 (H1 H3)
open scoped Classical

private noncomputable def spectrum (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun p => dist p.1 p.2)

private theorem spectrum_mono {B A : Finset Plane} (inside : B ⊆ A) : spectrum B ⊆ spectrum A := by
  intro d hd
  obtain ⟨⟨p,q⟩,e,rfl⟩ := mem_image.mp hd
  obtain ⟨bp,bq,n⟩ := mem_offDiag.mp e
  exact mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨inside bp,inside bq,n⟩,rfl⟩

/-- Deleting a single site to obtain an even convex core of size at least
eight suffices for two rare distances. The canonical Altman and rigidity
theorems supply the two geometric inputs. -/
theorem odd_of_convex_erase (altman : H1) (rigidity : H3) (A : Finset Plane) (o : Plane)
    (oa : o ∈ A) (m : ℕ) (num : A.card=2*m+1) (large : 4 ≤ m)
    (position : Erdos132.AntipodalHull.InConvexPosition (A.erase o)) :
    2 ≤ (rareDistances A).card := by
  classical
  let B := A.erase o
  have cb : B.card = 2*m := by
    change (A.erase o).card = _
    rw [card_erase_of_mem oa,num]
    omega
  have inside : B ⊆ A := erase_subset _ _
  have core : m ≤ (spectrum B).card := by
    have lower := altman B position
    have h : B.card / 2 ≤ (spectrum B).card := by
      refine lower.trans (card_le_card ?_)
      intro d hd
      simpa only [spectrum,mem_image,mem_offDiag] using hd
    omega
  by_contra! few
  have total : (spectrum A).card < (rareDistances A).card + A.card/2 := by
    refine lt_of_le_of_lt (card_le_card ?_)
      (Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega))
    intro d hd
    simpa only [spectrum,mem_image,mem_offDiag] using hd
  have sub := spectrum_mono inside
  have counts := card_le_card sub
  have coreCard : (spectrum B).card = m := by omega
  have equal : spectrum B = spectrum A := eq_of_subset_of_card_le sub (by omega)
  have evenB : Even B.card := ⟨m,by omega⟩
  have cardK : (B.offDiag.image (fun p => dist p.1 p.2)).card = B.card/2 := by
    calc
      _ = (spectrum B).card := congrArg Finset.card
        (Finset.ext (fun d => by simp only [spectrum,mem_image,mem_offDiag]))
      _ = B.card/2 := by omega
  have noNew : ∀ z ∈ B, dist o z ∈ B.offDiag.image (fun p => dist p.1 p.2) := by
    intro z hz
    have present : dist o z ∈ spectrum A := mem_image.mpr
      ⟨(o,z),mem_offDiag.mpr ⟨oa,inside hz,(mem_erase.mp hz).1.symm⟩,rfl⟩
    rw [← equal] at present
    simpa only [spectrum,mem_image,mem_offDiag] using present
  have enough := (rigidity.2 B position evenB (by omega) cardK o (notMem_erase _ _) noNew).1
  have restore : insert o B = A := insert_erase oa
  rw [restore] at enough
  omega

/-- An odd centrally symmetric set of at least nine sites has two rare
distances whenever deleting at most two sites puts it in convex position. -/
theorem near_convex_odd_of_inputs (altman : H1) (rigidity : H3) (A C : Finset Plane)
    (o : Plane) (symm : SymmetricAbout A o) (odd : Odd A.card)
    (inside : C ⊆ A) (position : Erdos132.AntipodalHull.InConvexPosition C)
    (large : 9 ≤ A.card) (near : A.card ≤ C.card+2) : 2 ≤ (rareDistances A).card := by
  obtain ⟨m,size⟩ := odd
  have oa : o ∈ A := by
    by_contra absent
    obtain ⟨k,card⟩ := Erdos132.CentralParity.even_card_without_origin
      (A.map (recenter o).toEquiv.toEmbedding) (recentered_closed A o symm) (recentered_absent A o absent)
    rw [card_map] at card
    omega
  have reflection : ∀ z ∈ A, AffineEquiv.pointReflection ℝ o z ∈ A := by
    intro z hz
    rw [AffineEquiv.pointReflection_apply,vsub_eq_sub,vadd_eq_add]
    have heq : o-z+o = o+o-z := by abel
    rw [heq]
    exact symm z hz
  exact odd_of_convex_erase altman rigidity A o oa m (by omega) (by omega)
    (Erdos132.AntipodalHull.erase_center_convex A C o reflection oa inside position (by omega) near)

end Erdos132.CentralSaturation

#print axioms Erdos132.CentralSaturation.odd_of_convex_erase
#print axioms Erdos132.CentralSaturation.near_convex_odd_of_inputs
