import FrequencyBudget
import OMAReductions.R_erdos_132_R1_H1_R1

namespace Erdos132.CentralSaturation

open Finset
open OMA.S_erdos_132 (rareDistances)
open OMA.R_erdos_132_R1_H1_R1 (H1 H3)
open scoped Classical

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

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
    (position : ∀ v ∈ A.erase o, v ∉ convexHull ℝ (↑((A.erase o).erase v) : Set Plane)) :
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

end Erdos132.CentralSaturation

#print axioms Erdos132.CentralSaturation.odd_of_convex_erase
