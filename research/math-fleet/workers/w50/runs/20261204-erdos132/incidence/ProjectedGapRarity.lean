import ProjectedGapBound
import CollinearRare

namespace Erdos132.ProjectedGapRarity

open Finset Erdos132.CollinearRare
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- Every occurrence of a physical length has the same absolute projected gap. -/
def Refines (A : Finset Plane) (f : Plane → ℚ) : Prop :=
  ∀ e ∈ A.offDiag, ∀ h ∈ A.offDiag, dist e.1 e.2 = dist h.1 h.2 →
    |f e.1-f e.2| = |f h.1-f h.2|

theorem multiplicity_le_pred (A : Finset Plane) (f : Plane → ℚ)
    (inj : Set.InjOn f (A : Set Plane)) (refines : Refines A f) (d : ℝ) :
    pairMultiplicity A d ≤ A.card - 1 := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  change E.card / 2 ≤ A.card - 1
  obtain empty | inhabited := E.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨e,he⟩ := inhabited
  obtain ⟨heA,hed⟩ := mem_filter.mp he
  apply Nat.div_le_of_le_mul
  apply le_trans ?_ (ProjectedGapBound.ordered_gap A f inj |f e.1-f e.2|)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpA,hpd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hpA,refines p hpA e heA (hpd.trans hed.symm)⟩

theorem all_realized (A : Finset Plane) (f : Plane → ℚ)
    (inj : Set.InjOn f (A : Set Plane)) (refines : Refines A f) :
    rareDistances A = A.offDiag.image (fun e => dist e.1 e.2) := by
  classical
  apply Finset.Subset.antisymm (Finset.filter_subset _ _)
  intro d hd
  exact mem_filter.mpr ⟨hd,realized_pos hd,(multiplicity_le_pred A f inj refines d).trans
    (Nat.sub_le _ _)⟩

theorem pred_le_rare (A : Finset Plane) (f : Plane → ℚ)
    (inj : Set.InjOn f (A : Set Plane)) (refines : Refines A f) :
    A.card - 1 ≤ (rareDistances A).card := by
  classical
  obtain empty | inhabited := A.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨m,hm,least⟩ := A.exists_min_image f inhabited
  rw [all_realized A f inj refines,← card_erase_of_mem hm]
  apply card_le_card_of_injOn (fun x => dist m x)
  · intro x hx
    obtain ⟨xm,xA⟩ := mem_erase.mp hx
    exact mem_image.mpr ⟨(m,x),mem_offDiag.mpr ⟨hm,xA,xm.symm⟩,rfl⟩
  · intro x hx y hy same
    obtain ⟨xm,xA⟩ := mem_erase.mp hx
    obtain ⟨ym,yA⟩ := mem_erase.mp hy
    have gaps := refines (m,x) (mem_offDiag.mpr ⟨hm,xA,xm.symm⟩)
      (m,y) (mem_offDiag.mpr ⟨hm,yA,ym.symm⟩) same
    change |f m-f x| = |f m-f y| at gaps
    rw [abs_of_nonpos (sub_nonpos.mpr (least x xA)),abs_of_nonpos (sub_nonpos.mpr (least y yA))] at gaps
    exact inj xA yA (by linarith only [gaps])

end Erdos132.ProjectedGapRarity

#print axioms Erdos132.ProjectedGapRarity.multiplicity_le_pred
#print axioms Erdos132.ProjectedGapRarity.all_realized
#print axioms Erdos132.ProjectedGapRarity.pred_le_rare
