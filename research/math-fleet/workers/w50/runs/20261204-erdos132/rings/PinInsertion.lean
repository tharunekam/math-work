import TwoRingGeometry

namespace Erdos132.PinInsertion

open Finset
open Erdos132.CircleIncidence (Plane)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- The lengths of possible new edges after inserting one site. -/
noncomputable def pin (A : Finset Plane) (o : Plane) : Finset ℝ :=
  A.image (fun x => dist x o)

/-- Outside the pin spectrum no ordered pair at this distance is added. -/
theorem multiplicity_unchanged (A : Finset Plane) (o : Plane) (d : ℝ)
    (missing : d ∉ pin A o) :
    pairMultiplicity (A ∪ {o}) d = pairMultiplicity A d := by
  classical
  have same : ((A ∪ {o}).offDiag.filter (fun p => dist p.1 p.2 = d)) =
      (A.offDiag.filter (fun p => dist p.1 p.2 = d)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨pair,len⟩ := mem_filter.mp hp
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp pair
      rcases mem_union.mp hx with xa|xo <;> rcases mem_union.mp hy with ya|yo
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨xa,ya,ne⟩,len⟩
      · have eq : p.2 = o := mem_singleton.mp yo
        exact False.elim (missing (mem_image.mpr ⟨p.1,xa,by simpa only [eq] using len⟩))
      · have eq : p.1 = o := mem_singleton.mp xo
        have h : dist p.2 o = d := by
          rw [dist_comm p.2 o]
          simpa only [eq] using len
        exact False.elim (missing (mem_image.mpr ⟨p.2,ya,h⟩))
      · exact False.elim (ne ((mem_singleton.mp xo).trans (mem_singleton.mp yo).symm))
    · intro hp
      obtain ⟨pair,len⟩ := mem_filter.mp hp
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp pair
      exact mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨mem_union_left _ hx,mem_union_left _ hy,ne⟩,len⟩
  unfold pairMultiplicity
  rw [same]

/-- Inserting a site can destroy rarity only for lengths incident to it.
This holds even when the site already belongs to the configuration. -/
theorem rare_subset (A : Finset Plane) (o : Plane) :
    rareDistances A ⊆ rareDistances (A ∪ {o}) ∪ pin A o := by
  classical
  intro d hd
  by_cases seen : d ∈ pin A o
  · exact mem_union_right _ seen
  · apply mem_union_left
    obtain ⟨realized,pos,cap⟩ := mem_filter.mp hd
    obtain ⟨p,pair,len⟩ := mem_image.mp realized
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp pair
    have cardle : A.card ≤ (A ∪ {o}).card :=
      card_le_card (fun _ h => mem_union_left _ h)
    have same := multiplicity_unchanged A o d seen
    exact mem_filter.mpr ⟨mem_image.mpr
      ⟨p,mem_offDiag.mpr ⟨mem_union_left _ hx,mem_union_left _ hy,ne⟩,len⟩,
      same.symm ▸ pos,same.symm ▸ cap.trans cardle⟩

theorem rare_loss (A : Finset Plane) (o : Plane) :
    (rareDistances A).card ≤ (rareDistances (A ∪ {o})).card + (pin A o).card := by
  classical
  exact (card_le_card (rare_subset A o)).trans (card_union_le _ _)

end Erdos132.PinInsertion

#print axioms Erdos132.PinInsertion.multiplicity_unchanged
#print axioms Erdos132.PinInsertion.rare_subset
#print axioms Erdos132.PinInsertion.rare_loss
