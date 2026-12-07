import ElevenCappedCatalogue
import PatternMultiplicity
import EvenDeletionTransfer

namespace Erdos132.ElevenCappedCatalogue
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open Erdos132.NineTenReduction (spectrum)
open Erdos132.EvenDeletionTransfer (DiameterEnd)
open scoped Classical

/-- A positional and hue chart for one of the 31 eleven-site candidates. -/
def Covered (A : Finset Plane) : Prop :=
  ∃ w ∈ words, ∃ p : Fin 11 ≃ A, ∃ d : Fin 5 ≃ spectrum A,
    ∀ i j, i<j → dist (p i).val (p j).val=(d (colour w i j)).val

theorem balanced_of_covered (A : Finset Plane) (cover : Covered A)
    (cap : ∀ t∈spectrum A, pairMultiplicity A t≤13) :
    ∀ z∈A, ∀ t∈spectrum A, (A.filter fun y => dist z y=t).card=2 := by
  classical
  obtain ⟨w,hw,p,d,edges⟩ := cover
  have pos (r : Fin 5) : 0 < (d r).val := by
    obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp (d r).property
    change dist a b = (d r).val at eq
    exact eq ▸ dist_pos.mpr (mem_offDiag.mp hab).2.2
  let x : Fin 5 → ℝ := fun r => (d r).val^2
  have inj : Function.Injective x := by
    intro r s same
    apply d.injective
    apply Subtype.ext
    exact (sq_eq_sq₀ (pos r).le (pos s).le).mp same
  have sq (i j : Fin 11) (ij : i<j) : sqDist (p i).val (p j).val=x (colour w i j) :=
    congrArg (fun z : ℝ => z^2) (edges i j ij)
  have small (r : Fin 5) : multiplicity w r≤13 := by
    have eq := Erdos132.PatternMultiplicity.pair_count A p (colour w) x inj sq
      (pos r).le (rfl : (d r).val^2=x r)
    exact eq ▸ cap _ (d r).property
  have recognized := unique_capped w hw small
  intro z hz t ht
  let i := p.symm ⟨z,hz⟩
  let r := d.symm ⟨t,ht⟩
  have zi : (p i).val=z := congrArg Subtype.val (p.apply_symm_apply ⟨z,hz⟩)
  have tr : (d r).val=t := congrArg Subtype.val (d.apply_symm_apply ⟨t,ht⟩)
  rw [←zi,←tr]
  have row := Erdos132.PatternMultiplicity.row_count A p (colour w) x inj sq i
    (pos r) (rfl : (d r).val^2=x r)
  apply row.trans
  change degree w i r=2
  rw [recognized]
  exact regular_degrees i r

/-- Geometric twelve-site conclusion with the capped deletion classification
as an explicit hypothesis. Only deletions at diameter endpoints are needed. -/
theorem twelve_six (A : Finset Plane) (size : A.card=12) (many : 6≤(spectrum A).card)
    (classify : ∀ v∈A, DiameterEnd A v → (spectrum (A.erase v)).card=5 →
      (∀ t∈spectrum (A.erase v), pairMultiplicity (A.erase v) t≤13) → Covered (A.erase v)) :
    2≤(rareDistances A).card := by
  apply Erdos132.EvenDeletionTransfer.even_of_balanced_deletions A 6 (by decide) size many
  intro v hv diam count cap
  exact balanced_of_covered _ (classify v hv diam count cap) cap

end Erdos132.ElevenCappedCatalogue

#print axioms Erdos132.ElevenCappedCatalogue.balanced_of_covered
#print axioms Erdos132.ElevenCappedCatalogue.twelve_six
