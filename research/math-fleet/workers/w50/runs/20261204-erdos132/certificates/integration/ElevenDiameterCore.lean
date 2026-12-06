import ElevenDeletion
import SparseDiameterCore

namespace Erdos132.ElevenDiameterCore

open Finset Erdos132.PlanarGram Erdos132.NineTenReduction
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

/-- A putative eleven-site counterexample contains a six-site subconfiguration
on which the diameter is absent and at most four lengths are realized. -/
theorem six_of_eleven (A : Finset Plane) (size : A.card = 11) (few : (rareDistances A).card ≤ 1) :
    ∃ D ∈ spectrum A, rareDistances A = {D} ∧ ∃ B ⊆ A,
      B.card = 6 ∧ D ∉ spectrum B ∧ (spectrum B).card ≤ 4 := by
  classical
  obtain ⟨D,hD,biggest,five,rare,_,small,_⟩ := ElevenDeletion.necessary A size few
  have nonnegD : 0 ≤ D := by
    obtain ⟨⟨p,q⟩,_,eq⟩ := mem_image.mp hD
    exact eq ▸ (dist_nonneg : 0 ≤ dist p q)
  have upper (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) : dist x y ≤ D := by
    by_cases eq : x = y
    · simpa only [eq,dist_self] using nonnegD
    · exact biggest _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,eq⟩,rfl⟩)
  obtain ⟨B,hB,n,absent⟩ := SparseDiameterCore.core (m := 5) (by decide) size upper small
  have sub : spectrum B ⊆ (spectrum A).erase D := by
    intro d hd
    exact mem_erase.mpr ⟨fun eq => absent (eq ▸ hd),spectrum_mono hB hd⟩
  refine ⟨D,hD,rare,B,hB,n,absent,?_⟩
  simpa [card_erase_of_mem hD, five] using card_le_card sub

end Erdos132.ElevenDiameterCore
#print axioms Erdos132.ElevenDiameterCore.six_of_eleven
