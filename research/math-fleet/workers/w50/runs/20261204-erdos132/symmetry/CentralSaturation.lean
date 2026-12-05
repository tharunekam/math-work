import AntipodalGeometry
import CentralAntipodalParity
import SaturatedEven

namespace Erdos132.CentralSaturation

open Finset Erdos132.AntipodalGeometry Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- A centrally symmetric even set with at least six sites and at least half
as many distinct lengths as sites has at least two globally rare distances. -/
theorem two_rare (A : Finset Plane) (symm : ClosedUnderNeg A) (m : ℕ)
    (num : A.card = 2*m) (large : 3 ≤ m)
    (many : m ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card) :
    2 ≤ (rareDistances A).card := by
  classical
  by_contra! few
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  have manyD : m ≤ D.card := by
    refine many.trans (Finset.card_le_card ?_)
    intro t ht
    simpa only [D,mem_image,mem_offDiag] using ht
  have total : D.card < (rareDistances A).card + A.card/2 := by
    refine lt_of_le_of_lt (Finset.card_le_card ?_)
      (Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega))
    intro t ht
    simpa only [D,mem_image,mem_offDiag] using ht
  have spectrum : D.card = m := by omega
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (rareDistances A).card by omega)
  obtain ⟨one,rest⟩ := Erdos132.FrequencyBudget.even_saturated_counts A m
    (by omega) num (by
      refine Eq.trans (congrArg Finset.card ?_) spectrum
      exact Finset.ext (fun t => by simp only [D,mem_image,mem_offDiag])) d hd (by omega)
  have all : AllAntipodal A := by
    intro x hx y hy diff
    have realized : dist x y ∈ A.offDiag.image (fun p => dist p.1 p.2) :=
      mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,diff⟩,rfl⟩
    have odd : Odd (pairMultiplicity A (dist x y)) := by
      by_cases same : dist x y = d
      · rw [same,one]
        exact ⟨0,rfl⟩
      · rw [rest _ realized same,num]
        exact ⟨m,by omega⟩
    obtain ⟨z,hz,len⟩ := Erdos132.CentralParity.antipodal_of_odd A symm _ odd
    exact ⟨z,hz,len.symm⟩
  have bound := card_le_four A symm all
  omega

end Erdos132.CentralSaturation

#print axioms Erdos132.CentralSaturation.two_rare
