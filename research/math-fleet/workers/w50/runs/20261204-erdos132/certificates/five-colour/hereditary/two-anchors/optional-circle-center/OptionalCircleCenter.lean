import CanonicalCenterLeaf
import FiveMain
import SixMain

/-!
This specializes the published proof of erdos-132.R1.H2.R1.H2.R2.H1
by @DPS0340 at k=2. The remaining sizes five and six use the already
checked unrestricted W50 theorems. The upstream proof and canonical
reduction files are compiled byte-for-byte from the pinned upstream tree.
-/

namespace Erdos132.OptionalCircleCenter
open OMA.S_erdos_132 (rareDistances)

theorem two_rare {A : Finset (EuclideanSpace ℝ (Fin 2))} {o : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (size : 5≤A.card) (geometry : ∀x∈A,x=o ∨ dist o x=r) :
    2≤(rareDistances A).card := by
  by_cases large : 7≤A.card
  · apply OMA.solution A o r _ 2 (by omega)
    intro x hx
    rcases geometry x hx with eq | onCircle
    · exact Or.inl eq
    · exact Or.inr ((dist_comm x o).trans onCircle)
  · have choices : A.card=5 ∨ A.card=6 := by omega
    rcases choices with five | six
    · exact FiveSites.two_rare_of_card_five A five
    · exact SixSites.two_rare_of_card_six A six

/-- Thus a hypothetical failure has an actual noncentral and off-circle
observer for each specified center and radius. -/
theorem observer {A : Finset (EuclideanSpace ℝ (Fin 2))} {o : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (size : 5≤A.card) (rare : (rareDistances A).card≤1) :
    ∃x∈A,x≠o ∧ dist o x≠r := by
  classical
  by_contra none
  have locations (x : EuclideanSpace ℝ (Fin 2)) (hx : x∈A) : x=o ∨ dist o x=r := by
    by_cases center : x=o
    · exact Or.inl center
    · right
      by_contra off
      exact none ⟨x,hx,center,off⟩
  have result := two_rare size locations
  omega

end Erdos132.OptionalCircleCenter
#print axioms OMA.solution
#print axioms Erdos132.OptionalCircleCenter.two_rare
#print axioms Erdos132.OptionalCircleCenter.observer
