import FiniteRealDifferences
import ProjectedGapRarity

namespace Erdos132.DisplacementRarity

open Finset Erdos132.CollinearRare
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- Every pair giving the same distance has the same displacement, up to reversal. -/
def Determines (A : Finset Plane) : Prop :=
  ∀ e ∈ A.offDiag, ∀ h ∈ A.offDiag, dist e.1 e.2=dist h.1 h.2 →
    e.1-e.2=h.1-h.2 ∨ e.1-e.2= -(h.1-h.2)

theorem signature (A : Finset Plane) (determines : Determines A) :
    (∀ d : ℝ, pairMultiplicity A d ≤ A.card-1) ∧
      rareDistances A=A.offDiag.image (fun p => dist p.1 p.2) ∧
      A.card-1 ≤ (rareDistances A).card := by
  obtain ⟨f,injective⟩ := FiniteRealDifferences.separating A
  have refines : ProjectedGapRarity.Refines A f := by
    intro e he h hh equal
    apply abs_eq_abs.mpr
    rcases determines e he h hh equal with same | opposite
    · left
      simpa only [map_sub] using congrArg f same
    · right
      simpa only [map_neg,map_sub] using congrArg f opposite
  exact ⟨ProjectedGapRarity.multiplicity_le_pred A f injective refines,
    ProjectedGapRarity.all_realized A f injective refines,
    ProjectedGapRarity.pred_le_rare A f injective refines⟩

end Erdos132.DisplacementRarity

#print axioms Erdos132.DisplacementRarity.signature
