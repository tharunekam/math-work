import FleetResearch.W23.A401119.ModEightExhaustion
namespace MathFleet.W104.Degree28
open MathFleet.W23.A401119 OMA.S_oeis_a401119
theorem canonical_lower : 3 ≤ a 28 := by
  obtain ⟨hcard,hsubset⟩ := bracken_named_card_subset (k:=7) (by decide) (by decide)
  calc
    3 = (brackenNamedOrbitFamily (4*7)).card := hcard.symm
    _ ≤ (canonicalOrbitFamily (4*7)).card := Finset.card_le_card hsubset
    _ = a 28 := rfl
#print axioms canonical_lower
end MathFleet.W104.Degree28
