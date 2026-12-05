import FleetResearch.W23.A401119.FiveFamilyCount
namespace MathFleet.W104.Degree30
open OMA.S_oeis_a401119 MathFleet.W23.A401119
theorem canonical_lower : 17 ≤ a 30 := by
  have lower := two_totient_add_one_le_a_of_mod_four (n:=30) (by decide) (by decide)
  rwa [show 2*Nat.totient (30/2)+1=17 by decide +kernel] at lower
#print axioms canonical_lower
end MathFleet.W104.Degree30
