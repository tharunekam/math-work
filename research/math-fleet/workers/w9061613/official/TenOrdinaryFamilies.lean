import OddTen
import ResidueTwo
namespace PentominoPhysicalZones
open PentominoHoleExclusions

theorem ordinary_ten_families {n : Nat} (large : 30≤n) (residue : n%6≠0 ∧ n%6≠4) :
    ConstrainedExcluded n 10 := by
  by_cases evenCase : n%6=2
  · exact registered_ten_mod_two n large evenCase
  · exact registered_ten_odd n large (by omega)

theorem registered_ten35 : ConstrainedExcluded 35 10 := registered_ten_odd 35 (by decide) (by decide)
theorem registered_ten45 : ConstrainedExcluded 45 10 := registered_ten_odd 45 (by decide) (by decide)

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.ordinary_ten_families
#print axioms PentominoPhysicalZones.registered_ten35
#print axioms PentominoPhysicalZones.registered_ten45
