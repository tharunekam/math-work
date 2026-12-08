import SeventeenRegistered
import Finite18
import SmallNine
import LargeNineComplete
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294 PentominoHoleExclusions

theorem registered_nine_small :
    ∀ n∈([17,18,22,23,27,28] : List Nat), ConstrainedExcluded n 9 := by
  intro n small
  simp only [List.mem_cons,List.not_mem_nil,or_false] at small
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl
  · exact PentominoSeventeen.Physical.registered_nine17
  · exact PentominoSector18.Physical.no_nine_holes18
  · exact PentominoSmallNine.Physical.no_nine22
  · exact PentominoSmallNine.Physical.no_nine23
  · exact PentominoSmallNine.Physical.no_nine27
  · exact PentominoSmallNine.Physical.no_nine28

/-- The entire nine-hole disjunct of the exact registered H2 statement. -/
theorem registered_nine : ∀ n≥17, ConstrainedExcluded n 9 := by
  intro n hn F pack total each tight
  by_cases small : n<30
  · have ar := PentominoHoleExclusions.area pack
    change (BoardHoles n F).card+5*F.card=n^2 at ar
    rw [total] at ar
    exact registered_nine_small n (nine_small_sides n F.card hn small ar) F pack total each tight
  · exact registered_nine_large n (by omega) F pack total each tight

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.registered_nine_small
#print axioms PentominoPhysicalZones.registered_nine
