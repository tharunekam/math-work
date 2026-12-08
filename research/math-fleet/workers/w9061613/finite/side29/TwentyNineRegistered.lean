import TwentyNineLocal
import CyclicPhysical
namespace PentominoTwentyNine
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoTen.Physical

theorem actual_minimum {G : Board 29} (pack : IsPacking 29 G.val) : 12≤(holes G).card := by
  have certificate := PentominoCyclicBound.registered_bound table 1 3 pack (by
    intro s t
    cases s <;> cases t <;> exact sector (by decide) (count_lower G _ _) (actualData pack _ _)
      (actual_designated pack _ _) (core_linear pack _ _))
  simpa using certificate

theorem registered_eleven29 : ConstrainedExcluded 29 11 := by
  intro F pack eleven each _
  let G : Board 29 := ⟨F,by decide,each⟩
  have lower := actual_minimum (G:=G) pack
  change (holes G).card=11 at eleven
  omega

end PentominoTwentyNine
#print axioms PentominoTwentyNine.actual_minimum
#print axioms PentominoTwentyNine.registered_eleven29
