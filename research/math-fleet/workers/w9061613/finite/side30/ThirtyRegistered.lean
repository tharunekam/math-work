import ThirtyLocal
import CyclicPhysical

namespace PentominoThirty
open OMA.S_oeis_a214294
open PentominoSeventeen
open PentominoHoleExclusions PentominoTen.Physical

theorem minimum {G : Board 30} (pack : IsPacking 30 G.val) : 11≤(holes G).card := by
  let h := fun s t => Box.horizontal 14 14 (mask pack s t)
  let v := fun s t => Box.vertical 14 14 (mask pack s t)
  have gh (s t : Bool) : Tips.good (h s t)=true := by
    cases s <;> cases t <;> exact Tips.real_edge_good (actualData pack _ _) false
  have gv (s t : Bool) : Tips.good (v s t)=true := by
    cases s <;> cases t <;> exact Tips.real_edge_good (actualData pack _ _) true
  have mh (s t : Bool) : h s (!t)=Box.mate 14 (h s t) := by
    cases s <;> cases t <;> exact horizontal_mates pack _ _
  have mv (s t : Bool) : v (!s) t=Box.mate 14 (v s t) := by
    cases s <;> cases t <;> exact vertical_mates pack _ _
  have localPass (s t : Bool) :
      condition (PentominoCyclicBound.cornerNumber s t) (count G s t) (h s t) (v s t)=true := by
    have relaxed_test : relaxed (PentominoCyclicBound.cornerNumber s t)
        (count G s t) (h s t) (v s t)=true := by
      cases s <;> cases t <;> exact sector (by decide) (count_lower G _ _) (actualData pack _ _)
        (actual_designated pack _ _) (core_linear pack _ _)
    simpa only [relaxed,←mh s t,←mv s t,gh,gv,Bool.not_true,Bool.false_or] using relaxed_test
  have total := PentominoCyclicBound.registered_bound table 3 8 pack (by
    intro s t
    cases s <;> cases t <;> exact localPass _ _)
  omega

theorem registered_ten30 : ConstrainedExcluded 30 10 := by
  intro F pack ten each _
  let G : Board 30 := ⟨F,by decide,each⟩
  have lower := minimum (G:=G) pack
  change (holes G).card=10 at ten
  omega

end PentominoThirty
#print axioms PentominoThirty.minimum
#print axioms PentominoThirty.registered_ten30
