import SeventeenLocalBound
import Side17Physical
namespace PentominoSeventeen.Physical
open OMA.S_oeis_a214294
open PentominoHoleExclusions

def number (s t : Bool) : Nat := if s then (if t then 2 else 3) else (if t then 1 else 0)

theorem actual_bound {F : Board} (pack : IsPacking 17 F) (s t : Bool) :
    condition (number s t) (count F s t) (Box.horizontal (width s) (width t) (mask pack s t))
      (Box.vertical (width s) (width t) (mask pack s t))=true := by
  cases s <;> cases t <;> apply Local.all_counts (by decide) (actualData pack _ _)
  all_goals intro p _ hx hy; exact core_linear pack _ _ hx hy

theorem ten_holes17 {F : Board} (pack : IsPacking 17 F) : 10≤(holes F).card := by
  let h := fun s t => Box.horizontal (width s) (width t) (mask pack s t)
  let v := fun s t => Box.vertical (width s) (width t) (mask pack s t)
  have A := of_decide_eq_true (actual_bound pack false false)
  have B := of_decide_eq_true (actual_bound pack false true)
  have C := of_decide_eq_true (actual_bound pack true true)
  have D := of_decide_eq_true (actual_bound pack true false)
  change 7+charge 0 (v false false)≤3*count F false false+charge 1 (Box.mate 7 (h false false)) at A
  change 7+charge 1 (h false true)≤3*count F false true+charge 2 (Box.mate 8 (v false true)) at B
  change 7+charge 2 (v true true)≤3*count F true true+charge 3 (Box.mate 8 (h true true)) at C
  change 7+charge 3 (h true false)≤3*count F true false+charge 0 (Box.mate 7 (v true false)) at D
  have E₁ : h false true=Box.mate 7 (h false false) := horizontal_mates pack false true
  have E₂ : v true true=Box.mate 8 (v false true) := vertical_mates pack true true
  have E₃ : h true false=Box.mate 8 (h true true) := horizontal_mates pack true false
  have E₄ : v false false=Box.mate 7 (v true false) := vertical_mates pack false false
  rw [←E₁] at A
  rw [←E₂] at B
  rw [←E₃] at C
  rw [←E₄] at D
  have bound := cycle_bound A B C D
  have total := count_sum F
  omega

/-- Every actual 17-square packing leaves at least ten cells uncovered. -/
theorem registered_nine17 : ConstrainedExcluded 17 9 := by
  intro F pack nine _ _
  have result := ten_holes17 pack
  change (holes F).card=9 at nine
  omega

end PentominoSeventeen.Physical
#print axioms PentominoSeventeen.Physical.ten_holes17
#print axioms PentominoSeventeen.Physical.registered_nine17
