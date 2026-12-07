import MidpointPacking

namespace Erdos142Interval90.MidpointEight.C3527
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity5777228085479 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 5777228085479) (back : RightContains s 3527) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34464226872775 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity6081895663335 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 6081895663335) (back : RightContains s 3527) :
    count s 45 45 ≤ 19 := by
  cases active : s (45+24) with
  | false =>
    apply MidpointPacking.upper free (by decide) front back 35151908310471 19
      [[17, 28], [35, 36, 37, 38], [39, 40, 41, 42]] [24] (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro j member
    have same : j = 24 := by simpa using member
    simpa only [same] using active
  | true =>
    have selected := add_right back active
    exact MidpointPacking.upper free (by decide) front selected 32952885054919 19
      [[17, 28], [30, 36, 42], [37, 38, 39, 40]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (covered : Alternatives 3527 20 [5777228085479, 6081895663335])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3527)
    (left : 20 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := covered free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have bound := capacity5777228085479 free front back
    omega
  · have bound := capacity6081895663335 free front back
    omega

#print axioms excluded
end Erdos142Interval90.MidpointEight.C3527
