import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3740
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity13476995053931 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13476995053931) (back : RightContains s 3740) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34380139466396 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15405458396903 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15405458396903) (back : RightContains s 3740) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34362557992604 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3740 21 [13476995053931, 15405458396903])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3740)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity13476995053931 free front back
    omega
  · have cap := capacity15405458396903 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3740
