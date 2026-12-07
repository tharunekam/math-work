import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3698
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity26404234422509 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26404234422509) (back : RightContains s 3698) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34233054170738 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26437461530269 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26437461530269) (back : RightContains s 3698) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34085464444530 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26443687980317 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26443687980317) (back : RightContains s 3698) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34677836516978 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26450396763805 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26450396763805) (back : RightContains s 3698) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34087083445874 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3698 21 [26404234422509, 26437461530269, 26443687980317, 26450396763805])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3698)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · have cap := capacity26404234422509 free front back
    omega
  · have cap := capacity26437461530269 free front back
    omega
  · have cap := capacity26443687980317 free front back
    omega
  · have cap := capacity26450396763805 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3698
