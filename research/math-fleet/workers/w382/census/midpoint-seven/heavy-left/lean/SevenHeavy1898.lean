import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C1898
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity11589738914231 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 11589738914231) (back : RightContains s 1898) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34986990241642 19
    [[24, 38]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity11589801821111 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 11589801821111) (back : RightContains s 1898) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34986822993770 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 1898 21 [11589738914231, 11589801821111])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 1898)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity11589738914231 free front back
    omega
  · have cap := capacity11589801821111 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C1898
