import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3371
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity15599502743735 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15599502743735) (back : RightContains s 3371) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35163610549547 19
    [[23, 36], [25, 39], [18, 44], [29, 32, 35, 38], [40, 41, 42, 43]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3371 21 [15599502743735])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3371)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst word
  have cap := capacity15599502743735 free front back
  omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3371
