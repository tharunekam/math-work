import PhysicalChoices

namespace Erdos142Interval90.SevenProjection
open FourTermInterval Erdos142Interval90.CentralFibre Erdos142Interval90.PhysicalChoices

theorem restrict {small large k : Nat} {words : List Nat} (subset : small &&& large = small)
    (bounded : words.all (fun w => decide (w < 2^45)) = true)
    (coverage : Alternatives small k words) :
    Alternatives large k (words.filter (fun w => compatible w large)) := by
  intro s free back enough
  have smaller : RightContains s small := by
    intro j inside bit
    have same := congrArg (fun n : Nat => n.testBit j) subset
    have on : large.testBit j = true := by
      simpa only [Nat.testBit_and, bit, Bool.true_and] using same
    exact back j inside on
  obtain ⟨w, member, front⟩ := coverage free smaller enough
  have size : w < 2^45 := of_decide_eq_true (List.all_eq_true.mp bounded w member)
  exact ⟨w, List.mem_filter.mpr ⟨member, compatible_of_present free size front back⟩, front⟩

#print axioms restrict
end Erdos142Interval90.SevenProjection
