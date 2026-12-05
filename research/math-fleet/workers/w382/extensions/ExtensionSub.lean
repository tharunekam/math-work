import ExtensionBlocked
namespace Erdos142Interval90.ExtensionClosure
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF
def verifies (m upper packed : Nat) : Bool :=
  (List.range 45).all (fun i => upper.testBit i || blocked m i (witness packed i))

theorem subset_upper {s : Nat → Bool} {m upper packed : Nat} (free : Free s 45)
    (contains : Contains s 45 m) (check : verifies m upper packed = true) :
    ∀ i < 45, s i = true → upper.testBit i = true := by
  intro i hi selected
  unfold verifies at check
  have h := List.all_eq_true.mp check i (List.mem_range.mpr hi)
  rcases Bool.or_eq_true_iff.mp h with bits | progression
  · exact bits
  · exact (blocked_false free contains progression selected).elim


#print axioms subset_upper
end Erdos142Interval90.ExtensionClosure
