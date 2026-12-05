import R90AComplete
import R90BComplete

namespace Erdos142Interval90.PrefixRegion
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.Orientation Erdos142Interval90.Wide

theorem boundary_upper {s : Nat → Bool} (free : Free s 90)
    (left : mask s 0 20 = 377783) (right : mask (reflect 90 s) 0 24 = 12957879) :
    count s 0 90 ≤ 40 :=
  two_ends R90AComplete.bound R90BComplete.bound free left right

private def w : Nat := 1146621549513124967184974775
private def valid := ∀ a : Fin 90, ∀ d : Fin 30, 0 < d.val → a.val+3*d.val<90 →
  ¬ (w.testBit a.val = true ∧ w.testBit (a.val+d.val) = true ∧
      w.testBit (a.val+2*d.val) = true ∧ w.testBit (a.val+3*d.val) = true)
private instance : Decidable valid := by unfold valid; infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem witness_free : Free w.testBit 90 := by
  have checked : valid := by decide +kernel
  intro a d hd hi p q r t
  exact checked ⟨a,by omega⟩ ⟨d,by omega⟩ hd hi ⟨p,q,r,t⟩

theorem boundary_sharp : ∃ s : Nat → Bool, Free s 90 ∧ mask s 0 20 = 377783 ∧
    mask (reflect 90 s) 0 24 = 12957879 ∧ count s 0 90 = 40 :=
  ⟨w.testBit,witness_free,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms boundary_upper
#print axioms boundary_sharp
end Erdos142Interval90.PrefixRegion
