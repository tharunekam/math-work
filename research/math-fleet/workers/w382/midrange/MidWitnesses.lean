import IntervalSearch

namespace Erdos142Interval90.MiddleWitness
open FourTermInterval

private def valid (w bits : Nat) := ∀ a d : Fin w, 0 < d.val → a.val+3*d.val<w →
    ¬ (bits.testBit a.val = true ∧ bits.testBit (a.val+d.val) = true ∧
       bits.testBit (a.val+2*d.val) = true ∧ bits.testBit (a.val+3*d.val) = true)

private instance (w bits : Nat) : Decidable (valid w bits) := by unfold valid; infer_instance

private theorem free {w bits : Nat} (h : valid w bits) : Free bits.testBit w := by
  intro a d hd hi p q r t
  exact h ⟨a,by omega⟩ ⟨d,by omega⟩ hd hi ⟨p,q,r,t⟩

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem witness46 : ∃ s : Nat → Bool, Free s 46 ∧ count s 0 46 = 24 :=
  ⟨(62358727558071 : Nat).testBit, free (by decide +kernel), by decide +kernel⟩
#print axioms witness46

theorem witness52 : ∃ s : Nat → Bool, Free s 52 ∧ count s 0 52 = 26 :=
  ⟨(3223221937396365 : Nat).testBit, free (by decide +kernel), by decide +kernel⟩
#print axioms witness52

theorem witness56 : ∃ s : Nat → Bool, Free s 56 ∧ count s 0 56 = 28 :=
  ⟨(48778196568625845 : Nat).testBit, free (by decide +kernel), by decide +kernel⟩
#print axioms witness56

theorem witness58 : ∃ s : Nat → Bool, Free s 58 ∧ count s 0 58 = 29 :=
  ⟨(266968039410379227 : Nat).testBit, free (by decide +kernel), by decide +kernel⟩
#print axioms witness58

theorem witness60 : ∃ s : Nat → Bool, Free s 60 ∧ count s 0 60 = 30 :=
  ⟨(1068681371611943607 : Nat).testBit, free (by decide +kernel), by decide +kernel⟩
#print axioms witness60

end Erdos142Interval90.MiddleWitness
