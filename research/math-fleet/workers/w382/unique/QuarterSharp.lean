import Quarter22And23

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval

private theorem checked_bits {w m : Nat}
    (h : ∀ a : Fin w, ∀ d : Fin w, 0 < d.val → a.val + 3*d.val < w →
      ¬ (m.testBit a.val = true ∧ m.testBit (a.val+d.val) = true ∧
        m.testBit (a.val+2*d.val) = true ∧ m.testBit (a.val+3*d.val) = true)) :
    Free m.testBit w := by
  intro a d hd hi h0 h1 h2 h3
  exact h ⟨a,by omega⟩ ⟨d,by omega⟩ hd hi ⟨h0,h1,h2,h3⟩

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sharp22 : (∀ s : Nat → Bool, Free s 22 → count s 0 22 ≤ 13) ∧
    ∃ s : Nat → Bool, Free s 22 ∧ count s 0 22 = 13 :=
  ⟨fun _ h => upper22 h, (1803191 : Nat).testBit, checked_bits (by decide +kernel), by decide +kernel⟩

theorem sharp23 : (∀ s : Nat → Bool, Free s 23 → count s 0 23 ≤ 14) ∧
    ∃ s : Nat → Bool, Free s 23 ∧ count s 0 23 = 14 :=
  ⟨fun _ h => upper23 h, (7452855 : Nat).testBit, checked_bits (by decide +kernel), by decide +kernel⟩

#print axioms sharp22
#print axioms sharp23

end Erdos142Interval90.UniversalQuarters
