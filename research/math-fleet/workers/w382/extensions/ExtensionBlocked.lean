import CatalogueCounts

namespace Erdos142Interval90.ExtensionClosure

open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF

/-- A base-1024 digit records a progression by its starting point and step. -/
def witness (packed i : Nat) : Nat := (packed >>> (10*i)) % 1024

def support (m i j : Nat) : Bool := decide (j=i) || m.testBit j

def blocked (m i code : Nat) : Bool :=
  let a := code % 64
  let d := code / 64
  decide (0 < d ∧ a + 3*d < 45) &&
    (support m i a && support m i (a+d) &&
     support m i (a+2*d) && support m i (a+3*d))

theorem blocked_false {s : Nat → Bool} {m i code : Nat} (free : Free s 45)
    (contains : Contains s 45 m) (h : blocked m i code = true) : s i ≠ true := by
  intro selected
  let a := code % 64
  let d := code / 64
  change (decide (0 < d ∧ a + 3*d < 45) &&
    (support m i a && support m i (a+d) &&
     support m i (a+2*d) && support m i (a+3*d))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have take (j : Nat) (hj : j < 45) (v : support m i j = true) : s j = true := by
    simp only [support,Bool.or_eq_true,decide_eq_true_eq] at v
    rcases v with rfl | bits
    · exact selected
    · exact contains j hj bits
  obtain ⟨⟨pos,hi⟩,⟨⟨v0,v1⟩,v2⟩,v3⟩ := h
  exact free a d pos hi (take _ (by omega) v0) (take _ (by omega) v1)
    (take _ (by omega) v2) (take _ hi v3)


end Erdos142Interval90.ExtensionClosure
