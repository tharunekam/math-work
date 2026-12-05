import Extrema

namespace FourTermInterval.Extrema

private def termsAtStep (m d : Nat) := m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d))

def realizes (n k m : Nat) : Bool :=
  decide (count m.testBit 0 n = k) && decide (mask m.testBit 0 n = m) &&
    (List.range n).all fun d => d == 0 || termsAtStep m d == 0

theorem realized {n k m : Nat} (h : realizes n k m = true) :
    Free m.testBit n ∧ count m.testBit 0 n = k ∧ mask m.testBit 0 n = m := by
  simp only [realizes, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1⟩
  intro a d hd hend h0 h1 h2 h3
  have step := List.all_eq_true.mp h.2 d (List.mem_range.mpr (by omega))
  have ne : d ≠ 0 := by omega
  have empty : termsAtStep m d = 0 := by simpa [ne] using step
  have hb := congrArg (fun v : Nat => v.testBit a) empty
  simp only [termsAtStep, Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hb
  rw [Nat.add_comm d a, Nat.add_comm (2*d) a, Nat.add_comm (3*d) a, h0, h1, h2, h3] at hb
  contradiction

end FourTermInterval.Extrema
