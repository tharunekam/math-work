import TruthSelections

namespace Erdos142Interval90.PackedFree
open FourTermInterval

def aligned (w d : Nat) :=
  ((w &&& (w >>> d)) &&& (w >>> (2*d))) &&& (w >>> (3*d))

def check (n w : Nat) : Bool :=
  (List.range n).all (fun d => decide (d = 0 ∨ aligned w d = 0))

theorem shift_at (w a d : Nat) : (w >>> d).testBit a = w.testBit (a+d) := by
  simp [Nat.testBit_shiftRight,Nat.add_comm]

/-- A single natural-number intersection simultaneously tests every start
for one physical common difference. -/
theorem sound (n w : Nat) (ok : check n w = true) : Free w.testBit n := by
  intro a d pos room p0 p1 p2 p3
  have row := of_decide_eq_true (List.all_eq_true.mp ok d (List.mem_range.mpr (by omega)))
  rcases row with zero | empty
  · omega
  · have eq := congrArg (fun v : Nat => v.testBit a) empty
    simp [aligned,Nat.testBit_and,shift_at,p0,p1,p2,p3] at eq

end Erdos142Interval90.PackedFree
