prelude
import PackedOrbit

namespace Rule30Packed

/-- The single-row step records the black center cell before moving to the next line. -/
def prefixState : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 =>
    let p := prefixState n
    (next p.1, p.2 + if p.1.testBit n then 1 else 0)

def count (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count bits n + if bits n then 1 else 0

theorem prefix_eq (n : Nat) :
    prefixState n = (packed n, count (fun i => (packed i).testBit i) n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixState, packed, count, ih]


def advance : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, row, a => (row,a)
  | n+1, t, row, a => advance n (t+1) (next row) (a+if row.testBit t then 1 else 0)

theorem advance_spec (n t row a : Nat) (h : prefixState t=(row,a)) :
    prefixState (t+n)=advance n t row a := by
  induction n generalizing t row a with
  | zero => simpa [advance] using h
  | succ n ih =>
    have eq : prefixState (t+1)=(next row,a+if row.testBit t then 1 else 0) := by
      simp [prefixState,h]
    have step := ih (t+1) (next row) (a+if row.testBit t then 1 else 0) eq
    have index : t+(n+1)=(t+1)+n := by omega
    simpa only [advance,index] using step

end Rule30Packed

#print axioms Rule30Packed.prefix_eq
#print axioms Rule30Packed.advance_spec
