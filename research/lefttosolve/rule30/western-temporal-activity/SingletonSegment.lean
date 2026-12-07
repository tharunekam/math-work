prelude
import PackedOrbit
import PairTransfer

namespace Rule30SingletonSegment
open Rule30SharpFlipTransfer (Orbit flips)
open Rule30PairTransfer (pairs)
open Rule30Packed (read next packed)

/-- A row with time included in the lookup coordinate. -/
def packedState (t : Nat) (z : Int) := read (packed t) (z+(t:Int))

def advance : Nat → Nat → Nat
  | 0, row => row
  | n+1, row => advance n (next row)

theorem packed_add (a n : Nat) : packed (a+n)=advance n (packed a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change packed (a+(n+1))=advance n (next (packed a))
    rw [show a+(n+1)=(a+1)+n by omega]
    exact ih (a+1)

def fromRow (row a t : Nat) (z : Int) :=
  read (advance t row) (z+((a+t:Nat):Int))

theorem agree (a row : Nat) (verified : packed a=row) (t : Nat) (z : Int) :
    packedState (a+t) z=fromRow row a t z := by
  unfold packedState fromRow
  rw [packed_add,verified]

theorem flips_at (a row : Nat) (verified : packed a=row) (z : Int) (n : Nat) :
    flips packedState a z n=flips (fromRow row a) 0 z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [flips,ih,Nat.zero_add]
    rw [agree a row verified n z,show a+n+1=a+(n+1) by omega,agree a row verified (n+1) z]

theorem pairs_at (a row : Nat) (verified : packed a=row) (z : Int) (n : Nat) :
    pairs packedState a z n=pairs (fromRow row a) 0 z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairs,ih,Nat.zero_add]
    rw [agree a row verified n (z-1),agree a row verified n z]

theorem orbit_eq (x : Orbit) (seed : ∀ i, x 0 i=decide (i=0))
    (law : Rule30SharpFlipTransfer.Law x) : packedState=x := by
  funext t i
  exact Rule30Packed.orbit_correct x seed law t i

end Rule30SingletonSegment
#print axioms Rule30SingletonSegment.packed_add
#print axioms Rule30SingletonSegment.flips_at
#print axioms Rule30SingletonSegment.pairs_at
#print axioms Rule30SingletonSegment.orbit_eq
