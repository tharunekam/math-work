prelude
import WindowTransfer
import Init.Data.Int.Order

namespace Rule30SignedWindow

open Rule30WindowTransfer (rowValue)
open Rule30FullWindow (pairs)

def value (b : Bool) : Int := if b then 1 else 0

/-- Sign the event of a true pair-mask response according to its initial row measurement. -/
def crossing (start event : Bool) : Int :=
  if event then (if start then -1 else 1) else 0

def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => sum f k+f k

private theorem one (a b : Bool) : crossing a (a ^^ b)=value b-value a := by
  cases a <;> cases b <;> decide

/-- The signed number of positive true whole-window responses telescopes over arbitrarily
many consecutive windows, at every start age and every offset/phase. -/
theorem signed (T h t k : Nat) :
    sum (fun i=>crossing (rowValue (T+16*i) h t) (pairs (T+16*i) h t)) k =
      value (rowValue (T+16*k) h t)-value (rowValue T h t) := by
  induction k with
  | zero => simp [sum]
  | succ k ih =>
    rw [sum,ih,Rule30WindowTransfer.endpoint,one,
      show T+16*(k+1)=T+16*k+16 by omega]
    omega

theorem bounded (T h t k : Nat) :
    let tally := sum (fun i=>crossing (rowValue (T+16*i) h t) (pairs (T+16*i) h t)) k
    -1 ≤ tally ∧ tally ≤ 1 := by
  change -1≤_ ∧ _≤1
  rw [signed]
  cases rowValue (T+16*k) h t <;> cases rowValue T h t <;> decide

end Rule30SignedWindow
#print axioms Rule30SignedWindow.signed
#print axioms Rule30SignedWindow.bounded
