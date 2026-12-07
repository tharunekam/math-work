import Std

namespace Erdos142Interval90.CrossingData

structure Record where
  left : Nat
  right : Nat
  a : Nat
  d : Nat
  b : Nat
  e : Nat

def sites (a d : Nat) : List Nat := [a,a+d,a+2*d,a+3*d]

def on (l r i : Nat) : Bool :=
  if i < 45 then l.testBit i else r.testBit (89-i)

def progression (l r a d : Nat) : Bool :=
  decide (0 < d ∧ a+d < 45 ∧ 45 ≤ a+2*d ∧ a+3*d < 90) &&
    (sites a d).all (on l r)

def Record.valid (w : Record) : Bool :=
  progression w.left w.right w.a w.d && progression w.left w.right w.b w.e &&
    (sites w.a w.d).all (fun x => !(sites w.b w.e).contains x)

end Erdos142Interval90.CrossingData
