prelude
import Init

namespace Rule30FourGate

abbrev Cell := Bool × Bool

structure Window where
  x0 : Cell
  x1 : Cell
  x2 : Cell
  x3 : Cell
  x4 : Cell
  x5 : Cell

def advance (west here : Cell) : Cell :=
  let a := here.1 ^^ (west.2 || west.1)
  (a, here.2 ^^ (a || west.2))

def tick (w : Window) : Window :=
  ⟨w.x0, advance w.x0 w.x1, advance w.x1 w.x2, advance w.x2 w.x3,
   advance w.x3 w.x4, advance w.x4 w.x5⟩

def ticks : Nat → Window → Window
  | 0, w => w
  | n+1, w => ticks n (tick w)

def black (w : Window) : Bool :=
  w.x0.1 || w.x1.1 || w.x2.1 || w.x3.1 || w.x4.1 || w.x5.1

def input (a b c d e : Bool) : Window :=
  ⟨(false,true), (false,a), (false,b), (false,c), (false,d), (false,e)⟩

def defect (w : Window) : Bool :=
  black (ticks 4 w) || black (ticks 8 w) || black (ticks 12 w)

theorem six_sites : ∀ a b c d e : Bool, defect (input a b c d e) = true := by
  decide +kernel

end Rule30FourGate
#print axioms Rule30FourGate.six_sites
