import Init

namespace Erdos132.TorsionLensArithmetic

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def radius (x : Nat) : Nat := min (x%60) (60-x%60)
def units60 : List Nat := [1,7,11,13,17,19,23,29,31,37,41,43,47,49,53,59]

/-- Send the denominator phase to its first primitive step c, and represent
the two numerator positions as -j and c-j. -/
def pointRows (c : Nat) : List Nat :=
  (List.range c).filter fun j => units60.all fun h =>
    decide (radius (j*h)<radius (c*h) ∧ radius ((c-j)*h)<radius (c*h))

theorem order_three : pointRows 20 = [10] := by decide
theorem order_four : pointRows 15 = [] := by decide
theorem order_five : pointRows 12 = [6] := by decide

def oneRows (c : Nat) : List Nat :=
  (List.range 60).filter fun j => units60.all fun h => decide (radius (j*h)<radius (c*h))

theorem cuts_three : oneRows 20 = [0,6,10,15,18,42,45,50,54] := by decide
theorem cuts_four : oneRows 15 = [0,10,50] := by decide
theorem cuts_five : oneRows 12 = [0,6,10,50,54] := by decide

def prime : Nat := 2001721
def root : Nat := 274432
def mul (x y : Nat) : Nat := (x*y)%prime
def sqr (x : Nat) : Nat := mul x x

/-- Binary expansion of 420 is 256+128+32+4. -/
def raise420 (x : Nat) : Nat :=
  let x4 := sqr (sqr x)
  let x32 := sqr (sqr (sqr x4))
  let x128 := sqr (sqr x32)
  mul (mul x4 x32) (mul x128 (sqr x128))

def power (k : Nat) : Nat := go k 1 where
  go : Nat → Nat → Nat
    | 0, x => x
    | n+1, x => go n (mul x root)

theorem primitive420 :
    power 420=1 ∧ power 210≠1 ∧ power 140≠1 ∧ power 84≠1 ∧ power 60≠1 := by decide

def keep (x y : Nat) : Bool :=
  let iy := mul (power 105) (prime+1-y)
  let h := mul iy x
  let num := (mul (1+y) (sqr x)+h)%prime
  let den := (1+y+h)%prime
  decide (raise420 num=raise420 den)

def scan (y : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, i, x =>
    if keep x y then i::scan y n (i+1) (mul x root)
    else scan y n (i+1) (mul x root)

/-- Necessary phase indices after reducing the eight-term root relation
at the primitive 420th root above. They include every complex solution. -/
def candidates (b : Nat) := scan (power b) 420 0 1

theorem at_42 : candidates 42 = [0,105,147,210,273,315] := by decide
theorem at_70 : candidates 70 = [0,105,175,210,245,315] := by decide
theorem at_126 : candidates 126 = [0,105,189,210,231,315] := by decide
theorem at_294 : candidates 294 = [0,21,105,210,315,399] := by decide
theorem at_350 : candidates 350 = [0,35,105,210,315,385] := by decide
theorem at_378 : candidates 378 = [0,63,105,210,315,357] := by decide

end Erdos132.TorsionLensArithmetic
#print axioms Erdos132.TorsionLensArithmetic.order_three
#print axioms Erdos132.TorsionLensArithmetic.order_four
#print axioms Erdos132.TorsionLensArithmetic.order_five
#print axioms Erdos132.TorsionLensArithmetic.cuts_three
#print axioms Erdos132.TorsionLensArithmetic.cuts_four
#print axioms Erdos132.TorsionLensArithmetic.cuts_five
#print axioms Erdos132.TorsionLensArithmetic.primitive420
#print axioms Erdos132.TorsionLensArithmetic.at_42
#print axioms Erdos132.TorsionLensArithmetic.at_70
#print axioms Erdos132.TorsionLensArithmetic.at_126
#print axioms Erdos132.TorsionLensArithmetic.at_294
#print axioms Erdos132.TorsionLensArithmetic.at_350
#print axioms Erdos132.TorsionLensArithmetic.at_378
