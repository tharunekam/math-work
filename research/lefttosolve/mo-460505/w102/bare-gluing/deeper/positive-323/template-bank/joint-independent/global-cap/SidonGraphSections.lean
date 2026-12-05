import Init

namespace W102.SidonGraphSections

set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- Coordinates in the power basis for the ternary field with a³ = a + 1. -/
def encode (a b c : Nat) : Nat := a%3 + 3*(b%3) + 9*(c%3)

def plus (x y : Nat) : Nat :=
  encode (x%3+y%3) (x/3%3+y/3%3) (x/9%3+y/9%3)

def times (x y : Nat) : Nat :=
  let a := x%3
  let b := x/3%3
  let c := x/9%3
  let d := y%3
  let e := y/3%3
  let f := y/9%3
  let u := b*f+c*e
  let v := c*f
  encode (a*d+u) (a*e+b*d+u+v) (a*f+b*e+c*d+v)

def frobenius (x : Nat) : Nat :=
  let a := x%3
  let b := x/3%3
  let c := x/9%3
  encode (a+b+c) (b+2*c) c

def value (fourth : Bool) (a b x : Nat) : Nat :=
  let square := times x x
  let head := if fourth then times square square else square
  let middle := if fourth then x else frobenius x
  plus head (plus (times a middle) (times b (frobenius (frobenius x))))

def tripleFibres (fourth : Bool) (a b : Nat) : Nat :=
  let values := (List.range 27).map (value fourth a b)
  ((List.range 27).filter fun y => values.count y == 3).length

/-- Four fibres of the complementary section x²+x³ have exactly three points. -/
theorem square_has_four_triple_fibres : tripleFibres false 1 0 = 4 := by
  decide

/-- The 29 normalized quartic sections have no such four fibres. -/
theorem quartic_sections_have_no_four_triple_fibres :
    ∀ i : Fin 29, tripleFibres true (if i.val<2 then 0 else 1)
      (if i.val<2 then i.val else i.val-2) ≠ 4 := by
  decide

end W102.SidonGraphSections
