import Std

namespace Erdos132.F9MixedGram

abbrev Coeff := Int × Int

def add (x y : Coeff) : Coeff := (x.1+y.1, x.2+y.2)
def sub (x y : Coeff) : Coeff := (x.1-y.1, x.2-y.2)
def mul (x y : Coeff) : Coeff := (x.1*y.1+3*x.2*y.2, x.1*y.2+x.2*y.1)
def twice (x : Coeff) : Coeff := add x x
def norm (x : Coeff) : Int := x.1^2 - 3*x.2^2

def label (i : Fin 14) : Coeff :=
  match i.val with
  | 0 => (3,0)
  | 1 => (9,0)
  | 2 => (2,0)
  | 3 => (2,1)
  | 4 => (2,-1)
  | 5 => (5,0)
  | 6 => (5,2)
  | 7 => (5,-2)
  | 8 => (1,0)
  | 9 => (4,0)
  | 10 => (4,2)
  | 11 => (4,-2)
  | 12 => (4,1)
  | _ => (4,-1)

def gram (t a b c : Coeff) : Coeff :=
  let d := twice t
  let x := sub d a
  let y := sub d b
  let z := sub d c
  sub (add (mul d (mul d d)) (twice (mul x (mul y z))))
    (mul d (add (mul x x) (add (mul y y) (mul z z))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem five : ∀ i j k : Fin 14,
    norm (gram (5,0) (label i) (label j) (label k)) ≠ 0 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem four : ∀ i j k : Fin 14,
    norm (gram (4,0) (label i) (label j) (label k)) ≠ 0 := by decide +kernel

end Erdos132.F9MixedGram

#print axioms Erdos132.F9MixedGram.five
#print axioms Erdos132.F9MixedGram.four
