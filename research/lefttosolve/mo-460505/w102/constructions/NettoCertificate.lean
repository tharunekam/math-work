import Init

namespace NettoCertificate

/-- Coordinates for a+bε subject to ε²=ε−1. -/
abbrev Eisenstein := Int × Int

def add (z w : Eisenstein) : Eisenstein := (z.1+w.1, z.2+w.2)
def sub (z w : Eisenstein) : Eisenstein := (z.1-w.1, z.2-w.2)
def mul (z w : Eisenstein) : Eisenstein :=
  (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1 + z.2*w.2)
def norm (z : Eisenstein) : Int := z.1^2 + z.1*z.2 + z.2^2

def e : Eisenstein := (0,1)
def one : Eisenstein := (1,0)
def zero : Eisenstein := (0,0)
def two : Eisenstein := (2,0)
def twiceE : Eisenstein := (0,2)

def join (square : Bool) (x y : Eisenstein) : Eisenstein :=
  add x (mul (if square then e else sub one e) (sub y x))

/-- Cases of the quadratic character of 1+ε. Multiplication by the
square ε² preserves that character, including over every odd-degree extension. -/
theorem symbolic_joins :
    join true zero one = e ∧
    join true one two = add one e ∧
    join true e (add one e) = twiceE ∧
    join true zero (add one e) = sub twiceE one ∧
    sub e two = mul (mul e e) (add one e) ∧
    join false two e = add one twiceE := by decide

def lowerEndpoints (square : Bool) : List Eisenstein :=
  [zero, one, e, if square then sub twiceE one else twiceE]

/-- If two endpoints coincide after evaluation in a field of
characteristic p, p divides the norm of their difference. The list
checks all ordered pairs before reduction, in either sign case. -/
theorem endpoint_norms :
    ∀ square : Bool, (lowerEndpoints square).Nodup ∧
      (lowerEndpoints square).all (fun x =>
        (lowerEndpoints square).all (fun y =>
          x == y || [1,3,4].contains (norm (sub x y)))) = true := by
  intro square
  cases square <;> decide

#print axioms symbolic_joins
#print axioms endpoint_norms

end NettoCertificate
