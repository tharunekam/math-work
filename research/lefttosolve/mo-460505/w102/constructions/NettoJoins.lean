prelude
import Init.Data.Int.Basic

namespace NettoJoins

abbrev E := Int × Int

def plus (z w : E) : E := (z.1 + w.1, z.2 + w.2)
def minus (z w : E) : E := (z.1 - w.1, z.2 - w.2)
def times (z w : E) : E :=
  (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1 + z.2*w.2)
def norm (z : E) : Int := z.1*z.1 + z.1*z.2 + z.2*z.2

def one : E := (1,0)
def two : E := (2,0)
def e : E := (0,1)
def join (coefficient x y : E) : E := plus x (times coefficient (minus y x))

def differences (x y z t : E) : Int × Int × Int × Int × Int × Int :=
  (norm (minus x y), norm (minus x z), norm (minus x t),
   norm (minus y z), norm (minus y t), norm (minus z t))

theorem first_pair : join e (0,0) one = e := Eq.refl _
theorem second_pair : join e one two = plus one e := Eq.refl _
theorem third_pair : join e e (plus one e) = (0,2) := Eq.refl _
theorem square_case : join e (0,0) (plus one e) = (-1,2) := Eq.refl _
theorem character_transfer : minus e two = times (times e e) (plus one e) := Eq.refl _
theorem nonsquare_case : join (minus one e) two e = (1,2) := Eq.refl _
theorem square_endpoints : differences (0,0) one e (-1,2) = (1,1,3,1,4,1) := Eq.refl _
theorem nonsquare_endpoints : differences (0,0) one e (0,2) = (1,1,4,1,3,1) := Eq.refl _

#print axioms first_pair
#print axioms second_pair
#print axioms third_pair
#print axioms square_case
#print axioms character_transfer
#print axioms nonsquare_case
#print axioms square_endpoints
#print axioms nonsquare_endpoints
end NettoJoins
