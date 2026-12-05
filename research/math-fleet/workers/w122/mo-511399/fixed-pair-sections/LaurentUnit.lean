import Init.Data.Int.Lemmas

namespace W122.LaurentUnit

theorem rankOneDeterminant (a u v P : Int) :
    (v+a*v^2-a*P)*(a*P-u-a*u^2)-(v-u)^2*a^2*P =
      -(a*P-a*u*v-u)*(a*P-a*u*v-v) := by grind

def input (t w r : Int) : Int := t+2*w+2*r
def root (t v w r : Int) : Int := 4*w^2+3*w*t+2*v+(4*w+t)*r+1

theorem extensionIdentity (t v w r : Int) :
    1+t*input t w r+v*(input t w r)^2+w*(input t w r)^3-(root t v w r)^2 =
      (r^2-(1+v+w*t+w^2))*(8*w*r+4*w*t+8*w^2+4*v-t^2) := by
  unfold input root
  grind

theorem coefficientIdentity (a b c : Int) :
    (1+a*b)*(1+a*c)*(1+b*c) =
      1+(a*b+a*c+b*c)+(a*b*c)*(a+b+c)+(a*b*c)^2 := by grind

theorem productIdentity (a b c x : Int) :
    (1+a*x)*(1+b*x)*(1+c*x) =
      1+(a+b+c)*x+(a*b+a*c+b*c)*x^2+(a*b*c)*x^3 := by grind

theorem extension (a b c r : Int) (hr : r^2=(1+a*b)*(1+a*c)*(1+b*c)) :
    let x := input (a+b+c) (a*b*c) r
    (1+a*x)*(1+b*x)*(1+c*x) = (root (a+b+c) (a*b+a*c+b*c) (a*b*c) r)^2 := by
  dsimp only
  rw [productIdentity]
  have h := extensionIdentity (a+b+c) (a*b+a*c+b*c) (a*b*c) r
  rw [hr, coefficientIdentity, Int.sub_self, Int.zero_mul] at h
  omega

#print axioms rankOneDeterminant
#print axioms extension
end W122.LaurentUnit
