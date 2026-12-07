import Mathlib

namespace MathFleet.W104.CubicNine

variable {F : Type*} [Field F]

theorem ninth_reduction (x s r c : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c) :
    x^9 = c^3 + c^2*r*x + c^2*s^2*x + c^2*s*x^2 + c*r^3 + c*r^2*s*x + c*r^2*x^2 + c*r*s^4 + c*s^6 + c*s^5*x + c*s^4*x^2 + r^4*x + r^2*s^4*x + r*s^6*x + s^7*x^2 := by
  linear_combination (c^2 + 6*c*r*s + 2*c*r*x + 4*c*s^3 + 3*c*s^2*x + 2*c*s*x^2 + c*x^3 + r^3 + 6*r^2*s^2 + 3*r^2*s*x + r^2*x^2 + 5*r*s^4 + 4*r*s^3*x + 3*r*s^2*x^2 + 2*r*s*x^3 + r*x^4 + s^6 + s^5*x + s^4*x^2 + s^3*x^3 + s^2*x^4 + s*x^5 + x^6)*h+(3*c^2*r*s + c^2*r*x + 2*c^2*s^3 + c^2*s^2*x + c^2*s*x^2 + 3*c*r^2*s^2 + 4*c*r^2*s*x + c*r^2*x^2 + 2*c*r*s^4 + 4*c*r*s^3*x + 6*c*r*s^2*x^2 + 2*c*s^4*x^2 + 3*r^3*s^2*x + 2*r^3*s*x^2 + 2*r^2*s^4*x + 5*r^2*s^3*x^2 + 3*r*s^5*x^2)*h2

theorem eighth_translate_reduction (x s r c : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c) :
    x^8 + x + 1 = c^2*s^2 + c^2*x^2 + c*r^2*s + c*r^2*x + c*s^5 + c*s^4*x + r^3*s*x + r^3*x^2 + r*s^5*x + r*s^4*x^2 + s^6*x^2 + x + 1 := by
  linear_combination (2*c*r + 3*c*s^2 + 2*c*s*x + c*x^2 + 3*r^2*s + r^2*x + 4*r*s^3 + 3*r*s^2*x + 2*r*s*x^2 + r*x^3 + s^5 + s^4*x + s^3*x^2 + s^2*x^3 + s*x^4 + x^5)*h+(c^2*r + c^2*s^2 + c^2*s*x + c*r^2*s + c*r^2*x + 2*c*r*s^3 + 3*c*r*s^2*x + 3*c*r*s*x^2 + 2*c*s^3*x^2 + r^3*s*x + 2*r^2*s^3*x + 3*r^2*s^2*x^2 + 2*r*s^4*x^2)*h2

theorem determinant (s r c : F) (h2 : (2:F)=0) :
    (c^2*s + c*r^2 + c*s^4 + s^7)*(c*r^2 + c*s^4 + r^3*s + r*s^5 + 1)+
      (c^2*r + c^2*s^2 + c*r^2*s + c*s^5 + r^4 + r^2*s^4 + r*s^6)*(c^2 + r^3 + r*s^4 + s^6) = c^4*r + c^4*s^2 + c^2*r^4 + c^2*s + c*r^2 + c*s^4 + r^7 + s^7 := by
  linear_combination (c^3*r^2*s + c^3*s^5 + c^2*r^4 + c^2*r^3*s^2 + 2*c^2*r^2*s^4 + 2*c^2*r*s^6 + c^2*s^8 + c*r^5*s + 2*c*r^3*s^5 + c*r^2*s^7 + c*r*s^9 + c*s^11 + r^5*s^4 + r^4*s^6 + r^3*s^8 + r^2*s^10 + r*s^12)*h2

theorem ninth_translate (x : F) (h2 : (2:F)=0) :
    (x+1)^9=x^9+x^8+x+1 := by
  linear_combination (4*x^8 + 18*x^7 + 42*x^6 + 63*x^5 + 63*x^4 + 42*x^3 + 18*x^2 + 4*x)*h2

theorem constant_derivative (x s r c A B : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c)
    (hq : (A+B)*(c^2*s + c*r^2 + c*s^4 + s^7)+B*(c^2 + r^3 + r*s^4 + s^6)=0)
    (hl : (A+B)*(c^2*r + c^2*s^2 + c*r^2*s + c*s^5 + r^4 + r^2*s^4 + r*s^6)+B*(c*r^2 + c*s^4 + r^3*s + r*s^5 + 1)=0) :
    A*x^9+B*(x+1)^9 = (A+B)*(c^3 + c*r^3 + c*r*s^4 + c*s^6)+B*(c^2*s^2 + c*r^2*s + c*s^5 + 1) := by
  calc
    _ = (A+B)*x^9+B*(x^8+x+1) := by rw [ninth_translate x h2]; ring
    _ = _ := by
      rw [ninth_reduction x s r c h2 h, eighth_translate_reduction x s r c h2 h]
      linear_combination x^2*hq+x*hl

#print axioms ninth_reduction
#print axioms eighth_translate_reduction
#print axioms determinant
#print axioms ninth_translate
#print axioms constant_derivative

end MathFleet.W104.CubicNine
