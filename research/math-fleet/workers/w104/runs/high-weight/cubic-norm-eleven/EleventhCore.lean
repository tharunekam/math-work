import Mathlib

namespace MathFleet.W104.CubicEleven

variable {F : Type*} [Field F]

theorem eleventh_reduction (x s r c : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c) :
    x^11 = c^3*r + c^3*s*x + c^3*x^2 + c^2*s^4*x + c*r^4 + c*r^2*s^4 + c*r*s^6 + c*s^8 + c*s^7*x + c*s^6*x^2 + r^5*x + r^4*s*x^2 + r^3*s^4*x + r^2*s^6*x + r^2*s^5*x^2 + r*s^8*x + s^9*x^2 := by
  linear_combination (3*c^2*r + 6*c^2*s^2 + 3*c^2*s*x + c^2*x^2 + 12*c*r^2*s + 3*c*r^2*x + 20*c*r*s^3 + 12*c*r*s^2*x + 6*c*r*s*x^2 + 2*c*r*x^3 + 6*c*s^5 + 5*c*s^4*x + 4*c*s^3*x^2 + 3*c*s^2*x^3 + 2*c*s*x^4 + c*x^5 + r^4 + 10*r^3*s^2 + 4*r^3*s*x + r^3*x^2 + 15*r^2*s^4 + 10*r^2*s^3*x + 6*r^2*s^2*x^2 + 3*r^2*s*x^3 + r^2*x^4 + 7*r*s^6 + 6*r*s^5*x + 5*r*s^4*x^2 + 4*r*s^3*x^3 + 3*r*s^2*x^4 + 2*r*s*x^5 + r*x^6 + s^8 + s^7*x + s^6*x^2 + s^5*x^3 + s^4*x^4 + s^3*x^5 + s^2*x^6 + s*x^7 + x^8)*h+(c^3*r + 3*c^3*s^2 + c^3*s*x + 6*c^2*r^2*s + 3*c^2*r^2*x + 10*c^2*r*s^3 + 9*c^2*r*s^2*x + 6*c^2*r*s*x^2 + 3*c^2*s^5 + 2*c^2*s^4*x + 5*c^2*s^3*x^2 + 5*c*r^3*s^2 + 8*c*r^3*s*x + 2*c*r^3*x^2 + 7*c*r^2*s^4 + 15*c*r^2*s^3*x + 15*c*r^2*s^2*x^2 + 3*c*r*s^6 + 6*c*r*s^5*x + 15*c*r*s^4*x^2 + 3*c*s^6*x^2 + 5*r^4*s^2*x + 2*r^4*s*x^2 + 7*r^3*s^4*x + 10*r^3*s^3*x^2 + 3*r^2*s^6*x + 10*r^2*s^5*x^2 + 4*r*s^7*x^2)*h2

theorem translate_tail_reduction (x s r c : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c) :
    x^10 + x^9 + x^8 + x^3 + x^2 + x + 1 = c^3*s + c^3*x + c^3 + c^2*r^2 + c^2*r*s*x + c^2*r*x^2 + c^2*r*x + c^2*s^4 + c^2*s^2*x + c^2*s^2 + c^2*s*x^2 + c^2*x^2 + c*r^3 + c*r^2*s*x + c*r^2*s + c*r^2*x^2 + c*r^2*x + c*r*s^4 + c*s^7 + c*s^6*x + c*s^6 + c*s^5*x + c*s^5 + c*s^4*x^2 + c*s^4*x + c + r^4*x^2 + r^4*x + r^3*s*x + r^3*x^2 + r^2*s^4*x^2 + r^2*s^4*x + r*s^7*x + r*s^6*x^2 + r*s^6*x + r*s^5*x + r*s^4*x^2 + r*x + s^8*x^2 + s^7*x^2 + s^6*x^2 + s*x^2 + x^2 + x + 1 := by
  linear_combination (3*c^2*s + c^2*x + c^2 + 3*c*r^2 + 12*c*r*s^2 + 6*c*r*s*x + 6*c*r*s + 2*c*r*x^2 + 2*c*r*x + 2*c*r + 5*c*s^4 + 4*c*s^3*x + 4*c*s^3 + 3*c*s^2*x^2 + 3*c*s^2*x + 3*c*s^2 + 2*c*s*x^3 + 2*c*s*x^2 + 2*c*s*x + c*x^4 + c*x^3 + c*x^2 + 4*r^3*s + r^3*x + r^3 + 10*r^2*s^3 + 6*r^2*s^2*x + 6*r^2*s^2 + 3*r^2*s*x^2 + 3*r^2*s*x + 3*r^2*s + r^2*x^3 + r^2*x^2 + r^2*x + 6*r*s^5 + 5*r*s^4*x + 5*r*s^4 + 4*r*s^3*x^2 + 4*r*s^3*x + 4*r*s^3 + 3*r*s^2*x^3 + 3*r*s^2*x^2 + 3*r*s^2*x + 2*r*s*x^4 + 2*r*s*x^3 + 2*r*s*x^2 + r*x^5 + r*x^4 + r*x^3 + s^7 + s^6*x + s^6 + s^5*x^2 + s^5*x + s^5 + s^4*x^3 + s^4*x^2 + s^4*x + s^3*x^4 + s^3*x^3 + s^3*x^2 + s^2*x^5 + s^2*x^4 + s^2*x^3 + s*x^6 + s*x^5 + s*x^4 + x^7 + x^6 + x^5 + 1)*h+(c^3*s + c^2*r^2 + 6*c^2*r*s^2 + 4*c^2*r*s*x + 3*c^2*r*s + c^2*r*x^2 + c^2*r*x + c^2*r + 2*c^2*s^4 + 2*c^2*s^3*x + 2*c^2*s^3 + 3*c^2*s^2*x^2 + c^2*s^2*x + c^2*s^2 + c^2*s*x^2 + c^2*s*x + 2*c*r^3*s + 2*c*r^3*x + 5*c*r^2*s^3 + 9*c*r^2*s^2*x + 3*c*r^2*s^2 + 6*c*r^2*s*x^2 + 4*c*r^2*s*x + c*r^2*s + c*r^2*x^2 + c*r^2*x + 3*c*r*s^5 + 5*c*r*s^4*x + 2*c*r*s^4 + 10*c*r*s^3*x^2 + 4*c*r*s^3*x + 2*c*r*s^3 + 6*c*r*s^2*x^2 + 3*c*r*s^2*x + 3*c*r*s*x^2 + 3*c*s^5*x^2 + 2*c*s^4*x^2 + 2*c*s^3*x^2 + 2*r^4*s*x + 5*r^3*s^3*x + 5*r^3*s^2*x^2 + 3*r^3*s^2*x + 2*r^3*s*x^2 + r^3*s*x + 3*r^2*s^5*x + 7*r^2*s^4*x^2 + 2*r^2*s^4*x + 5*r^2*s^3*x^2 + 2*r^2*s^3*x + 3*r^2*s^2*x^2 + 3*r*s^6*x^2 + 3*r*s^5*x^2 + 2*r*s^4*x^2)*h2

theorem determinant (s r c : F) (h2 : (2:F)=0) :
    (c^3 + c*s^6 + r^4*s + r^2*s^5 + s^9)*(c^3 + c^2*r*s + c^2*r + c^2*s^2 + c*r^2*s + c*r^2 + c*s^6 + c*s^5 + c*s^4 + r^4 + r^3*s + r^2*s^4 + r*s^7 + r*s^6 + r*s^5 + r + 1)+
      (c^3*s + c^2*s^4 + c*s^7 + r^5 + r^3*s^4 + r^2*s^6 + r*s^8)*(c^2*r + c^2*s + c^2 + c*r^2 + c*s^4 + r^4 + r^3 + r^2*s^4 + r*s^6 + r*s^4 + s^8 + s^7 + s^6 + s + 1) = c^6 + c^5*r + c^5*s + c^4*r^2 + c^4*r*s^4 + c^4*s^5 + c^3*r^4 + c^3*r + c^3*s^2 + c^3*s + c^3 + c^2*r^6 + c^2*r^5*s^2 + c^2*r^5 + c^2*r^4*s^3 + c^2*s^5 + c^2*s^4 + c*r^7 + c*r^6*s^2 + c*r^6*s + c*r*s^6 + c*s^8 + c*s^7 + c*s^6 + r^9 + r^8*s + r^8 + r^7*s^2 + r^5 + r^4*s + r^3*s^4 + r^2*s^7 + r^2*s^6 + r^2*s^5 + r*s^8 + s^9 := by
  linear_combination (c^5*r*s + c^5*s^2 + c^4*r^2*s + c^4*s^6 + c^4*s^5 + c^4*s^4 + c^3*r^4*s + c^3*r^3*s + c^3*r^2*s^5 + c^3*r^2*s^4 + 2*c^3*r*s^7 + c^3*r*s^6 + c^3*r*s^5 + c^3*s^9 + 2*c^3*s^8 + c^3*s^7 + c^2*r^5*s + c^2*r^4*s^4 + c^2*r^3*s^6 + c^2*r^3*s^5 + c^2*r^3*s^4 + c^2*r^2*s^8 + 2*c^2*r^2*s^7 + c^2*r^2*s^6 + c^2*r*s^10 + c^2*r*s^9 + c^2*r*s^8 + c^2*s^12 + 2*c^2*s^11 + c^2*s^10 + c*r^5*s^4 + c*r^4*s^7 + 2*c*r^4*s^6 + c*r^4*s^5 + c*r^3*s^8 + c*r^3*s^7 + c*r^2*s^11 + 2*c*r^2*s^10 + c*r^2*s^9 + c*r*s^13 + c*r*s^12 + c*r*s^11 + c*s^15 + c*s^14 + c*s^13 + r^7*s^4 + r^6*s^6 + r^6*s^5 + r^6*s^4 + 2*r^5*s^8 + r^5*s^7 + 2*r^5*s^6 + r^5*s + r^4*s^10 + r^4*s^9 + r^4*s^8 + 2*r^3*s^12 + r^3*s^11 + 2*r^3*s^10 + r^3*s^5 + r^2*s^14 + r^2*s^13 + r^2*s^12 + r*s^16 + r*s^15 + r*s^14 + r*s^9)*h2

theorem eleventh_translate (x : F) (h2 : (2:F)=0) :
    (x+1)^11=x^11+(x^10 + x^9 + x^8 + x^3 + x^2 + x + 1) := by
  linear_combination (5*x^10 + 27*x^9 + 82*x^8 + 165*x^7 + 231*x^6 + 231*x^5 + 165*x^4 + 82*x^3 + 27*x^2 + 5*x)*h2

theorem constant_derivative (x s r c A B : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c)
    (hq : (A+B)*(c^3 + c*s^6 + r^4*s + r^2*s^5 + s^9)+B*(c^2*r + c^2*s + c^2 + c*r^2 + c*s^4 + r^4 + r^3 + r^2*s^4 + r*s^6 + r*s^4 + s^8 + s^7 + s^6 + s + 1)=0)
    (hl : (A+B)*(c^3*s + c^2*s^4 + c*s^7 + r^5 + r^3*s^4 + r^2*s^6 + r*s^8)+B*(c^3 + c^2*r*s + c^2*r + c^2*s^2 + c*r^2*s + c*r^2 + c*s^6 + c*s^5 + c*s^4 + r^4 + r^3*s + r^2*s^4 + r*s^7 + r*s^6 + r*s^5 + r + 1)=0) :
    A*x^11+B*(x+1)^11 = (A+B)*(c^3*r + c*r^4 + c*r^2*s^4 + c*r*s^6 + c*s^8)+B*(c^3*s + c^3 + c^2*r^2 + c^2*s^4 + c^2*s^2 + c*r^3 + c*r^2*s + c*r*s^4 + c*s^7 + c*s^6 + c*s^5 + c + 1) := by
  calc
    _ = (A+B)*x^11+B*(x^10 + x^9 + x^8 + x^3 + x^2 + x + 1) := by rw [eleventh_translate x h2]; ring
    _ = _ := by
      rw [eleventh_reduction x s r c h2 h, translate_tail_reduction x s r c h2 h]
      linear_combination x^2*hq+x*hl

#print axioms eleventh_reduction
#print axioms translate_tail_reduction
#print axioms determinant
#print axioms eleventh_translate
#print axioms constant_derivative

end MathFleet.W104.CubicEleven
