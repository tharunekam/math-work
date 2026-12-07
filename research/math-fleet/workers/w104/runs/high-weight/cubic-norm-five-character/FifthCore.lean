import Mathlib

namespace MathFleet.W104.CubicFive

variable {F : Type*} [Field F]

theorem fourth_reduction (x s r c : F)
    (h : x^3 = s*x^2+r*x+c) :
    x^4 = (s^2+r)*x^2+(s*r+c)*x+s*c := by
  linear_combination x*h+s*h

theorem fifth_reduction (x s r c : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c) :
    x^5 = (s^3+c)*x^2+(s^2*r+r^2+s*c)*x+(s^2+r)*c := by
  have h4 := fourth_reduction x s r c h
  linear_combination x*h4+(s^2+r)*h+s*r*x^2*h2

theorem fifth_translate (x : F) (h2 : (2:F)=0) :
    (x+1)^5=x^5+x^4+x+1 := by
  linear_combination (2*x^4+5*x^3+5*x^2+2*x)*h2

theorem derivative_reduction (x s r c A B : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c) :
    A*x^5+B*(x+1)^5 =
      ((A+B)*(s^3+c)+B*(s^2+r))*x^2+
      ((A+B)*(s^2*r+r^2+s*c)+B*(s*r+c+1))*x+
      (A+B)*(s^2+r)*c+B*(s*c+1) := by
  calc
    _ = (A+B)*x^5+B*(x^4+x+1) := by rw [fifth_translate x h2]; ring
    _ = _ := by rw [fifth_reduction x s r c h2 h, fourth_reduction x s r c h]; ring

theorem cubic_parameter_collision (x s u t A B : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+(u+s^2)*x+(s^3+t*u))
    (ht : B=t*(A+B))
    (hu : u^2+(s^2+t^2)*u+s^4+t=0) :
    A*x^5+B*(x+1)^5 =
      (A+B)*u*(s^3+t*u)+B*(s*(s^3+t*u)+1) := by
  have hquad : s^3+(s^3+t*u)+t*(s^2+(u+s^2))=0 := by
    linear_combination (s^3+t*u+t*s^2)*h2
  have hlin : s^2*(u+s^2)+(u+s^2)^2+s*(s^3+t*u)+
      t*(s*(u+s^2)+(s^3+t*u)+1)=0 := by
    linear_combination hu+(s^4+s^3*t+s^2*u+s*t*u)*h2
  have hsum : s^2+(u+s^2)=u := by
    linear_combination s^2*h2
  rw [derivative_reduction x s (u+s^2) (s^3+t*u) A B h2 h]
  have hq : (A+B)*(s^3+(s^3+t*u))+B*(s^2+(u+s^2))=0 := by
    linear_combination (A+B)*hquad+(s^2+(u+s^2))*ht
  have hl : (A+B)*(s^2*(u+s^2)+(u+s^2)^2+s*(s^3+t*u))+
      B*(s*(u+s^2)+(s^3+t*u)+1)=0 := by
    linear_combination (A+B)*hlin+(s*(u+s^2)+(s^3+t*u)+1)*ht
  rw [hq, hl, hsum]
  ring

#print axioms fourth_reduction
#print axioms fifth_reduction
#print axioms fifth_translate
#print axioms derivative_reduction
#print axioms cubic_parameter_collision

end MathFleet.W104.CubicFive
