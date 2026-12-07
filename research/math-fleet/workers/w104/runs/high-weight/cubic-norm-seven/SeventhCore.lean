import Mathlib

namespace MathFleet.W104.CubicSeven
variable {F : Type*} [Field F]

def a2 (s r c : F) := s^5+r^2*s+c*s^2
def a1 (s r c : F) := r^3+r^2*s^2+r*s^4+c^2+c*s^3
def a0 (s r c : F) := c*(r^2+r*s^2+s^4)
def b2 (s r c : F) := r^2+r*s^2+r+s^4+s^3+s^2+s+1+c
def b1 (s r c : F) := r^2+r*(s^3+s^2+s+1)+1+c*(s^2+s+1)
def b0 (s r c : F) := c^2+c*(r+s^3+s^2+s+1)

theorem seventh_reduction (x s r c : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c) :
    x^7=a2 s r c*x^2+a1 s r c*x+a0 s r c := by
  unfold a2 a1 a0
  linear_combination (2*c*s+r^2+3*r*s^2+s^4+s*x^3+x^4+
    x^2*(r+s^2)+x*(c+2*r*s+s^3))*h+
    (c^2*s+c*r*s^2+2*c*r*s*x+c*r*x^2+c*s^2*x^2+
    r^2*s^2*x+r^2*s*x^2+2*r*s^3*x^2)*h2

theorem seventh_translate (x : F) (h2 : (2:F)=0) :
    (x+1)^7=x^7+x^6+x^5+x^4+x^3+x^2+x+1 := by
  linear_combination (3*x^6+10*x^5+17*x^4+17*x^3+10*x^2+3*x)*h2

theorem seventh_difference (x s r c : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c) :
    x^6+x^5+x^4+x^3+x^2+x+1=b2 s r c*x^2+b1 s r c*x+b0 s r c := by
  unfold b2 b1 b0
  linear_combination (c+2*r*s+r+s^3+s^2+s+x^3+x^2*(s+1)+
    x*(r+s^2+s+1)+1)*h+
    (c*r*s+c*r*x+c*s*x^2+r^2*s*x+r*s^2*x^2+r*s*x^2)*h2

theorem derivative_reduction (x s r c A B : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c) :
    A*x^7+B*(x+1)^7 =
      ((A+B)*a2 s r c+B*b2 s r c)*x^2+
      ((A+B)*a1 s r c+B*b1 s r c)*x+
      (A+B)*a0 s r c+B*b0 s r c := by
  calc
    _ = (A+B)*x^7+B*(x^6+x^5+x^4+x^3+x^2+x+1) := by
      rw [seventh_translate x h2]
      ring
    _ = _ := by
      rw [seventh_reduction x s r c h2 h, seventh_difference x s r c h2 h]
      ring

theorem constant_derivative (x s r c A B : F) (h2 : (2:F)=0)
    (h : x^3 = s*x^2+r*x+c)
    (hq : (A+B)*a2 s r c+B*b2 s r c=0)
    (hl : (A+B)*a1 s r c+B*b1 s r c=0) :
    A*x^7+B*(x+1)^7=(A+B)*a0 s r c+B*b0 s r c := by
  rw [derivative_reduction x s r c A B h2 h, hq, hl]
  ring

theorem determinant (s r c : F) :
    a2 s r c*b1 s r c+a1 s r c*b2 s r c =
    c^3+(s^2*(s^2+s+1)+s^3+b2 s r 0)*c^2+
    (s^2*b1 s r 0+a2 s r 0*(s^2+s+1)+a1 s r 0+s^3*b2 s r 0)*c+
    a2 s r 0*b1 s r 0+a1 s r 0*b2 s r 0 := by
  unfold a2 a1 b2 b1
  ring

theorem depress_cubic (L M N y : F) (h2 : (2:F)=0) :
    (y+L)^3+L*(y+L)^2+M*(y+L)+N =
    y^3+(L^2+M)*y+(L*M+N) := by
  linear_combination (2*L*y^2+2*L^2*y+L^3)*h2

#print axioms seventh_reduction
#print axioms seventh_translate
#print axioms seventh_difference
#print axioms derivative_reduction
#print axioms constant_derivative
#print axioms determinant
#print axioms depress_cubic

end MathFleet.W104.CubicSeven
