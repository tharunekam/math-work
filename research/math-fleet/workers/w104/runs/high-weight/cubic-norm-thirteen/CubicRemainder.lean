import Mathlib

namespace MathFleet.W104.CubicRemainder

variable {F : Type*} [Field F]

abbrev Triple (F : Type*) := F × F × F

def eval (x : F) (p : Triple F) : F :=
  p.1 + p.2.1 * x + p.2.2 * x^2

def step (s r c : F) (p : Triple F) : Triple F :=
  (c*p.2.2, p.1+r*p.2.2, p.2.1+s*p.2.2)

def coeff (s r c : F) : ℕ → Triple F
  | 0 => (1, 0, 0)
  | n+1 => step s r c (coeff s r c n)

theorem eval_step (x s r c : F) (p : Triple F)
    (h : x^3 = s*x^2+r*x+c) :
    eval x (step s r c p) = x * eval x p := by
  rcases p with ⟨a,b,e⟩
  simp only [step, eval]
  linear_combination -e*h

theorem eval_coeff (x s r c : F) (h : x^3 = s*x^2+r*x+c)
    (n : ℕ) : eval x (coeff s r c n) = x^n := by
  induction n with
  | zero => simp [coeff, eval]
  | succ n ih =>
      rw [coeff, eval_step x s r c _ h, ih, pow_succ]
      exact mul_comm _ _

theorem determinant_necessary (A B a1 a2 b1 b2 : F)
    (hB : B ≠ 0) (hchar : (2:F)=0)
    (h1 : A*a1+B*b1=0) (h2 : A*a2+B*b2=0) :
    a2*b1+a1*b2=0 := by
  have hz : B*(a1*b2-a2*b1)=0 := by
    linear_combination a1*h2-a2*h1
  have hd : a1*b2-a2*b1=0 := (mul_eq_zero.mp hz).resolve_left hB
  linear_combination hd+(a2*b1)*hchar

theorem thirteenth_translate (x : F) (hchar : (2:F)=0) :
    (x+1)^13=x^13+(x^12+x^9+x^8+x^5+x^4+x+1) := by
  linear_combination (6*x^12+39*x^11+143*x^10+357*x^9+643*x^8+
    858*x^7+858*x^6+643*x^5+357*x^4+143*x^3+39*x^2+6*x)*hchar

theorem constant_output (x A B a0 a1 a2 b0 b1 b2 : F)
    (ha : x^13=a0+a1*x+a2*x^2)
    (hb : x^12+x^9+x^8+x^5+x^4+x+1=b0+b1*x+b2*x^2)
    (hchar : (2:F)=0)
    (h1 : (A+B)*a1+B*b1=0)
    (h2 : (A+B)*a2+B*b2=0) :
    A*x^13+B*(x+1)^13=(A+B)*a0+B*b0 := by
  rw [thirteenth_translate x hchar]
  calc
    _ = (A+B)*x^13+B*(x^12+x^9+x^8+x^5+x^4+x+1) := by ring
    _ = _ := by
      rw [ha,hb]
      linear_combination x*h1+x^2*h2

#print axioms eval_step
#print axioms eval_coeff
#print axioms determinant_necessary
#print axioms thirteenth_translate
#print axioms constant_output

end MathFleet.W104.CubicRemainder
