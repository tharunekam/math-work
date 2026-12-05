import Init

namespace AffineProductSections

def value (k l t x : Int) : Int :=
  (1 + x) * (1 + (k*t+l)*x) * (1 + (1+(t+1)*(k*t+l))*x)

theorem regular (k l t : Int) :
    value k l t t = ((1+t)*(1+(k*t+l)*t))^2 := by
  unfold value
  grind

theorem sadowski (t : Int) :
    value 12 7 t (4*t+1) = ((2*t+1)*(12*t+4)*(4*t+3))^2 := by
  unfold value
  grind

theorem second_isolated (t : Int) :
    value 18 11 t (9*t+4) = ((9*t+5)*(6*t+3)*(9*t+7))^2 := by
  unfold value
  grind

theorem moving_sections (s e t : Int) (he : e^2=1) :
    let x := s^2*(t+1)-e*s
    value (4*s^2) (4*(s^2-e*s+1)) t x =
      ((1+x)*(1+2*x)*(2*s*(t+1)-e))^2 := by
  dsimp only
  have h : e=1 ∨ e = -1 := by
    have hz : (e-1)*(e+1)=0 := by grind
    rcases Int.mul_eq_zero.mp hz with h | h <;> omega
  rcases h with rfl | rfl <;> unfold value <;> grind

end AffineProductSections

#print axioms AffineProductSections.regular
#print axioms AffineProductSections.sadowski
#print axioms AffineProductSections.second_isolated
#print axioms AffineProductSections.moving_sections
