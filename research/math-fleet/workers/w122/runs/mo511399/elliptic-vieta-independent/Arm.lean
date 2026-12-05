import Init

namespace MO511399.Arm

def quad (x : Int) : Int := x^2 + 3*x + 1

theorem common_factor_remainder (x b : Int) :
    x*(1+x*(b-1)^2) - quad x = (x*b+1)*(x*b-2*x-1) := by
  unfold quad
  grind

theorem quartic_norm_seed (x : Int) :
    (x*(x+2))^2 - x*(x+1)*quad x = -x := by
  unfold quad
  grind

theorem quadratic_norm_seed (x : Int) : x^2 - x*(x+1) = -x := by grind

theorem unit_coefficients (x u : Int) :
    (1+2*x*u^2)^2 - x*(1+x*u^2)*(2*u)^2 = 1 := by grind

theorem preserve_norm (x u v z e h : Int)
    (hs : (x*u)^2 - x*e*v^2 = -x) (hu : z^2-x*e*h^2=1) :
    (x*(u*z+e*v*h))^2 - x*e*(x*u*h+v*z)^2 = -x := by grind

theorem mark_x_plus_three (x : Int) :
    (1+x)*(1+(x+3)*x)*(1+(x+2)^2*x) = ((x+1)*quad x)^2 := by
  unfold quad
  grind

theorem mark_four_x_plus_four (x : Int) :
    (1+x)*(1+(4*x+4)*x)*(1+(4*x+3)^2*x) = ((x+1)*(2*x+1)*(4*x+1))^2 := by grind

#print axioms common_factor_remainder
#print axioms quartic_norm_seed
#print axioms quadratic_norm_seed
#print axioms unit_coefficients
#print axioms preserve_norm
#print axioms mark_x_plus_three
#print axioms mark_four_x_plus_four
end MO511399.Arm
