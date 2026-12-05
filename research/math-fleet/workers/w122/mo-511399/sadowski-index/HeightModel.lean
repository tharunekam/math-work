/-! Integer-coordinate maps for the elliptic height bound on Sadowski's family.
The external height theorem and the finite modular certificate are separate. -/
namespace SadowskiSmallInputs

theorem quadratic_factor (x t : Int) :
    let L := 12*x*t+7*x+1
    12*x*(1+(12*t^2+19*t+8)*x) =
      L^2+(5*x-2)*L+(3*x+1)*(4*x+1) := by grind

theorem point_on_twist (x t y : Int)
    (h : y^2 = (1+x)*(1+(12*t+7)*x)*(1+(12*t^2+19*t+8)*x)) :
    let s := 12*x*(x+1)
    let L := 12*x*t+7*x+1
    let Z := s*L
    let W := 12*x*s*y
    W^2 = Z^3+(s*(5*x-2))*Z^2+(s^2*(3*x+1)*(4*x+1))*Z := by
  let L := 12*x*t+7*x+1
  let Q := 1+(12*t^2+19*t+8)*x
  let s := 12*x*(x+1)
  have hh : y^2 = (1+x)*L*Q := by dsimp [L,Q]; grind
  have hQ : 12*x*Q = L^2+(5*x-2)*L+(3*x+1)*(4*x+1) := quadratic_factor x t
  have eqn : (12*x*y)^2 = s*L*(L^2+(5*x-2)*L+(3*x+1)*(4*x+1)) := by
    calc
      (12*x*y)^2 = s*L*(12*x*Q) := by dsimp [s]; grind
      _ = _ := by rw [hQ]
  change (12*x*s*y)^2 = (s*L)^3 + s*(5*x-2)*(s*L)^2 + s^2*(3*x+1)*(4*x+1)*(s*L)
  grind

theorem short_model (Z W b c : Int) (h : W^2=Z^3+b*Z^2+c*Z) :
    let X := 9*Z+3*b
    (27*W)^2 = X^3+27*(3*c-b^2)*X+27*(2*b^3-9*b*c) := by grind

theorem least_known_doubled (t s : Int) (ht : 1 ≤ t)
    (h : s^2 = 33*t^2+46*t+17) : 2*t < 21*t+13-3*s := by
  by_cases hn : 2*t < 21*t+13-3*s
  · exact hn
  · have pos : 0 ≤ 19*t+13 := by omega
    have le : 19*t+13 ≤ 3*s := by omega
    have cmp := Int.mul_self_le_mul_self pos le
    have t2 : 0 ≤ t*t := Int.mul_nonneg (by omega) (by omega)
    grind

#print axioms quadratic_factor
#print axioms point_on_twist
#print axioms short_model
#print axioms least_known_doubled

end SadowskiSmallInputs
