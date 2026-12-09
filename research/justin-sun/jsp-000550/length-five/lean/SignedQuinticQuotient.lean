import Mathlib.Tactic.Ring

/-! Exact global map from a proportional five-term product to its signed
genus-two quotient, and the quadratic test on each reduced direction. -/
namespace JSP000550.SignedQuinticQuotient
def F (x : ℚ) := x*(x^2-1)*(x^2-4)
def A (v u t : ℚ) := v*t^5-u
def B (v u t : ℚ) := 5*(v*t^3-u)
def C (v u t : ℚ) := 4*(v*t-u)
def sextic (v u t : ℚ) :=
  9*v^2*t^6 + 16*v*u*t^5 - 50*v*u*t^3 + 16*v*u*t + 9*u^2

theorem signed_quotient {x t v u : ℚ} (hx : x ≠ 0)
    (eqn : v*F (t*x) = u*F x) :
    (2*A v u t*x^2-B v u t)^2 = sextic v u t := by
  have hfac : x*(A v u t*x^4-B v u t*x^2+C v u t)=0 := by
    calc
      _ = v*F (t*x) - u*F x := by unfold A B C F; ring
      _ = 0 := sub_eq_zero.mpr eqn
  have hz := (mul_eq_zero.mp hfac).resolve_left hx
  calc
    _ = sextic v u t + 4*A v u t*(A v u t*x^4-B v u t*x^2+C v u t) := by
      unfold A B C sextic; ring
    _ = _ := by rw [hz, mul_zero, add_zero]

theorem scale_test {p q d v u : ℚ} (hd : d ≠ 0) :
    v*F (d*p) = u*F (d*q) ↔
    (v*p^5-u*q^5)*(d^2)^2 - 5*(v*p^3-u*q^3)*d^2 + 4*(v*p-u*q) = 0 := by
  have H : v*F (d*p)-u*F (d*q) =
      d*((v*p^5-u*q^5)*(d^2)^2 - 5*(v*p^3-u*q^3)*d^2 + 4*(v*p-u*q)) := by
    unfold F; ring
  rw [← sub_eq_zero, H, mul_eq_zero]
  simp [hd]
#print axioms signed_quotient
#print axioms scale_test
end JSP000550.SignedQuinticQuotient
