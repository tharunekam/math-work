import Mathlib

namespace Erdos552

/-- The degree-dependent fourth-walk budget cancels all powers of q. -/
theorem fourth_walk_shifted_identity (q t a b w x y : ℤ) :
    (q+a)*(q+b)-(q^2+q+1-t) +
      (q-t+x+(t+1-q)*a)+(q-t+y+(t+1-q)*b) +
      (q+w+1-(q+a)-(q+b)) =
    x+y-t+t*(a+b)+a*b+w := by ring

theorem fourth_walk_common_leave_cap (E F x y t M w : ℤ)
    (hE : 0 ≤ E) (hx : x ≤ M) (hy : y ≤ M) (hw : w ≤ 1)
    (h : E+F=x+y-t+w) : F ≤ 2*M-t+1 := by omega

/-- A sufficiently large common leave neighborhood excludes a common original neighbor. -/
theorem fourth_walk_separation (E F x y t M w : ℤ)
    (hE : 0 ≤ E) (hx : x ≤ M) (hy : y ≤ M) (hw : w ≤ 1)
    (hF : 2*M-t+1 < F) : E+F ≠ x+y-t+w := by omega

theorem fourth_walk_two_bad (t good bad : ℤ)
    (hgood : good ≤ t) (hall : t+2 ≤ good+bad) : 2 ≤ bad := by omega

theorem fourth_walk_endpoint_occupancy (t a b c z : ℤ)
    (ha : a ≤ 1) (hb : b ≤ t) (hc : c = 0)
    (hz : a+b+c=t+1+z) (hn : 0 ≤ z) :
    z=0 ∧ a=1 ∧ b=t := by omega

theorem fourth_walk_endpoint_count (q t z : ℤ) :
    q*(q+z-t)-q*(q-t)=q*z := by ring

end Erdos552

#print axioms Erdos552.fourth_walk_shifted_identity
#print axioms Erdos552.fourth_walk_common_leave_cap
#print axioms Erdos552.fourth_walk_separation
#print axioms Erdos552.fourth_walk_two_bad
#print axioms Erdos552.fourth_walk_endpoint_occupancy
#print axioms Erdos552.fourth_walk_endpoint_count
