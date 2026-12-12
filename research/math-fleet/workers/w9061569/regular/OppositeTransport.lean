import Mathlib

namespace Erdos552

theorem opposite_transport_mark (l r m : ℤ)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hl2 : l ≤ 2) (hr2 : r ≤ 2)
    (hnot : ¬ (l = 2 ∧ r = 2))
    (h : 4 - l - r = m) : 1 ≤ m := by omega

theorem opposite_transport_force (l r m : ℤ)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hl2 : l ≤ 2) (hr2 : r ≤ 2)
    (hm : m ≤ 1) (hnot : ¬ (l = 2 ∧ r = 2))
    (h : 4 - l - r = m) :
    m = 1 ∧ ((l = 2 ∧ r = 1) ∨ (l = 1 ∧ r = 2)) := by omega

theorem opposite_transport_endpoint (b m : ℤ)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (h : 2 - 2 - b = m) :
    b = 0 ∧ m = 0 := by omega

theorem opposite_transport_zero (l r m : ℤ)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (h : 0 - l - r = m) : l = 0 ∧ r = 0 ∧ m = 0 := by omega

theorem opposite_transport_path_budget (d c p : ℤ)
    (hc : d*d - 19*d - 7 ≤ 4*c)
    (hp : 2*c ≤ (d-1)*p) :
    d*d - 19*d - 7 ≤ 2*(d-1)*p := by linarith

theorem opposite_transport_separator (d c x : ℤ)
    (hd : 10 < d) (hc : 4*c = d*(d-2))
    (hx : x ≤ 2*d) : x < c := by
  have hh : 0 < d * (d - 10) := mul_pos (by omega) (by omega)
  nlinarith

end Erdos552

#print axioms Erdos552.opposite_transport_mark
#print axioms Erdos552.opposite_transport_force
#print axioms Erdos552.opposite_transport_endpoint
#print axioms Erdos552.opposite_transport_zero
#print axioms Erdos552.opposite_transport_path_budget
#print axioms Erdos552.opposite_transport_separator
