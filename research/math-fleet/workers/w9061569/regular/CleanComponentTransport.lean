import Mathlib

namespace Erdos552

theorem clean_transport_triple (a b c : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : b ≤ a) (hbc : a + c ≤ b) (hcb : b ≤ c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  omega

theorem clean_transport_boundary (a b : ℤ)
    (hb : 0 ≤ b) (ha : a = 0) (h : b ≤ a) : b = 0 := by
  omega

theorem clean_transport_run (p a b c q : ℤ)
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hq : 0 ≤ q)
    (h1 : a = p + b) (h2 : b = a + c) (h3 : c = b + q) :
    p = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ q = 0 := by
  omega

theorem clean_transport_closed_small (d n : ℤ)
    (hd : 4 ≤ d) (hn : n ≤ 2 * d)
    (hcount : d * (d - 1) + 1 ≤ n) : False := by
  nlinarith [sq_nonneg (d - 2)]

end Erdos552

#print axioms Erdos552.clean_transport_triple
#print axioms Erdos552.clean_transport_boundary
#print axioms Erdos552.clean_transport_run
#print axioms Erdos552.clean_transport_closed_small
