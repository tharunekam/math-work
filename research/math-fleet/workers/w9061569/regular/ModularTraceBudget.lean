import Mathlib

namespace Erdos552

theorem trace_budget_principal_double (D t a s : ℤ)
    (ha : 2 ≤ a) (hb : a ≤ 2) (hs : s = 1 ∨ s = -1) :
    (2 * a - 2) * D + s * t = 2 * D + t ∨
      (2 * a - 2) * D + s * t = 2 * D - t := by
  have he : a = 2 := by omega
  subst a
  rcases hs with hs | hs
  · left
    rw [hs]
    ring
  · right
    rw [hs]
    ring

theorem trace_budget_19 (t : ZMod 19) (h : t = 7 ∨ t = 9) : t ≠ 0 := by
  rcases h with h | h
  · rw [h]
    decide
  · rw [h]
    decide

theorem trace_budget_odd_multiplicity (m a : ℤ) (h : m % 2 = 1) :
    2 * a - m ≠ 0 := by omega

end Erdos552

#print axioms Erdos552.trace_budget_principal_double
#print axioms Erdos552.trace_budget_19
#print axioms Erdos552.trace_budget_odd_multiplicity
