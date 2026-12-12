import Mathlib

namespace Erdos552

/-- Multiplication by a quadratic generator changes a norm by minus q. -/
theorem leave_rational_norm_generator (q x y : ℚ) :
    (q*y)^2-q*x^2 = -q*(x^2-q*y^2) := by ring

/-- A rank two Gram block gives the corresponding quadratic norm. -/
theorem leave_rational_norm_block (q x y : ℚ) :
    q*x^2-y^2 = -(y^2-q*x^2) := by ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leave_norm_mod9 :
    ∀ x y z h : Fin 9,
      h.val % 3 ≠ 0 →
      (x.val*x.val+z.val*z.val)%9 = (3*h.val*y.val*y.val)%9 →
      x.val%3=0 ∧ y.val%3=0 ∧ z.val%3=0 := by decide

set_option maxRecDepth 100000 in
theorem leave_order4000_square_class :
    ∀ c : Fin 11, (c.val=1 ∨ c.val=2 ∨ c.val=5 ∨ c.val=10) →
      (∃ x : Fin 3, (x.val*x.val)%3=c.val%3) →
      (∃ y : Fin 23, (y.val*y.val)%23=c.val%23) →
      c.val=1 := by decide

theorem leave_order4000_rank_ledger (f g h : ℕ)
    (hf : f = 1395) (hg : g = 2604) (hh : 2*h = g) :
    f+h=2697 ∧ f+h+1=2698 := by omega

end Erdos552

#print axioms Erdos552.leave_rational_norm_generator
#print axioms Erdos552.leave_rational_norm_block
#print axioms Erdos552.leave_norm_mod9
#print axioms Erdos552.leave_order4000_square_class
#print axioms Erdos552.leave_order4000_rank_ledger
