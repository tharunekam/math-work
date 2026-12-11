import Mathlib

namespace Fleet661

theorem independentContexts_cancel_residual (a b r : ℕ)
    (hr : 0 < r) (h : a*r=b*r) : a=b := by
  exact mul_right_cancel₀ (Nat.ne_of_gt hr) h

end Fleet661
