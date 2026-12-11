import Mathlib

namespace Fleet661

theorem independentContexts_norm_product (x y a b : ℤ) :
    (x*a-y*b)^2+(x*b+y*a)^2=(x^2+y^2)*(a^2+b^2) := by ring

theorem independentContexts_corner_exponents (m k l : ℕ)
    (hk : k ≤ 2*m) (hl : l ≤ 2*m) :
    min m (m+l) + min (2*m) (2*m-k) = 3*m-k ∧
    min (2*m) (2*m-l) + min m (m+k) = 3*m-l := by
  omega

theorem independentContexts_corner_decode (m k l k' l' : ℕ)
    (hk : k ≤ m) (hl : l ≤ m) (hk' : k' ≤ m) (hl' : l' ≤ m)
    (h₁ : 3*m-k = 3*m-k') (h₂ : 3*m-l = 3*m-l') :
    k=k' ∧ l=l' := by omega

theorem independentContexts_cancel_residual (a b r : ℕ)
    (hr : 0 < r) (h : a*r=b*r) : a=b := by
  exact (Nat.mul_right_cancel_iff_of_pos hr).mp h

end Fleet661
