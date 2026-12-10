import Mathlib
-- Integrated declarations depend on Fleet661.pinnedRotation_scalar_lower.


namespace Fleet661

/-- Equal product norms and a common nonzero coordinate force the other
coordinate to agree.  Used in the split-prime factor rigidity argument. -/
theorem sharedStar_product_rigidity {F : Type*} [Field F]
    (a b c d : F) (ha : a ≠ 0) (hac : a = c) (hn : a*b = c*d) :
    b = d := by
  subst c
  exact mul_left_cancel₀ ha hn

/-- A shared unit component of equal-norm factors forces both split
components to agree, even when the other component is zero. -/
theorem sharedStar_split_rigidity {F : Type*} [Field F]
    (a b c d : F) (hn : a*b = c*d)
    (h : (a = c ∧ a ≠ 0) ∨ (b = d ∧ b ≠ 0)) :
    a = c ∧ b = d := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨h1, sharedStar_product_rigidity a b c d h2 h1 hn⟩
  · exact ⟨sharedStar_product_rigidity b a d c h2 h1
      (by simpa only [mul_comm b a, mul_comm d c] using hn), h1⟩

/-- Equal norms and a nonzero lattice-scale difference force a quadratic
cost; no scalar-conjugate parametrization is assumed. -/
theorem sharedStar_equalNorm_cost (a b c d C k l : ℤ)
    (hn : a^2+b^2 = c^2+d^2) (hx : a-c=C*k) (hy : b-d=C*l)
    (hne : k ≠ 0 ∨ l ≠ 0) : C^2 ≤ 4*(a^2+b^2) := by
  have hlow := pinnedRotation_scalar_lower C k l hne
  have hdiff : (a-c)^2+(b-d)^2 ≤ 4*(a^2+b^2) := by
    nlinarith only [hn, sq_nonneg (a+c), sq_nonneg (b+d)]
  rw [hx, hy] at hdiff
  exact hlow.trans hdiff

end Fleet661
