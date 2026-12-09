import Mathlib

namespace Fleet661CleanClass

/-- Algebraic equality underlying the clean class decoder. -/
theorem clean_labels_same_class (h d f z : ℕ)
    (hd : Nat.gcd h z = d) (hf : Nat.gcd h z = f) : d = f :=
  hd.symm.trans hf

/-- The affine quotient congruence after division by a common factor. -/
theorem quotient_diff_factor (p u v : ℤ) :
    p*u - p*v = p*(u-v) := by ring

/-- Extra valuation from an affine quotient divisibility certificate. -/
theorem extra_factor (p u v : ℤ) (h : p ∣ u-v) :
    p^2 ∣ p*u-p*v := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  calc
    p*u-p*v = p*(u-v) := by ring
    _ = p^2*w := by rw [hw]; ring

end Fleet661CleanClass
