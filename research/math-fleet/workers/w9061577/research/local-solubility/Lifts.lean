import Mathlib

namespace W9061577.LocalSolubility

def pyramidSix (a : ℤ) : ℤ := a * (a + 1) * (2*a + 1)

/-- At the dyadic place one square-pyramidal summand already suffices. -/
theorem dyadic_progression (n : ℤ) (k : ℕ) :
    ∃ a : ℤ, (2 : ℤ)^(k+1) ∣ pyramidSix a - 6*n := by
  induction k with
  | zero =>
    refine ⟨0,-3*n,?_⟩
    unfold pyramidSix
    ring
  | succ k ih =>
    obtain ⟨a,q,hq⟩ := ih
    refine ⟨a-(2:ℤ)^(k+1)*q,
      -3*q*a*(a+1) + (2:ℤ)^k*q^2*(6*a+3) - q^3*((2:ℤ)^(k+1))^2,?_⟩
    simp only [pyramidSix, pow_succ] at hq ⊢
    linear_combination hq

/-- The derivative of z³−z is −1 at a base solution z=0 mod p. -/
theorem odd_chart_lift (p r : ℤ) (hr : p ∣ r) (k : ℕ) :
    ∃ z : ℤ, p ∣ z ∧ p^(k+1) ∣ z^3-z-r := by
  induction k with
  | zero =>
    obtain ⟨q,hq⟩ := hr
    refine ⟨0,dvd_zero _, -q,?_⟩
    simp [hq]
  | succ k ih =>
    obtain ⟨z,⟨c,hc⟩,⟨q,hq⟩⟩ := ih
    refine ⟨z+p^(k+1)*q, ⟨c+p^k*q,?_⟩,
      3*c*z*q + 3*z*p^k*q^2 + p^(2*k+1)*q^3,?_⟩
    · rw [hc,pow_succ]
      ring
    · have hcross : p*c*z=z^2 := by rw [← hc]; ring
      rw [show 2*k+1=k+k+1 by omega,pow_succ (p:ℤ) (k+k),pow_add]
      simp only [pow_succ] at hq ⊢
      linear_combination hq - 3 * p^k * p * q * hcross

/-- The cubic defining the splitting-field test has no linear factor modulo 7. -/
theorem no_root_mod_seven : ∀ x : ZMod 7, x^3-x ≠ 210768 := by decide

end W9061577.LocalSolubility
