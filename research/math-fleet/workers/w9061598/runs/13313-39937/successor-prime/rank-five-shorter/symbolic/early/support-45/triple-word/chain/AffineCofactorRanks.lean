import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace E1052.AffineCofactor

/-- Every divisor used at the successor of the residual cofactor divides the
corresponding integer affine norm. No condition on its primality is needed. -/
theorem terminal_divides {Q A B r C s e : ℕ}
    (hc : C = r ^ e * s) (hlinear : A * r ≡ B [MOD Q])
    (hs : Q ∣ s + 1) : Q ∣ A ^ e * C + B ^ e := by
  have hpow := hlinear.pow e
  have hstep : (A * r) ^ e * s + B ^ e ≡ B ^ e * s + B ^ e [MOD Q] :=
    (hpow.mul_right s).add_right _
  have hz : Q ∣ B ^ e * s + B ^ e := by
    rw [← Nat.mul_succ]
    exact dvd_mul_of_dvd_right hs _
  have target := Nat.modEq_zero_iff_dvd.mp (hstep.trans (Nat.modEq_zero_iff_dvd.mpr hz))
  simpa only [hc, mul_pow, Nat.mul_assoc] using target

private theorem affine_congruence {Q A B r : ℕ} (eqn : A * r = Q + B) :
    A * r ≡ B [MOD Q] := by
  rw [eqn]
  simp [Nat.ModEq, Nat.add_mod]

theorem one_generation {r j q C s e : ℕ}
    (h : j * r = q + 1) (hc : C = r ^ e * s) (hs : q ∣ s + 1) :
    q ∣ j ^ e * C + 1 := by
  simpa only [one_pow] using terminal_divides hc (affine_congruence h) hs

theorem two_generations {r j q m Q C s e : ℕ}
    (h : j * r = q + 1) (hm : m * q = Q + 1)
    (hc : C = r ^ e * s) (hs : Q ∣ s + 1) :
    Q ∣ (m * j) ^ e * C + (m + 1) ^ e := by
  have eqn : m * j * r = Q + (m + 1) := by
    calc
      m * j * r = m * (j * r) := Nat.mul_assoc _ _ _
      _ = m * q + m := by rw [h, Nat.mul_add, Nat.mul_one]
      _ = Q + (m + 1) := by rw [hm]; omega
  exact terminal_divides hc (affine_congruence eqn) hs

theorem three_generations {r j q m Q w Y C s e : ℕ}
    (h : j * r = q + 1) (hm : m * q = Q + 1) (hw : w * Q = Y + 1)
    (hc : C = r ^ e * s) (hs : Y ∣ s + 1) :
    Y ∣ (w * (m * j)) ^ e * C + (w * (m + 1) + 1) ^ e := by
  have first : m * (j * r) = Q + (m + 1) := by
    rw [h, Nat.mul_add, Nat.mul_one, hm]
    omega
  have eqn : w * (m * j) * r = Y + (w * (m + 1) + 1) := by
    calc
      w * (m * j) * r = w * (m * (j * r)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
      _ = w * Q + w * (m + 1) := by rw [first, Nat.mul_add]
      _ = Y + (w * (m + 1) + 1) := by rw [hw]; omega
  exact terminal_divides hc (affine_congruence eqn) hs

end E1052.AffineCofactor
