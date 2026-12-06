import OMAStatements.S_mse_3336724
import Mathlib.Tactic

namespace MathFleet.W864

/-- The two coprime-up-to-two Lucas factors exclude an entire prime-power parameter. -/
theorem separated_factors_exclude_prime_power :
    ∀ (p a g x y : ℕ), p.Prime → 3 ≤ x → 3 ≤ y → Nat.gcd x y ∣ 2 →
      g * x * y ≠ p ^ a := by
  intro p a g x y hp hx hy hsmall heq
  have hxd : x ∣ p ^ a := by
    rw [← heq]
    exact ⟨g * y, by ring⟩
  have hyd : y ∣ p ^ a := by
    rw [← heq]
    exact ⟨g * x, by ring⟩
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).1 hxd
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).1 hyd
  rcases le_total i j with hij | hji
  · have hd : p ^ i ∣ 2 := (Nat.dvd_gcd (dvd_refl _) (pow_dvd_pow p hij)).trans hsmall
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  · have hd : p ^ j ∣ 2 := (Nat.dvd_gcd (pow_dvd_pow p hji) (dvd_refl _)).trans hsmall
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega

end MathFleet.W864
