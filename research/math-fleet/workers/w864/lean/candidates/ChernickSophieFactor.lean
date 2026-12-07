import OMAStatements.S_mse_3336724
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic

namespace MathFleet.W864

private theorem sophie_composite (z : ℕ) (hz : 1 < z) :
    ¬ Nat.Prime (4 * z ^ 4 + 1) := by
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, z = v + 2 := ⟨z - 2, by omega⟩
  apply Nat.not_prime_of_mul_eq
    (a := 2 * v ^ 2 + 6 * v + 5) (b := 2 * v ^ 2 + 10 * v + 13)
  · ring
  · omega
  · omega

/-- For r=n+4, the factor with index n mod 4 is composite in both
parameter classes forced by the fourth-power condition. -/
theorem chernick_sophie_factor (n x : ℕ) (hx : 0 < x) :
    ¬ Nat.Prime (18 * 2 ^ (n % 4) *
      (2 ^ n * (if n % 2 = 0 then 18 else 72) * x ^ 4) + 1) := by
  let a : ℕ := if n % 2 = 0 then 1 else 3
  let j := n % 4
  let v := (n + j + a - 1) / 4
  have hs : (if n % 2 = 0 then 18 else 72 : ℕ) = 2 ^ a * 9 := by
    by_cases h : n % 2 = 0 <;> simp [a, h]
  have hE : n + j + a + 1 = v * 4 + 2 := by
    dsimp [v, j, a]
    split <;> omega
  have hfactor : 18 * 2 ^ j * (2 ^ n * (2 ^ a * 9) * x ^ 4) + 1 =
      4 * (3 * 2 ^ v * x) ^ 4 + 1 := by
    calc
      _ = 3 ^ 4 * 2 ^ (n + j + a + 1) * x ^ 4 + 1 := by
        simp only [pow_add, pow_one]
        ring
      _ = _ := by rw [hE, pow_add, pow_mul]; ring
  have hpow : 0 < 2 ^ v := by positivity
  have hlarge : 1 < 3 * 2 ^ v * x := by nlinarith [Nat.mul_pos hpow hx]
  change ¬ Nat.Prime (18 * 2 ^ j * (2 ^ n * (if n % 2 = 0 then 18 else 72) * x ^ 4) + 1)
  rw [hs, hfactor]
  exact sophie_composite _ hlarge

/-- The exponent congruences supplied by reduction at 5 and 13 force a
composite designated factor for every number of bands. -/
theorem chernick_residue_obstruction (n x a b : ℕ) (hx : 0 < x)
    (ha : a < 4) (hb : b < 4) (h5 : (2 * n + 1 + a + 3 * b) % 4 = 0)
    (h13 : (2 * n + 3 + a) % 4 = 0) :
    ¬ Nat.Prime (18 * 2 ^ (n % 4) * (2 ^ n * (2 ^ a * 3 ^ b) * x ^ 4) + 1) := by
  have hb2 : b = 2 := by omega
  have hsa : 2 ^ a * 3 ^ b = (if n % 2 = 0 then 18 else 72 : ℕ) := by
    by_cases h : n % 2 = 0
    · have h1 : a = 1 := by omega
      simp [hb2, h1, h]
    · have h3 : a = 3 := by omega
      simp [hb2, h3, h]
  rw [hsa]
  exact chernick_sophie_factor n x hx

end MathFleet.W864
