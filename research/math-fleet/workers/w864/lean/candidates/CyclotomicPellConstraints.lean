import OMAStatements.S_mse_3336724
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq

namespace MathFleet.W864

private theorem nine_power_residue (n : ℕ) : 9 ^ (n + 1) ≡ 9 [MOD 24] := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul (Nat.ModEq.refl 9)).trans (by decide : 9 * 9 ≡ 9 [MOD 24])

/-- The two local arithmetic implications used in the prime-power-index sieve. -/
theorem cyclotomic_pell_constraints :
    (∀ (p u z c k : ℕ), u ≠ 0 → z ≠ 0 → c ≠ 0 → k ≠ 0 →
      ¬ p ∣ z → ¬ p ∣ c → u * z = c * k ^ 4 →
      u.factorization p = 4 * k.factorization p) ∧
    (∀ (D y n : ℕ), D * y ^ 2 = 9 ^ (n + 1) + 1 → D % 24 = 10) := by
  constructor
  · intro p u z c k hu hz hc hk hpz hpc heq
    have h := congrArg (fun t : ℕ => t.factorization p) heq
    simpa only [Nat.factorization_mul hu hz, Nat.factorization_mul hc (pow_ne_zero 4 hk),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hpz, Nat.factorization_eq_zero_of_not_dvd hpc,
      add_zero, zero_add] using h
  · intro D y n h
    have raw : ((D % 24) * (y % 24) ^ 2) % 24 = 10 := by
      calc
        _ = (D * y ^ 2) % 24 := (Nat.mod_modEq D 24).mul ((Nat.mod_modEq y 24).pow 2)
        _ = (9 ^ (n + 1) + 1) % 24 := congrArg (fun t : ℕ => t % 24) h
        _ = (9 + 1) % 24 := (nine_power_residue n).add (Nat.ModEq.refl 1)
        _ = 10 := by decide
    have table : ∀ a b : Fin 24, (a.val * b.val ^ 2) % 24 = 10 → a.val = 10 := by decide
    exact table ⟨D % 24, Nat.mod_lt _ (by decide)⟩ ⟨y % 24, Nat.mod_lt _ (by decide)⟩ raw

end MathFleet.W864
