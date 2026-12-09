import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Divisibility.Basic

/-! Modular arithmetic for the level-19 odd cofactor. -/
namespace Level19Numerics

private theorem square_residue (b m k : Nat) :
    Nat.rec (b % m) (fun _ r => r ^ 2 % m) k = b ^ (2 ^ k) % m := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (Nat.rec (b % m) (fun _ r => r ^ 2 % m) k) ^ 2 % m = _
    rw [ih, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_succ]

theorem residue : (257 : Nat) ^ (2 ^ 19 : Nat) % 196 = 193 := by
  exact (square_residue 257 196 19).symm.trans (by decide)

theorem half_data {b : Nat} (h : b % 196 = 193) (hb : 257 ∣ b) :
    let q := (b + 1) / 2
    q % 2 = 1 ∧ 1 < q ∧ ¬ 257 ∣ q ∧ 49 ∣ 1 + q ∧ 2 * q = b + 1 := by
  dsimp only
  have hmod := Nat.mod_add_div b 196
  rw [h] at hmod
  omega

end Level19Numerics
