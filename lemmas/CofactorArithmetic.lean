import Init

namespace Level19Numerics

def squareMod (b m : Nat) : Nat → Nat
  | 0 => b % m
  | k + 1 => (squareMod b m k) ^ 2 % m

theorem squareMod_eq (b m k : Nat) : squareMod b m k = b ^ (2 ^ k) % m := by
  induction k with
  | zero => simp [squareMod]
  | succ k ih =>
    rw [squareMod, ih, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_succ]

theorem residue : (257 : Nat) ^ (2 ^ 19 : Nat) % 196 = 193 := by
  exact (squareMod_eq 257 196 19).symm.trans (by decide)

theorem half_data {b : Nat} (h : b % 196 = 193) (hb : 257 ∣ b) :
    let q := (b + 1) / 2
    q % 2 = 1 ∧ 1 < q ∧ ¬ 257 ∣ q ∧ 49 ∣ 1 + q ∧ 2 * q = b + 1 := by
  dsimp only
  have hmod := Nat.mod_add_div b 196
  rw [h] at hmod
  omega

#print axioms Level19Numerics.residue
#print axioms Level19Numerics.half_data
end Level19Numerics
