import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas

namespace Erdos1052.BinaryLayers

private theorem odd_powers_mod {q x : Nat} (hone : 1 % q = 1)
    (hsquare : x ^ 2 % q = 1) (k : Nat) : x ^ (2 * k + 1) % q = x % q := by
  rw [Nat.pow_add_one, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ 2) k q,
    hsquare, Nat.one_pow, hone, Nat.one_mul, Nat.mod_mod]

theorem layer_of_residue {q e r : Nat} (hone : 1 % q = 1)
    (hsquare : r ^ 2 % q = 1) (hminus : (r + 1) % q = 0)
    (hbase : 2 ^ e % q = r) (k : Nat) : q ∣ 2 ^ (e * (2 * k + 1)) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.pow_mul]
  have hsq : (2 ^ e) ^ 2 % q = 1 := by
    rw [Nat.pow_mod (2 ^ e) 2 q, hbase, hsquare]
  have hzero : (2 ^ e + 1) % q = 0 := by
    rw [Nat.add_mod, hbase, hone, hminus]
  exact (Nat.add_mod_eq_add_mod_right 1 (odd_powers_mod hone hsq k)).trans hzero

set_option exponentiation.threshold 50000 in
theorem three_additional_suppliers (k : Nat) :
    1211393 ∣ 2 ^ (43264 * (2 * k + 1)) + 1 ∧
    2768897 ∣ 2 ^ (43264 * (2 * k + 1)) + 1 ∧
    1619977217 ∣ 2 ^ (43264 * (2 * k + 1)) + 1 := by
  exact ⟨layer_of_residue (r := 1211392) rfl rfl rfl rfl k,
    layer_of_residue (r := 2768896) rfl rfl rfl rfl k,
    layer_of_residue (r := 1619977216) rfl rfl rfl rfl k⟩

theorem exclude_thirteen_squared {a : Nat} (h : ¬ 1211393 ∣ 2 ^ a + 1) :
    ¬ ∃ k, a = 43264 * (2 * k + 1) := by
  intro hex
  obtain ⟨k, hk⟩ := hex
  exact h (hk ▸ (three_additional_suppliers k).1)

end Erdos1052.BinaryLayers

#print axioms Erdos1052.BinaryLayers.layer_of_residue
#print axioms Erdos1052.BinaryLayers.three_additional_suppliers
#print axioms Erdos1052.BinaryLayers.exclude_thirteen_squared
