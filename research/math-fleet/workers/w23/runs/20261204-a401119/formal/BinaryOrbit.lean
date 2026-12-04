import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Orbit
import Mathlib

/-!
Binary Hamming weight on the ordinary natural representatives of the
registered Frobenius orbits for oeis-a401119 (@max-otc). In particular,
cyclic Frobenius shifts preserve weight, and a reduced Kasami exponent
with index k has k+1 nonzero bits.
-/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119
open scoped BigOperators

def binaryWeight (d : ℕ) : ℕ := d.bitIndices.length

theorem binary_weight_double (d : ℕ) : binaryWeight (2 * d) = binaryWeight d := by
  simp only [binaryWeight, Nat.bitIndices_two_mul, List.length_map]

theorem binary_weight_odd (d : ℕ) : binaryWeight (2 * d + 1) = binaryWeight d + 1 := by
  simp only [binaryWeight, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]

theorem binary_weight_shift (k d : ℕ) : binaryWeight (2 ^ k * d) = binaryWeight d := by
  simp only [binaryWeight, Nat.bitIndices_two_pow_mul, List.length_map]

theorem binary_weight_high_bit {k x : ℕ} (hx : x < 2 ^ k) :
    binaryWeight (2 ^ k + x) = binaryWeight x + 1 := by
  have hnot : k ∉ x.bitIndices.toFinset := by
    intro h
    exact (Nat.not_le_of_lt hx) (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp h))
  have hsum : (∑ i ∈ insert k x.bitIndices.toFinset, 2 ^ i) = 2 ^ k + x := by
    rw [Finset.sum_insert hnot, Finset.sum_toFinset_bitIndices_two_pow]
  have hbits : (2 ^ k + x).bitIndices.toFinset = insert k x.bitIndices.toFinset := by
    rw [← hsum, Finset.toFinset_bitIndices_sum_two_pow]
  have hc := congrArg Finset.card hbits
  rw [Finset.card_insert_of_notMem hnot,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup] at hc
  exact hc

theorem binary_weight_double_mod {n d : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1) :
    binaryWeight ((2 * d) % (2 ^ n - 1)) = binaryWeight d := by
  have hq : 2 ^ n = 2 * 2 ^ (n - 1) := by
    calc
      2 ^ n = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ = 2 * 2 ^ (n - 1) := by rw [pow_succ, Nat.mul_comm]
  by_cases hlo : d < 2 ^ (n - 1)
  · rw [Nat.mod_eq_of_lt (by omega : 2 * d < 2 ^ n - 1), binary_weight_double]
  · let x := d - 2 ^ (n - 1)
    have hdx : 2 ^ (n - 1) + x = d := by dsimp [x]; omega
    have hx : x < 2 ^ (n - 1) := by omega
    have hmul : 2 * d = (2 ^ n - 1) + (2 * x + 1) := by omega
    have hrem : 2 * x + 1 < 2 ^ n - 1 := by omega
    rw [hmul, Nat.add_mod_left, Nat.mod_eq_of_lt hrem, binary_weight_odd,
      ← hdx, binary_weight_high_bit hx]

theorem binary_weight_power_shift_mod {n d : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1) (t : ℕ) :
    binaryWeight ((2 ^ t * d) % (2 ^ n - 1)) = binaryWeight d := by
  induction t with
  | zero => simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hd]
  | succ t ih =>
    have hm : 0 < 2 ^ n - 1 := by omega
    have hshift : (2 * ((2 ^ t * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
        (2 ^ (t + 1) * d) % (2 ^ n - 1) := by
      simpa only [pow_one, Nat.add_comm 1 t] using shift_comp n d 1 t
    rw [← hshift, binary_weight_double_mod hn (Nat.mod_lt _ hm), ih]

theorem binary_weight_of_orbit_mem {n d e : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1)
    (he : e ∈ orbit n d) : binaryWeight e = binaryWeight d := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  exact binary_weight_power_shift_mod hn hd t

theorem binary_weight_mersenne (k : ℕ) : binaryWeight (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [binaryWeight]
  | succ k ih =>
    have hp : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
    rw [h, binary_weight_odd, ih]

theorem binary_weight_shift_add_one {k : ℕ} (hk : 0 < k) (d : ℕ) :
    binaryWeight (2 ^ k * d + 1) = binaryWeight d + 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h : 2 ^ (j + 1) * d + 1 = 2 * (2 ^ j * d) + 1 := by rw [pow_succ]; ring
  rw [h, binary_weight_odd, binary_weight_shift]

theorem binary_weight_kasami {k : ℕ} (hk : 0 < k) :
    binaryWeight (2 ^ (2 * k) - 2 ^ k + 1) = k + 1 := by
  have h : 2 ^ k * (2 ^ k - 1) = 2 ^ (2 * k) - 2 ^ k := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, show 2 * k = k + k by omega, pow_add]
  rw [← h, binary_weight_shift_add_one hk, binary_weight_mersenne]

theorem binary_weight_gold {k : ℕ} (hk : 0 < k) :
    binaryWeight (2 ^ k + 1) = 2 := by
  have h := binary_weight_shift_add_one hk 1
  simpa only [Nat.mul_one, binaryWeight, Nat.bitIndices_one, List.length_singleton] using h

end MathFleet.W23.A401119
