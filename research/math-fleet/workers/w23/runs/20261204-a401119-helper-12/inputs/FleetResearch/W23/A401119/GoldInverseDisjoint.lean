import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Orbit
import Mathlib

/-!
Arithmetic separating the Gold exponents from their multiplicative inverses
up to Frobenius shifts. Source target oeis-a401119, attributed to @max-otc.
These lemmas concern ordinary natural-number residues only.
-/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem gold_product_reduction (n k l : ℕ) :
    Nat.ModEq (2 ^ n - 1) ((2 ^ k + 1) * (2 ^ l + 1))
      (1 + 2 ^ k + 2 ^ l + 2 ^ ((k + l) % n)) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (k + l)) (2 ^ ((k + l) % n)) := by
    simpa only [Nat.ModEq, mul_one] using power_index_remainder n 1 (k + l)
  rw [show (2 ^ k + 1) * (2 ^ l + 1) = 1 + 2 ^ k + 2 ^ l + 2 ^ (k + l) by
    rw [pow_add]
    ring]
  exact hpow.add_left (1 + 2 ^ k + 2 ^ l)

theorem gold_product_reduction_lt {n k l : ℕ} (hn : 4 ≤ n) (hne : 2 ∣ n)
    (hk : k < n) (hke : 2 ∣ k) (hl : l < n) (hle : 2 ∣ l) :
    1 + 2 ^ k + 2 ^ l + 2 ^ ((k + l) % n) < 2 ^ n - 1 := by
  have hn0 : 0 < n := by omega
  have hrem : 2 ∣ (k + l) % n := (Nat.dvd_mod_iff hne).mpr (dvd_add hke hle)
  have hmax (j : ℕ) (hj : j < n) (he : 2 ∣ j) : 2 ^ j ≤ 2 ^ (n - 2) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    omega
  have hpk := hmax k hk hke
  have hpl := hmax l hl hle
  have hpr := hmax ((k + l) % n) (Nat.mod_lt _ hn0) hrem
  have hq : 2 ^ n = 2 ^ (n - 2) * 4 := by
    calc
      2 ^ n = 2 ^ ((n - 2) + 2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ n)]
      _ = 2 ^ (n - 2) * 4 := by norm_num [pow_add]
  have hp : 4 ≤ 2 ^ (n - 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n - 2)
  omega

theorem gold_product_not_power {n k l : ℕ} (hn : 4 ≤ n) (hne : 2 ∣ n)
    (hk0 : 0 < k) (hk : k < n) (hke : 2 ∣ k)
    (hl0 : 0 < l) (hl : l < n) (hle : 2 ∣ l) (t : ℕ) :
    ¬ Nat.ModEq (2 ^ n - 1) ((2 ^ k + 1) * (2 ^ l + 1)) (2 ^ t) := by
  intro h
  have hn0 : 0 < n := by omega
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ t) (2 ^ (t % n)) := by
    simpa only [Nat.ModEq, mul_one] using power_index_remainder n 1 t
  have heq := ((gold_product_reduction n k l).symm.trans (h.trans hpow)).eq_of_lt_of_lt
    (gold_product_reduction_lt hn hne hk hke hl hle)
    (power_lt_modulus (by omega : 2 ≤ n) (Nat.mod_lt t hn0))
  have hbig : 2 < 2 ^ (t % n) := by
    rw [← heq]
    have hp : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    have hq : 0 < 2 ^ l := pow_pos (by decide : 0 < 2) l
    have hr : 0 < 2 ^ ((k + l) % n) := pow_pos (by decide : 0 < 2) _
    omega
  have ht2 : 2 ≤ t % n := by
    by_contra! hsmall
    have hle2 : 2 ^ (t % n) ≤ 2 := Nat.pow_le_pow_right
      (by decide : 0 < 2) (by omega : t % n ≤ 1)
    omega
  have hdiv : 4 ∣ 1 + 2 ^ k + 2 ^ l + 2 ^ ((k + l) % n) := by
    rw [heq]
    exact pow_dvd_pow (2 : ℕ) ht2
  have hk4 : 4 ∣ 2 ^ k := pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ k)
  have hl4 : 4 ∣ 2 ^ l := pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ l)
  by_cases hr0 : (k + l) % n = 0
  · rw [hr0, pow_zero] at hdiv
    omega
  · have hre : 2 ∣ (k + l) % n := (Nat.dvd_mod_iff hne).mpr (dvd_add hke hle)
    have hr4 : 4 ∣ 2 ^ ((k + l) % n) :=
      pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ (k + l) % n)
    omega

theorem gold_not_mem_inverse_gold_orbit {n k l e : ℕ} (hn : 4 ≤ n) (hne : 2 ∣ n)
    (hk0 : 0 < k) (hk : k < n) (hke : 2 ∣ k)
    (hl0 : 0 < l) (hl : l < n) (hle : 2 ∣ l)
    (hinv : Nat.ModEq (2 ^ n - 1) ((2 ^ k + 1) * e) 1) :
    2 ^ l + 1 ∉ orbit n e := by
  intro hf
  rcases Finset.mem_image.mp hf with ⟨t, _ht, he⟩
  have hshift : Nat.ModEq (2 ^ n - 1) (2 ^ t * e) (2 ^ l + 1) := by
    change (2 ^ t * e) % (2 ^ n - 1) = (2 ^ l + 1) % (2 ^ n - 1)
    rw [← he, Nat.mod_mod]
  have hprod := hshift.symm.mul_left (2 ^ k + 1)
  rw [show (2 ^ k + 1) * (2 ^ t * e) = 2 ^ t * ((2 ^ k + 1) * e) by ring] at hprod
  apply gold_product_not_power hn hne hk0 hk hke hl0 hl hle t
  exact hprod.trans (by simpa only [mul_one] using hinv.mul_left (2 ^ t))

end MathFleet.W23.A401119
