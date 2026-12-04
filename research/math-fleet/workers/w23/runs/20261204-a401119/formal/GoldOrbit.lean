import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Orbit
import Mathlib

/-!
Gold exponents have two nonzero binary digits. Their canonical Frobenius
orbits are equal exactly when their index gaps agree up to reversal.
This is an orbit-identification helper for the registered OEIS A401119
statement attributed to @max-otc; it does not classify all admissible exponents.
-/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem two_powers_lt_modulus_of_lt {n i j : ℕ} (hn : 3 ≤ n)
    (hij : i < j) (hjn : j < n) :
    2 ^ i + 2 ^ j < 2 ^ n - 1 := by
  have hi2 : i ≤ n - 2 := by omega
  have hj1 : j ≤ n - 1 := by omega
  have hlo : 2 ^ i ≤ 2 ^ (n - 2) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi2
  have hhi : 2 ^ j ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj1
  have hstep : 2 ^ (n - 1) = 2 ^ (n - 2) * 2 := by
    have hs : n - 2 + 1 = n - 1 := by omega
    rw [← hs, pow_succ]
  have hfull : 2 ^ n = 2 ^ (n - 2) * 4 := by
    calc
      2 ^ n = 2 ^ ((n - 2) + 2) :=
        congrArg (fun t : ℕ => (2 : ℕ) ^ t) (by omega)
      _ = 2 ^ (n - 2) * 4 := by norm_num [pow_add]
  have htwo : 2 ≤ 2 ^ (n - 2) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show 1 ≤ n - 2 by omega))
  rw [hstep] at hhi
  omega

theorem two_powers_lt_modulus {n i j : ℕ} (hn : 3 ≤ n)
    (hin : i < n) (hjn : j < n) (hne : i ≠ j) :
    2 ^ i + 2 ^ j < 2 ^ n - 1 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact two_powers_lt_modulus_of_lt hn h hjn
  · rw [add_comm]
    exact two_powers_lt_modulus_of_lt hn h hin

theorem gold_exponent_lt_modulus {n k : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) :
    2 ^ k + 1 < 2 ^ n - 1 := by
  simpa only [pow_zero, Nat.add_comm] using
    (two_powers_lt_modulus_of_lt hn hk0 hkn)

theorem gold_shifted_indices_ne {n k j : ℕ} (hn : 0 < n)
    (hk0 : 0 < k) (hkn : k < n) (hjn : j < n) :
    (j + k) % n ≠ j := by
  intro h
  have hmod : Nat.ModEq n (j + k) (j + 0) := by
    change (j + k) % n = (j + 0) % n
    simpa only [Nat.add_zero, Nat.mod_eq_of_lt hjn] using h
  have hkmod : Nat.ModEq n k 0 := Nat.ModEq.add_left_cancel' j hmod
  have hkzero : k = 0 := hkmod.eq_of_lt_of_lt hkn hn
  omega

theorem gold_rotation_residue {n k j : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) (hjn : j < n) :
    (2 ^ j * (2 ^ k + 1)) % (2 ^ n - 1) =
      2 ^ ((j + k) % n) + 2 ^ j := by
  have hnpos : 0 < n := by omega
  have hr : (j + k) % n < n := Nat.mod_lt _ hnpos
  have hne : (j + k) % n ≠ j :=
    gold_shifted_indices_ne hnpos hk0 hkn hjn
  have hsum : 2 ^ ((j + k) % n) + 2 ^ j < 2 ^ n - 1 :=
    two_powers_lt_modulus hn hr hjn hne
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (j + k)) (2 ^ ((j + k) % n)) := by
    change 2 ^ (j + k) % (2 ^ n - 1) = 2 ^ ((j + k) % n) % (2 ^ n - 1)
    simpa only [Nat.mul_one] using power_index_remainder n 1 (j + k)
  calc
    (2 ^ j * (2 ^ k + 1)) % (2 ^ n - 1) =
        (2 ^ (j + k) + 2 ^ j) % (2 ^ n - 1) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add]
    _ = (2 ^ ((j + k) % n) + 2 ^ j) % (2 ^ n - 1) :=
      hpow.add_right (2 ^ j)
    _ = 2 ^ ((j + k) % n) + 2 ^ j := Nat.mod_eq_of_lt hsum

theorem gold_rotation_cases {n k l j : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) (hl0 : 0 < l)
    (hjn : j < n)
    (heq : (2 ^ j * (2 ^ k + 1)) % (2 ^ n - 1) = 2 ^ l + 1) :
    l = k ∨ l = n - k := by
  rw [gold_rotation_residue hn hk0 hkn hjn] at heq
  have hzero : (j + k) % n = 0 ∨ j = 0 := by
    by_cases hr0 : (j + k) % n = 0
    · exact Or.inl hr0
    · right
      by_contra hj0
      have hpmod : ∀ t : ℕ, t ≠ 0 → (2 ^ t) % 2 = 0 := by
        intro t ht
        exact Nat.mod_eq_zero_of_dvd (dvd_pow (dvd_refl 2) ht)
      have hr2 := hpmod ((j + k) % n) hr0
      have hj2 := hpmod j hj0
      have hl2 := hpmod l (by omega)
      have hpar := congrArg (fun t : ℕ => t % 2) heq
      change (2 ^ ((j + k) % n) + 2 ^ j) % 2 = (2 ^ l + 1) % 2 at hpar
      rw [Nat.add_mod (2 ^ ((j + k) % n)) (2 ^ j) 2,
        Nat.add_mod (2 ^ l) 1 2, hr2, hj2, hl2] at hpar
      omega
  rcases hzero with hr0 | hj0
  · have hp : (2 : ℕ) ^ j = 2 ^ l := by
      rw [hr0, pow_zero] at heq
      omega
    have hjl : j = l := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hp
    have hdiv : n ∣ j + k := Nat.dvd_of_mod_eq_zero hr0
    have hge : n ≤ j + k := Nat.le_of_dvd (by omega : 0 < j + k) hdiv
    have hmod : Nat.ModEq n (j + k) n := by
      change (j + k) % n = n % n
      simpa only [Nat.mod_self] using hr0
    have hle : j + k ≤ n := hmod.le_of_lt_add (by omega)
    right
    omega
  · subst j
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hkn, pow_zero] at heq
    have hp : (2 : ℕ) ^ k = 2 ^ l := Nat.add_right_cancel heq
    left
    exact (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hp).symm

theorem gold_orbit_eq_iff {n k l : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) (hl0 : 0 < l) (hln : l < n) :
    orbit n (2 ^ k + 1) = orbit n (2 ^ l + 1) ↔
      l = k ∨ l = n - k := by
  constructor
  · intro h
    have hbound : 2 ^ l + 1 < 2 ^ n - 1 :=
      gold_exponent_lt_modulus hn hl0 hln
    have hmem : 2 ^ l + 1 ∈ orbit n (2 ^ l + 1) := by
      apply Finset.mem_image.mpr
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hbound]
    rw [← h] at hmem
    obtain ⟨j, hj, hval⟩ := Finset.mem_image.mp hmem
    exact gold_rotation_cases hn hk0 hkn hl0 (Finset.mem_range.mp hj) hval
  · rintro (hl | hl)
    · subst l
      rfl
    · have hmem : 2 ^ l + 1 ∈ orbit n (2 ^ k + 1) := by
        apply Finset.mem_image.mpr
        refine ⟨l, Finset.mem_range.mpr hln, ?_⟩
        have hsum : l + k = n := by omega
        rw [gold_rotation_residue hn hk0 hkn hln, hsum, Nat.mod_self, pow_zero, Nat.add_comm]
      exact (orbit_eq_of_mem (by omega : 0 < n) hmem).symm

end MathFleet.W23.A401119
