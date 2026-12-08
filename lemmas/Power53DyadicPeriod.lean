import Power53Order

namespace Power53Order

private theorem modulus_gt_one (k : Nat) : 1 < 2 ^ (k + 2) :=
  Nat.one_lt_pow (by omega) (by decide)

private theorem multiple_residue {m q : Nat} (hq : 1 < q)
    (h : 53 ^ m % q = 1) (j : Nat) : 53 ^ (m * j) % q = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt hq]

private theorem residue_iff_divides {u q : Nat} (hq : 1 < q) :
    53 ^ u % q = 1 ↔ q ∣ 53 ^ u - 1 := by
  constructor
  · intro h
    have decomp := Nat.div_add_mod (53 ^ u) q
    rw [h] at decomp
    exact ⟨53 ^ u / q, by omega⟩
  · rintro ⟨j, hj⟩
    have pos : 0 < 53 ^ u := Nat.pow_pos (by decide)
    have eq : 53 ^ u = 1 + q * j := by omega
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-- The multiplicative order of 53 modulo `2^(k+2)` is exactly `2^k`. -/
theorem period_iff (u k : Nat) : 53 ^ u % 2 ^ (k + 2) = 1 ↔ 2 ^ k ∣ u := by
  constructor
  · intro h
    cases k with
    | zero => exact Nat.one_dvd _
    | succ j => exact necessary_period j ((residue_iff_divides (modulus_gt_one (j + 1))).mp h)
  · rintro ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := dyadic_valuation k
    apply multiple_residue (modulus_gt_one k) _ j
    rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (modulus_gt_one k)]

/-- The same order criterion expressed as divisibility of the predecessor. -/
theorem dvd_sub_one_iff (u k : Nat) : 2 ^ (k + 2) ∣ 53 ^ u - 1 ↔ 2 ^ k ∣ u :=
  (residue_iff_divides (modulus_gt_one k)).symm.trans (period_iff u k)

/-- An odd multiple of a dyadic exponent retains its first nonzero binary
digit above one. -/
theorem odd_multiple_residue (k j : Nat) :
    53 ^ (2 ^ k * (2 * j + 1)) % (2 ^ (k + 3)) = 1 + 2 ^ (k + 2) := by
  have later := (period_iff (2 ^ (k + 1) * j) (k + 1)).mpr (Nat.dvd_mul_right _ _)
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_succ, Nat.pow_add,
    Nat.mul_mod, later, Nat.one_mul, Nat.mod_mod, half_residue, Nat.add_comm]

/-- For an odd multiple of `2^k`, the exact exponent of two in `53^u - 1`
is `k + 2`. -/
theorem odd_multiple_exact_v2 (k j : Nat) :
    2 ^ (k + 2) ∣ 53 ^ (2 ^ k * (2 * j + 1)) - 1 ∧
    ¬ 2 ^ (k + 3) ∣ 53 ^ (2 ^ k * (2 * j + 1)) - 1 := by
  constructor
  · exact (dvd_sub_one_iff _ k).mpr (Nat.dvd_mul_right _ _)
  · intro h
    have div := (dvd_sub_one_iff _ (k + 1)).mp h
    rw [Nat.pow_succ 2 k, Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < 2))] at div
    omega

end Power53Order
