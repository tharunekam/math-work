import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! A large binary seed cannot have a successor supported only on two and
three with three-exponent at most seven. This removes an entire extra
factor from the reserved three-bottom estimate. -/

namespace SevenSeedBudget

theorem smooth_seed_pow_impossible {r i j : ℕ} (hr : r.Prime)
    (hmod : r % 2097152 = 1) (heq : r + 1 = 2 ^ i * 3 ^ j)
    (hi : 1 ≤ i) (hj : j ≤ 7) : False := by
  have hr4 : r % 4 = 1 := by
    calc
      r % 4 = (r % 2097152) % 4 :=
        (Nat.mod_mod_of_dvd r (by decide : 4 ∣ 2097152)).symm
      _ = 1 := by rw [hmod]
  have hi1 : i = 1 := by
    by_contra hne
    have hi2 : 2 ≤ i := by clear * - hi hne; omega
    have hd : 4 ∣ r + 1 := by
      rw [heq]
      exact (pow_dvd_pow 2 hi2).mul_right _
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hr4] at hm
    norm_num at hm
  rw [hi1, pow_one] at heq
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  norm_num at hpow
  have hsmall : r < 2097152 := by clear * - heq hpow; omega
  rw [Nat.mod_eq_of_lt hsmall] at hmod
  have htwo := hr.two_le
  omega

end SevenSeedBudget

#print axioms SevenSeedBudget.smooth_seed_pow_impossible
