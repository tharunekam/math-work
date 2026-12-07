import Mathlib

namespace E1052SecondaryValuation

/-- The unique representative of -k modulo u in [0,u). -/
def negResidue (k u : ℕ) : ℕ := (u - k % u) % u

/-- Every positive solution to 0 = k + d (mod u) is at least this residue. -/
theorem residue_le_of_dvd_add {k d u : ℕ} (hu : 0 < u) (h : u ∣ k + d) :
    negResidue k u ≤ d := by
  have hk := Nat.mod_lt k hu
  have hd := Nat.mod_lt d hu
  have hzero : (k % u + d % u) % u = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd h
  have hle := Nat.mod_le d u
  by_cases hz : k % u = 0
  · simp [negResidue, hz]
  · have hpos : 0 < k % u := by omega
    have hsum : u ≤ k % u + d % u := by
      by_contra! hlt
      rw [Nat.mod_eq_of_lt hlt] at hzero
      omega
    have hsmall : k % u + d % u - u < u := by omega
    rw [Nat.mod_eq_sub_mod hsum, Nat.mod_eq_of_lt hsmall] at hzero
    unfold negResidue
    rw [Nat.mod_eq_of_lt (by omega : u - k % u < u)]
    omega

/-- The certificate can test one cutoff column and all lower columns.
It quantifies over the logarithmic size of a cofactor via an explicit
bound d < 2^j, so consumers do not need any choice of log convention. -/
theorem finite_columns_suffice {k d W j E : ℕ} (hd : d < 2 ^ j)
    (hcut : 2 ^ j ≤ negResidue k (2 ^ W))
    (hcols : ∀ m < W, negResidue k (2 ^ m) < 2 ^ j → m < j + E)
    {m : ℕ} (hm : 2 ^ m ∣ k + d) : m < j + E := by
  have hlt : m < W := by
    by_contra! hlarge
    have hdiv : 2 ^ W ∣ 2 ^ m := pow_dvd_pow 2 hlarge
    have hres := residue_le_of_dvd_add (k := k) (d := d) (u := 2 ^ W)
      (by positivity) (dvd_trans hdiv hm)
    omega
  apply hcols m hlt
  exact lt_of_le_of_lt (residue_le_of_dvd_add (by positivity) hm) hd

end E1052SecondaryValuation
