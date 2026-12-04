import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.AgreementSieve
import FleetResearch.W23.A401119.Subfield
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem subfield_frobenius_agreement_sieve {t n d g : ℕ} (ht : 0 < t) (hn : 0 < n)
    (htn : t ∣ n) (hd : d ≠ 0) (i : ℕ) (hg : g ∣ 2 ^ t - 1)
    (hde : Nat.ModEq g d (2 ^ i)) : (g + 1) * g ≤ (2 ^ t - 1) * diffUnif n d := by
  exact (frobenius_agreement_divisor_sieve ht hd i hg hde).trans
    (Nat.mul_le_mul_left _ (diffUnif_subfield_le ht.ne' hn.ne' htn d))

theorem large_agreement_subgroup_blocks_every_multiple {t n d g : ℕ}
    (ht : 0 < t) (hn : 0 < n) (htn : t ∣ n) (hd : d ≠ 0) (i : ℕ)
    (hg : g ∣ 2 ^ t - 1) (hde : Nat.ModEq g d (2 ^ i))
    (hlarge : (2 ^ t - 1) * 4 < (g + 1) * g) : 4 < diffUnif n d := by
  by_contra h
  have hh := subfield_frobenius_agreement_sieve ht hn htn hd i hg hde
  exact (Nat.not_lt_of_ge (hh.trans (Nat.mul_le_mul_left _ (Nat.le_of_not_gt h)))) hlarge

theorem mod_fiftyone_subfield_obstruction {n d i : ℕ} (hn : 0 < n) (h8 : 8 ∣ n)
    (hd : d ≠ 0) (h : Nat.ModEq 51 d (2 ^ i)) : 11 ≤ diffUnif n d := by
  have hh := subfield_frobenius_agreement_sieve (t := 8) (by decide) hn h8 hd i (by decide) h
  norm_num at hh
  omega

theorem mod_eightyfive_subfield_obstruction {n d i : ℕ} (hn : 0 < n) (h8 : 8 ∣ n)
    (hd : d ≠ 0) (h : Nat.ModEq 85 d (2 ^ i)) : 29 ≤ diffUnif n d := by
  have hh := subfield_frobenius_agreement_sieve (t := 8) (by decide) hn h8 hd i (by decide) h
  norm_num at hh
  omega

end MathFleet.W23.A401119
