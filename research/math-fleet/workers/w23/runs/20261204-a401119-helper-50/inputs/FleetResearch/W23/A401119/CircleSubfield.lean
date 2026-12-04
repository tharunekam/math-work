import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.AgreementSieve
import FleetResearch.W23.A401119.CircleAgreement
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem differenceFiber_map_le {K L : Type*} [Field K] [Field L] [Finite L]
    (f : K →+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard := by
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    change (f x + f a) ^ d + f x ^ d = f b
    have h : (x + a) ^ d + x ^ d = b := hx
    simpa only [map_add, map_pow] using congrArg f h
  · exact f.injective.injOn

theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv

theorem diffUnif_subfield_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) :
    diffUnif t d ≤ diffUnif n d := by
  obtain ⟨f⟩ := galoisField_subfield_embeds ht hn hdiv
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 t) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    calc
      (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard :=
        differenceFiber_map_le f.toRingHom d a b
      _ ≤ diffUnif n d :=
        ncard_differenceFiber_le_diffUnif n d (f a) (f b) ((map_ne_zero f).mpr ha)

theorem diffUnif_subfield_mod_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) ≠ 0) :
    diffUnif t (d % (2 ^ t - 1)) ≤ diffUnif n d := by
  rw [← diffUnif_mod t d ht hd hr]
  exact diffUnif_subfield_le ht hn hdiv d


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


theorem dyadic_circle_obstruction_in_multiples {s n d j : ℕ}
    (hn : 0<n) (hdiv : 2*(2^s) ∣ n) (hd : d≠0) (hj : 0<j) (hjm : j<2^s)
    (hbase : 2^(2^s)-1 ∣ d+1) (hcircle : Nat.ModEq (2^(2^s)+1) d (2^j)) :
    4 < diffUnif n d :=
  (dyadic_circle_frobenius_sieve hd hj hjm hbase hcircle).trans_le
    (diffUnif_subfield_le (by positivity) hn.ne' hdiv d)

theorem dyadic_slope_obstruction_in_multiples {s n d j t : ℕ}
    (hn : 0<n) (hdiv : 2*(2^s) ∣ n) (hd : d≠0) (hj : 0<j) (hjm : j<2^s)
    (hbase : d+1=(2^(2^s)-1)*t) (hslope : Nat.ModEq (2^(2^s)+1) (2*t+1) (2^j)) :
    4 < diffUnif n d :=
  (dyadic_nontrivial_power_slope_excluded hd hj hjm hbase hslope).trans_le
    (diffUnif_subfield_le (by positivity) hn.ne' hdiv d)

end MathFleet.W23.A401119
