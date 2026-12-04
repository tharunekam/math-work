import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Kasami256
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem kasami_power_reduce_period {m p : ℕ} (hp : Nat.ModEq m (2 ^ p) 1) (k : ℕ) :
    Nat.ModEq m (2 ^ k) (2 ^ (k % p)) := by
  calc
    2 ^ k = 2 ^ (k % p) * (2 ^ p) ^ (k / p) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (k % p) [MOD m] := by
      simpa only [one_pow, mul_one] using (hp.pow (k / p)).mul_left (2 ^ (k % p))

theorem kasami_modEq_of_power {m k q r : ℕ} (hq : Nat.ModEq m (2 ^ k) q)
    (hr : Nat.ModEq m (q * q + 1) (r + q)) : Nat.ModEq m (kasamiExponent k) r := by
  apply hq.add_right_cancel
  calc
    kasamiExponent k + 2 ^ k = 2 ^ k * 2 ^ k + 1 := by
      rw [kasami_exponent_add, show 2 * k = k + k by omega, pow_add]
    _ ≡ q * q + 1 [MOD m] := (hq.mul hq).add_right 1
    _ ≡ r + q [MOD m] := hr

theorem even_kasami_index_of_unit {n k : ℕ} (hne : Even n)
    (hu : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1) : Even k := by
  apply Nat.even_iff.mpr
  by_contra h
  have hk : k % 2 = 1 := by omega
  have hp := kasami_power_reduce_period (m := 3) (p := 2) (by decide) k
  rw [hk, pow_one] at hp
  have hthree := Nat.modEq_zero_iff_dvd.mp
    (kasami_modEq_of_power (r := 0) hp (by decide))
  have hnmod := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
  have hrem : n % 2 = 0 := Nat.even_iff.mp hne
  norm_num [hrem] at hnmod
  have hd := Nat.dvd_gcd hthree (Nat.dvd_of_mod_eq_zero hnmod)
  rw [hu] at hd
  norm_num at hd

theorem kasami_linear_subfield {g n k : ℕ} (hg : 2 ≤ g) (hn : n ≠ 0)
    (hgn : g ∣ n) (hgk : g ∣ k) : 2 ^ g ≤ diffUnif n (kasamiExponent k) := by
  have hp := kasami_power_reduce_period (power_period g) k
  rw [Nat.mod_eq_zero_of_dvd hgk, pow_zero] at hp
  have hc := kasami_modEq_of_power (r := 1) hp (Nat.ModEq.refl 2)
  have hfour : 4 ≤ 2 ^ g := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hg
  have hr : kasamiExponent k % (2 ^ g - 1) = 1 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ g - 1)] using hc
  exact linear_subfield_obstruction (by omega) hn hgn (Nat.ne_of_gt (kasami_exponent_positive k)) hr

theorem kasami_gcd_two_of_admissible {n k : ℕ} (hn : n ≠ 0) (hne : Even n)
    (hu : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1)
    (hdu : diffUnif n (kasamiExponent k) = 4) : Nat.gcd n k = 2 := by
  have hk := even_kasami_index_of_unit hne hu
  have htwo := Nat.dvd_gcd (even_iff_two_dvd.mp hne) (even_iff_two_dvd.mp hk)
  have hgpos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (by omega)
  have hglo : 2 ≤ Nat.gcd n k := Nat.le_of_dvd hgpos htwo
  have hub := kasami_linear_subfield hglo hn (Nat.gcd_dvd_left n k) (Nat.gcd_dvd_right n k)
  rw [hdu] at hub
  by_contra hne2
  have hheight : 8 ≤ 2 ^ Nat.gcd n k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ Nat.gcd n k)
  omega

theorem kasami_thirteen_dvd_of_twelve_dvd {n k : ℕ} (hn : 12 ∣ n)
    (hg : Nat.gcd n k = 2) : 13 ∣ kasamiExponent k ∧ 13 ∣ 2 ^ n - 1 := by
  have htwo : 2 ∣ k := hg ▸ Nat.gcd_dvd_right n k
  have hfour : ¬ 4 ∣ k := by
    intro h
    have hh := Nat.dvd_gcd ((by decide : 4 ∣ 12).trans hn) h
    rw [hg] at hh
    norm_num at hh
  have hthree : ¬ 3 ∣ k := by
    intro h
    have hh := Nat.dvd_gcd ((by decide : 3 ∣ 12).trans hn) h
    rw [hg] at hh
    norm_num at hh
  have hk : k % 12 = 2 ∨ k % 12 = 10 := by omega
  have hp := kasami_power_reduce_period (m := 13) (p := 12) (by decide) k
  have hnper := kasami_power_reduce_period (m := 13) (p := 12) (by decide) n
  rw [Nat.mod_eq_zero_of_dvd hn, pow_zero] at hnper
  refine ⟨?_, hnper.symm.dvd'⟩
  apply Nat.modEq_zero_iff_dvd.mp
  rcases hk with hk | hk
  · rw [hk] at hp
    exact kasami_modEq_of_power hp (by decide)
  · rw [hk] at hp
    exact kasami_modEq_of_power hp (by decide)

theorem kasami_nonadmissible_of_twelve_dvd {n k : ℕ} (hn : n ≠ 0) (hd : 12 ∣ n)
    (hu : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1) :
    diffUnif n (kasamiExponent k) ≠ 4 := by
  intro hdu
  have hne := even_iff_two_dvd.mpr ((by decide : 2 ∣ 12).trans hd)
  have hg := kasami_gcd_two_of_admissible hn hne hu hdu
  obtain ⟨hx, hy⟩ := kasami_thirteen_dvd_of_twelve_dvd hd hg
  have hh := Nat.dvd_gcd hx hy
  rw [hu] at hh
  norm_num at hh


theorem kasami_eight_residue {n k : ℕ} (hn : 8 ∣ n) (hg : Nat.gcd n k = 2) :
    kasamiExponent k % 255 = 13 ∨ kasamiExponent k % 255 = 208 := by
  have htwo : 2 ∣ k := hg ▸ Nat.gcd_dvd_right n k
  have hfour : ¬ 4 ∣ k := by
    intro h
    have hh := Nat.dvd_gcd ((by decide : 4 ∣ 8).trans hn) h
    rw [hg] at hh
    norm_num at hh
  have hk : k % 8 = 2 ∨ k % 8 = 6 := by omega
  have hp := kasami_power_reduce_period (m := 255) (p := 8) (by decide) k
  rcases hk with hk | hk
  · rw [hk] at hp
    exact Or.inl (kasami_modEq_of_power (r := 13) hp (by decide))
  · rw [hk] at hp
    exact Or.inr (kasami_modEq_of_power (r := 208) hp (by decide))

theorem kasami_nonadmissible_of_eight_dvd_of_witness {n k : ℕ} (hn : n ≠ 0) (hd : 8 ∣ n)
    (hu : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1) (h8 : 6 ≤ diffUnif 8 13) :
    diffUnif n (kasamiExponent k) ≠ 4 := by
  intro hdu
  have hne := even_iff_two_dvd.mpr ((by decide : 2 ∣ 8).trans hd)
  have hg := kasami_gcd_two_of_admissible hn hne hu hdu
  have hr := kasami_eight_residue hd hg
  have hpos : kasamiExponent k % (2 ^ 8 - 1) ≠ 0 := by
    change kasamiExponent k % 255 ≠ 0
    omega
  have hs := diffUnif_subfield_mod_le (t := 8) (by decide) hn hd
    (kasamiExponent k) (Nat.ne_of_gt (kasami_exponent_positive k)) hpos
  change diffUnif 8 (kasamiExponent k % 255) ≤ diffUnif n (kasamiExponent k) at hs
  rw [hdu] at hs
  rcases hr with hr | hr
  · rw [hr] at hs
    omega
  · rw [hr] at hs
    change diffUnif 8 (2 ^ 4 * 13) ≤ 4 at hs
    rw [diffUnif_frobenius] at hs
    omega

end

section

open OMA.S_oeis_a401119

theorem kasami_nonadmissible_of_eight_dvd {n k : ℕ} (hn : n ≠ 0) (hd : 8 ∣ n)
    (hu : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1) :
    diffUnif n (kasamiExponent k) ≠ 4 :=
  kasami_nonadmissible_of_eight_dvd_of_witness hn hd hu six_le_diffUnif_eight_thirteen

end

end MathFleet.W23.A401119
