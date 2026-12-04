import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.CircleAgreement
import FleetResearch.W23.A401119.CircleSubfield
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem norm_power_gcd_square_lower {m j : ℕ} (hm : 0 < m) (i : ℕ) :
    Nat.gcd i (2^m-1) ^ 2 < diffUnif (2*m) ((2^m+1)*i+2^j) := by
  let g := Nat.gcd i (2^m-1)
  have hm1 : 1 < 2^m := Nat.one_lt_pow hm.ne' (by decide)
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgi : g ∣ i := Nat.gcd_dvd_left _ _
  have hgq : g ∣ 2^m-1 := Nat.gcd_dvd_right _ _
  have hDi : g*(2^m+1) ∣ (2^m+1)*i := by
    rw [Nat.mul_comm (2^m+1) i]
    exact Nat.mul_dvd_mul_right _ hgi
  have hmod : Nat.ModEq (g*(2^m+1)) ((2^m+1)*i+2^j) (2^j) := by
    have he := (Nat.modEq_zero_iff_dvd.mpr hDi).add_right (2^j)
    simpa only [zero_add] using he
  simpa only [pow_two] using circle_agreement_square_bound_of_congruence hm
    (by positivity : (2^m+1)*i+2^j≠0) hpos hgq hmod

theorem norm_power_four_forces_parameter_unit {m j i : ℕ} (hm : 0 < m)
    (hdu : diffUnif (2*m) ((2^m+1)*i+2^j) ≤ 4) :
    Nat.Coprime i (2^m-1) := by
  have h := (norm_power_gcd_square_lower (j:=j) hm i).trans_le hdu
  have hp : 0 < Nat.gcd i (2^m-1) := Nat.gcd_pos_of_pos_right _
    (by have hh := Nat.one_lt_pow hm.ne' (by decide : 1<2); omega)
  by_contra hne
  have h2 : 2 ≤ Nat.gcd i (2^m-1) := by
    change Nat.gcd i (2^m-1)≠1 at hne
    omega
  have hc := Nat.mul_le_mul h2 h2
  rw [pow_two] at h
  omega

theorem norm_power_gcd_lower_in_multiples {n m j : ℕ} (hn : 0<n) (hm : 0 < m)
    (hdiv : 2*m ∣ n) (i : ℕ) :
    Nat.gcd i (2^m-1)^2 < diffUnif n ((2^m+1)*i+2^j) :=
  (norm_power_gcd_square_lower (j:=j) hm i).trans_le
    (diffUnif_subfield_le (by positivity) hn.ne' hdiv _)

end MathFleet.W23.A401119
