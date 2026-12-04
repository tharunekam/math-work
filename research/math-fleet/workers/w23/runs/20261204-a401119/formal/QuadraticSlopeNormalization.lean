import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Orbit
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def quadraticSlopeExponent (q t : ℕ) : ℕ := (q-1)*t-1

theorem quadratic_slope_bounds {q t : ℕ} (hq : 4 ≤ q) (ht : 0<t) (hmax : t ≤ q+1) :
    0 < quadraticSlopeExponent q t ∧ quadraticSlopeExponent q t < q*q-1 := by
  have h1 : q-1 ≤ (q-1)*t := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (q-1) ht
  have h2 := Nat.mul_le_mul_left (q-1) hmax
  have hq1 : q-1+1=q := by omega
  have hbase : (q-1)*(q+1)+1=q*q := by nlinarith [congrArg (fun z : ℕ => z*q) hq1]
  unfold quadraticSlopeExponent
  omega

theorem quadratic_slopes_conjugate {q t : ℕ} (hq : 4 ≤ q) (ht : 0<t) (hmax : t<q) :
    (q*quadraticSlopeExponent q t)%(q*q-1) = quadraticSlopeExponent q (q-t) := by
  have hu : 0<q-t := by omega
  have hE := quadratic_slope_bounds hq ht (by omega : t≤q+1)
  have hF := quadratic_slope_bounds hq hu (by omega : q-t≤q+1)
  have h1 : q-1+1=q := by omega
  have h2 : t-1+1=t := by omega
  have h3 : q-t+t=q := by omega
  have h4 : q*q-1+1=q*q := by have := Nat.mul_le_mul_left q hq; nlinarith
  have h5 : quadraticSlopeExponent q t + 1 = (q-1)*t := by
    unfold quadraticSlopeExponent at hE ⊢
    omega
  have h6 : quadraticSlopeExponent q (q-t) + 1 = (q-1)*(q-t) := by
    unfold quadraticSlopeExponent at hF ⊢
    omega
  have key : q*quadraticSlopeExponent q t =
      (t-1)*(q*q-1) + quadraticSlopeExponent q (q-t) := by
    nlinarith [congrArg (fun z : ℕ => q*z) h5,
      congrArg (fun z : ℕ => (q-1)*z) h3,
      congrArg (fun z : ℕ => (t-1)*z) h4,
      congrArg (fun z : ℕ => q*q*z) h2,
      congrArg (fun z : ℕ => q*t*z) h1,
      congrArg (fun z : ℕ => q*z) h1]
  rw [key,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hF.2]

theorem quadratic_slope_small_not_inverse {m t : ℕ} (hm : 2 ≤ m) (ht : 0<t)
    (hs : 2*t ≤ 2^m) :
    quadraticSlopeExponent (2^m) t ∉ orbit (2*m) (2^(2*m)-2) := by
  intro h
  have hlo := inverse_orbit_member_lower (by omega : 2≤2*m) h
  let q := 2^m
  have hq : 4≤q := Nat.pow_le_pow_right (by decide : 0<2) hm
  have hq1 : q-1+1=q := by omega
  have hE := quadratic_slope_bounds hq ht (by change t≤2^m+1; omega)
  have hE1 : quadraticSlopeExponent q t + 1 = (q-1)*t := by
    unfold quadraticSlopeExponent at hE ⊢
    omega
  have hhalf : 2^(2*m-1)*2 = q*q := by
    dsimp [q]
    rw [←pow_succ, Nat.sub_add_cancel (by omega : 1≤2*m), two_mul, pow_add]
  have hmul := Nat.mul_le_mul_left (q-1) hs
  change 2^(2*m-1)-1 ≤ quadraticSlopeExponent q t at hlo
  have hpos : 0 < 2^(2*m-1) := by positivity
  change 2*t ≤ q at hs
  change (q-1)*(2*t) ≤ (q-1)*q at hmul
  nlinarith [congrArg (fun z : ℕ => z*q) hq1]

theorem normalized_small_slope_exclusion_of_one {m t : ℕ} (hm : 2≤m) (ht : 0<t)
    (hs : 2*t ≤ 2^m) (hone : a (2*m)=1)
    (hc : Nat.gcd (quadraticSlopeExponent (2^m) t) (2^(2*m)-1)=1) :
    4 < diffUnif (2*m) (quadraticSlopeExponent (2^m) t) := by
  let d := quadraticSlopeExponent (2^m) t
  have hm2 : 2≤2*m := by omega
  have heven : Even (2*m) := ⟨m,by omega⟩
  have hnt : 2^(2*m)=2^m*2^m := by rw [two_mul,pow_add]
  have hq : 4≤2^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  have hb := quadratic_slope_bounds hq ht (by omega : t≤2^m+1)
  have hr : d∈Finset.Icc 1 (2^(2*m)-2) := by
    apply Finset.mem_Icc.mpr
    dsimp [d]
    rw [hnt]
    omega
  by_contra! hle
  have hf := (diffUnif_four_iff_le_four_of_coprime_even (by omega : 0<2*m)
    heven (Nat.ne_of_gt hb.1) hc).mpr hle
  have hd : d ∈ (Finset.Icc 1 (2^(2*m)-2)).filter
      (fun j => Nat.gcd j (2^(2*m)-1)=1 ∧ diffUnif (2*m) j=4) :=
    Finset.mem_filter.mpr ⟨hr,hc,hf⟩
  have hor := unique_subfield_forces_inverse_orbit hm2 (by omega) heven (dvd_refl _) hone hd
  rw [orbit_mod_base] at hor
  have hself := self_mem_orbit (n:=2*m) (by omega) (d:=d)
    (show d<2^(2*m)-1 by dsimp [d]; rw [hnt]; exact hb.2)
  rw [hor] at hself
  exact quadratic_slope_small_not_inverse hm ht hs hself

end MathFleet.W23.A401119
