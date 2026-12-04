import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.AgreementSieve
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem circle_divisor_coprime {q g : ℕ} (hq : 0 < q) (hq2 : 2 ∣ q) (hg : g ∣ q-1) :
    Nat.Coprime g (q+1) := by
  apply Nat.gcd_eq_one_iff.mpr
  intro a ha hb
  have hm := ha.trans hg
  have htwo : a ∣ 2 := by
    have h := Nat.dvd_sub hb hm
    rwa [show q+1-(q-1)=2 by omega] at h
  have hq' : a ∣ q := htwo.trans hq2
  have h1 := Nat.dvd_sub hq' hm
  rw [show q-(q-1)=1 by omega] at h1
  exact Nat.eq_one_of_dvd_one h1

theorem circle_frobenius_agreement {m d j t g : ℕ} (hm : 0 < m)
    (hbase : d+1=(2^m-1)*t)
    (hslope : Nat.ModEq (2^m+1) (2*t+1) (2^j))
    (hgq : g ∣ 2^m-1) (hgj : g ∣ 2^j+1) :
    Nat.ModEq (g*(2^m+1)) d (2^(m+j)) := by
  let q := 2^m
  have hq : 0 < q := by dsimp [q]; positivity
  have hpar : 2 ∣ q := by
    refine ⟨2^(m-1),?_⟩
    dsimp [q]
    rw [Nat.mul_comm,←pow_succ,Nat.sub_add_cancel hm]
  have cop := circle_divisor_coprime hq hpar hgq
  rw [pow_add]
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  constructor
  · have h0 : Nat.ModEq g (d+1) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (by rw [hbase]; exact dvd_mul_of_dvd_left hgq t)
    have h1 : Nat.ModEq g (2^j+1) 0 := Nat.modEq_zero_iff_dvd.mpr hgj
    have h2 : Nat.ModEq g d (2^j) :=
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (h0.trans h1.symm)
    have hqm : Nat.ModEq g q 1 := by
      have h := Nat.modEq_zero_iff_dvd.mpr hgq
      change Nat.ModEq g (q-1) 0 at h
      have h' := h.add_right 1
      simpa only [Nat.sub_add_cancel hq,zero_add] using h'
    have hmul := hqm.mul_right (2^j)
    exact h2.trans (by simpa only [one_mul] using hmul.symm)
  · have hpoly : d+(2*t+1)=(q+1)*t := by
      change d+1=(q-1)*t at hbase
      have hq1 : q-1+1=q := by omega
      nlinarith [congrArg (fun z : ℕ => z*t) hq1]
    have h0 : Nat.ModEq (q+1) (d+(2*t+1)) 0 :=
      Nat.modEq_zero_iff_dvd.mpr ⟨t,hpoly⟩
    have h1 : Nat.ModEq (q+1) (d+2^j) 0 := ((hslope.add_left d).symm).trans h0
    have h2 : Nat.ModEq (q+1) (q*2^j+2^j) 0 :=
      Nat.modEq_zero_iff_dvd.mpr ⟨2^j,by ring⟩
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (h1.trans h2.symm)

theorem circle_agreement_square_bound_of_congruence {m d i g : ℕ} (hm : 0 < m) (hd : d≠0)
    (hg : 0 < g) (hgq : g ∣ 2^m-1) (hcong : Nat.ModEq (g*(2^m+1)) d (2^i)) :
    g*g < diffUnif (2*m) d := by
  let q := 2^m
  have hq : 0 < q := by dsimp [q]; positivity
  have hprod : 2^(2*m)-1=(q-1)*(q+1) := by
    have hq1 : q-1+1=q := by omega
    have hsq : 2^(2*m)=q*q := by dsimp [q]; rw [two_mul,pow_add]
    have hq2 : 1≤q*q := Nat.mul_pos hq hq
    rw [hsq]
    have hn : q*q-1+1=q*q := by omega
    nlinarith [congrArg (fun z : ℕ => z*q) hq1]
  have hdiv : g*(q+1) ∣ 2^(2*m)-1 := by
    rw [hprod]
    obtain ⟨v,hv⟩ := hgq
    refine ⟨v,?_⟩
    change q-1=g*v at hv
    rw [hv]
    ac_rfl
  have hab := frobenius_agreement_divisor_sieve (by omega : 0<2*m) hd i hdiv hcong
  by_contra! hsmall
  have hupper := hab.trans (Nat.mul_le_mul_left (2^(2*m)-1) hsmall)
  have hsq : 2^(2*m)=q*q := by dsimp [q]; rw [two_mul,pow_add]
  rw [hsq] at hupper
  have hstep : g*q < g*(q+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have hlarge : (q*q-1)*(g*g) < (g*(q+1)+1)*(g*(q+1)) := by
    calc
      (q*q-1)*(g*g) ≤ (q*q)*(g*g) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = (g*q)*(g*q) := by ring
      _ < (g*(q+1)+1)*(g*q) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hg hq)
      _ ≤ (g*(q+1)+1)*(g*(q+1)) := Nat.mul_le_mul_left _ hstep.le
  exact (Nat.not_lt_of_ge hupper) hlarge

theorem circle_agreement_square_bound {m d j t g : ℕ} (hm : 0 < m) (hd : d≠0)
    (hg : 0 < g) (hbase : d+1=(2^m-1)*t)
    (hslope : Nat.ModEq (2^m+1) (2*t+1) (2^j))
    (hgq : g ∣ 2^m-1) (hgj : g ∣ 2^j+1) :
    g*g < diffUnif (2*m) d :=
  circle_agreement_square_bound_of_congruence hm hd hg hgq
    (circle_frobenius_agreement hm hbase hslope hgq hgj)

theorem circle_agreement_square_bound_of_residue {m d i g : ℕ} (hm : 0 < m) (hd : d≠0)
    (hg : 0 < g) (hbase : 2^m-1 ∣ d+1) (hcircle : Nat.ModEq (2^m+1) d (2^i))
    (hgq : g ∣ 2^m-1) (hgi : g ∣ 2^i+1) :
    g*g < diffUnif (2*m) d := by
  have hpar : 2 ∣ 2^m := by
    refine ⟨2^(m-1),?_⟩
    rw [Nat.mul_comm,←pow_succ,Nat.sub_add_cancel hm]
  have hcop := circle_divisor_coprime (by positivity : 0<2^m) hpar hgq
  have ha : Nat.ModEq g d (2^i) := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    ((Nat.modEq_zero_iff_dvd.mpr (hgq.trans hbase)).trans
      (Nat.modEq_zero_iff_dvd.mpr hgi).symm)
  exact circle_agreement_square_bound_of_congruence hm hd hg hgq
    ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨ha,hcircle⟩)

theorem dyadic_circle_frobenius_sieve {s d j : ℕ} (hd : d≠0) (hj : 0 < j) (hjm : j < 2^s)
    (hbase : 2^(2^s)-1 ∣ d+1)
    (hcircle : Nat.ModEq (2^(2^s)+1) d (2^j)) :
    4 < diffUnif (2*(2^s)) d := by
  obtain ⟨g,hg,hgj,hgq⟩ := root_divisor_for_power_of_two_dimension s j 2 (by decide) hj hjm
  have h := circle_agreement_square_bound_of_residue (m:=2^s) (by positivity) hd
    (by omega : 0 < g) hbase hcircle hgq hgj
  have h4 : 4 ≤ g*g := by
    exact Nat.mul_le_mul (show 2 ≤ g by omega) (show 2 ≤ g by omega)
  exact h4.trans_lt h

theorem dyadic_nontrivial_power_slope_excluded {s d j t : ℕ}
    (hd : d ≠ 0) (hj : 0 < j) (hjm : j < 2^s)
    (hbase : d+1=(2^(2^s)-1)*t)
    (hslope : Nat.ModEq (2^(2^s)+1) (2*t+1) (2^j)) :
    4 < diffUnif (2*(2^s)) d := by
  obtain ⟨g,hg,hgj,hgq⟩ := root_divisor_for_power_of_two_dimension s j 2 (by decide) hj hjm
  have h := circle_agreement_square_bound (m:=2^s) (by positivity) hd (by omega : 0 < g)
    hbase hslope hgq hgj
  have h4 : 4≤g*g := by
    simpa using Nat.mul_le_mul (show 2≤g by omega) (show 2≤g by omega)
  exact h4.trans_lt h

end MathFleet.W23.A401119
