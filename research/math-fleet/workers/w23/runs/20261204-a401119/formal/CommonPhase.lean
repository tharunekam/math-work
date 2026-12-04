import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Orbit
import Mathlib

/-! Simultaneous inverse phases in two subfields. The common rotation is
constructed using the generalized Chinese remainder theorem on Frobenius
indices; no coprimality of the two field degrees is assumed. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem mersenne_power_modEq_iff {s i j : ℕ} (hs : 2≤s) :
    Nat.ModEq (2^s-1) (2^i) (2^j) ↔ Nat.ModEq s i j := by
  have hred (k : ℕ) : (2^k)%(2^s-1) = 2^(k%s) := by
    have he := power_index_remainder s 1 k
    simp only [mul_one] at he
    exact he.trans (Nat.mod_eq_of_lt (power_lt_modulus hs (Nat.mod_lt _ (by omega))))
  constructor
  · intro h
    change (2^i)%(2^s-1)=(2^j)%(2^s-1) at h
    rw [hred,hred] at h
    exact Nat.pow_right_injective (by decide : 2≤(2:ℕ)) h
  · intro h
    change (2^i)%(2^s-1)=(2^j)%(2^s-1)
    rw [hred,hred]
    exact congrArg (fun k:ℕ=>2^k) (show i%s=j%s from h)

theorem inverse_phase_unique {s i j d : ℕ} (hs : 2≤s) (hc : Nat.gcd (2^s-1) d=1)
    (hi : 2^s-1 ∣ 2^i*d+1) (hj : 2^s-1 ∣ 2^j*d+1) : Nat.ModEq s i j := by
  have hplus := hi.modEq_zero_nat.trans hj.modEq_zero_nat.symm
  have hmul := Nat.ModEq.add_right_cancel' 1 hplus
  exact (mersenne_power_modEq_iff hs).mp (Nat.ModEq.cancel_right_of_coprime hc hmul)

theorem inverse_phase_transport {s i j d : ℕ} (hs : 2≤s) (hij : Nat.ModEq s i j)
    (hj : 2^s-1 ∣ 2^j*d+1) : 2^s-1 ∣ 2^i*d+1 := by
  have hh := ((mersenne_power_modEq_iff hs).mpr hij).mul_right d
  exact Nat.modEq_zero_iff_dvd.mp ((hh.add_right 1).trans hj.modEq_zero_nat)

theorem common_inverse_phase_index {t u d i j : ℕ} (ht : 2≤t) (hu : 2≤u)
    (hc : Nat.gcd (2^(Nat.gcd t u)-1) d=1)
    (hi : 2^t-1 ∣ 2^i*d+1) (hj : 2^u-1 ∣ 2^j*d+1) :
    ∃ k < Nat.lcm t u, Nat.lcm (2^t-1) (2^u-1) ∣ 2^k*d+1 := by
  let g := Nat.gcd t u
  have hgpos : 0<g := Nat.gcd_pos_of_pos_left u (by omega)
  have hphase : Nat.ModEq g i j := by
    by_cases h1 : g=1
    · simp [h1,Nat.ModEq]
    · apply inverse_phase_unique (by omega : 2≤g) hc
      · exact (subfield_mersenne_dvd (Nat.gcd_dvd_left t u)).trans hi
      · exact (subfield_mersenne_dvd (Nat.gcd_dvd_right t u)).trans hj
  let k := Nat.chineseRemainder' (n:=t) (m:=u) hphase
  have hk : k.val < Nat.lcm t u := Nat.chineseRemainder'_lt_lcm hphase (by omega) (by omega)
  exact ⟨k.val, hk, Nat.lcm_dvd (inverse_phase_transport ht k.property.1 hi)
    (inverse_phase_transport hu k.property.2 hj)⟩

theorem common_inverse_phase_unique {t u d i j : ℕ} (ht : 2≤t) (hu : 2≤u)
    (hct : Nat.gcd (2^t-1) d=1) (hcu : Nat.gcd (2^u-1) d=1)
    (hi : Nat.lcm (2^t-1) (2^u-1) ∣ 2^i*d+1)
    (hj : Nat.lcm (2^t-1) (2^u-1) ∣ 2^j*d+1) : Nat.ModEq (Nat.lcm t u) i j := by
  exact Nat.mod_lcm (inverse_phase_unique ht hct
    ((Nat.dvd_lcm_left _ _).trans hi) ((Nat.dvd_lcm_left _ _).trans hj))
    (inverse_phase_unique hu hcu
    ((Nat.dvd_lcm_right _ _).trans hi) ((Nat.dvd_lcm_right _ _).trans hj))

theorem inverse_phase_from_orbit {t n d : ℕ} (htn : t∣n)
    (h : ∃ e∈orbit n d, ∃ v:ℕ, e+1=(2^t-1)*v) :
    ∃ i:ℕ, 2^t-1 ∣ 2^i*d+1 := by
  obtain ⟨e,he,v,hv⟩ := h
  obtain ⟨i,_,hh⟩ := Finset.mem_image.mp he
  have hre : Nat.ModEq (2^t-1) (2^i*d) e := by
    rw [← hh]
    exact Nat.ModEq.of_dvd (subfield_mersenne_dvd htn) (Nat.mod_modEq _ _).symm
  have hd : 2^t-1 ∣ e+1 := ⟨v,hv⟩
  exact ⟨i,Nat.modEq_zero_iff_dvd.mp ((hre.add_right 1).trans hd.modEq_zero_nat)⟩

theorem common_inverse_rotation_for_unique_subfields {t u n d : ℕ}
    (ht : 2≤t) (hu : 2≤u) (hn : 0<n) (het : Even t) (heu : Even u)
    (htn : t∣n) (hun : u∣n) (hat : a t=1) (hau : a u=1)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e∈orbit n d, Nat.lcm (2^t-1) (2^u-1) ∣ e+1 := by
  obtain ⟨i,hi⟩ := inverse_phase_from_orbit htn
    (unique_even_subfield_normal_form ht hn het htn hat hd)
  obtain ⟨j,hj⟩ := inverse_phase_from_orbit hun
    (unique_even_subfield_normal_form hu hn heu hun hau hd)
  have hc := (Finset.mem_filter.mp hd).2.1
  have hg : Nat.gcd (2^(Nat.gcd t u)-1) d=1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro x hx hy
    exact Nat.gcd_eq_one_iff.mp hc x hy (hx.trans (subfield_mersenne_dvd
      ((Nat.gcd_dvd_left t u).trans htn)))
  obtain ⟨k,hk,hp⟩ := common_inverse_phase_index ht hu hg hi hj
  let M := 2^n-1
  let e := (2^k*d)%M
  have hkn : k<n := hk.trans_le (Nat.le_of_dvd hn (Nat.lcm_dvd htn hun))
  have hem : e∈orbit n d := Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hkn,rfl⟩
  have hLM : Nat.lcm (2^t-1) (2^u-1) ∣ M := Nat.lcm_dvd
    (subfield_mersenne_dvd htn) (subfield_mersenne_dvd hun)
  have heq : Nat.ModEq (Nat.lcm (2^t-1) (2^u-1)) e (2^k*d) :=
    Nat.ModEq.of_dvd hLM (Nat.mod_modEq _ _)
  exact ⟨e,hem,Nat.modEq_zero_iff_dvd.mp ((heq.add_right 1).trans hp.modEq_zero_nat)⟩

theorem common_rotation_sixteen_twenty_four {n d : ℕ} (hn : 0<n) (h48 : 48∣n)
    (h16 : a 16=1) (h24 : a 24=1)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e∈orbit n d, 4311744255∣e+1 := by
  have h := common_inverse_rotation_for_unique_subfields (by decide : 2≤16)
    (by decide : 2≤24) hn (by decide) (by decide)
    ((by decide : 16∣48).trans h48) ((by decide : 24∣48).trans h48) h16 h24 hd
  rw [show Nat.lcm (2^16-1) (2^24-1)=4311744255 by decide] at h
  exact h

end MathFleet.W23.A401119
