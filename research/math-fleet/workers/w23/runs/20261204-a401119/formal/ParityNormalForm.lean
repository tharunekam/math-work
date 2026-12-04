import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.InverseOrbit
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem parity_double_modulus (m : ℕ) :
    2^(2*m)-1 = (2^m-1)*(2^m+1) := by
  have hq : 0 < (2:ℕ)^m := by positivity
  have ha : 2^m-1+1 = 2^m := by omega
  have hh : (2^m-1)*(2^m+1)+1 = 2^m*2^m := by
    calc
      _ = (2^m-1+1)*(2^m-1+1) := by
        rw [show 2^m+1=(2^m-1)+2 by omega]
        ring
      _ = _ := by rw [ha]
  rw [show 2*m=m+m by omega, pow_add]
  omega

theorem parity_factors_coprime {m : ℕ} (hm : 0<m) :
    Nat.Coprime (2^m-1) (2^m+1) := by
  have hq : 0 < (2:ℕ)^m := by positivity
  rw [show 2^m+1=(2^m-1)+2 by omega, Nat.coprime_self_add_right]
  exact (two_coprime_mersenne hm).symm

theorem parity_power_index_dvd {m k : ℕ} (hm : 2≤m)
    (h : Nat.ModEq (2^m-1) (2^k) 1) : m ∣ k := by
  have ht : k%m<m := Nat.mod_lt _ (by omega)
  have hl : 1<2^m-1 := mersenne_one_lt hm
  have hrem : 2^(k%m)%(2^m-1) = 1 := by
    calc
      _ = 2^k%(2^m-1) := by simpa only [mul_one] using (power_index_remainder m 1 k).symm
      _ = 1 := h.trans (Nat.mod_eq_of_lt hl)
  have he : 2^(k%m) = (2:ℕ)^0 :=
    (Nat.mod_eq_of_lt (power_lt_modulus hm ht)).symm.trans hrem
  exact Nat.dvd_of_mod_eq_zero (Nat.pow_right_injective (by decide : 2≤(2:ℕ)) he)

theorem parity_minus_one_dvd {m d : ℕ} (hm : 2≤m) (hnorm : d%(2^m-1)=2^m-2) :
    2^m-1 ∣ d+1 := by
  have hq : 4≤(2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hnorm, Nat.mod_eq_of_lt (by omega : 1<2^m-1),
    show 2^m-2+1=2^m-1 by omega, Nat.mod_self]

theorem parity_normalized_square_one {m d : ℕ} (hm : 2≤m) (hnorm : d%(2^m-1)=2^m-2) :
    Nat.ModEq (2^m-1) (d*d) 1 := by
  have hd := (parity_minus_one_dvd hm hnorm).modEq_zero_nat
  have hz : (d : ZMod (2^m-1)) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
  have hdneg : (d : ZMod (2^m-1)) = -1 := by linear_combination hz
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [hdneg]

theorem parity_self_orbit_square_power {n d : ℕ} (hn : 0<n) (hd : Nat.gcd d (2^n-1)=1)
    (hs : orbit n d = orbit n (mersenneInverse n d)) :
    ∃ k<n, Nat.ModEq (2^n-1) (d*d) (2^k) := by
  have hself : d%(2^n-1) ∈ orbit n d := by
    apply Finset.mem_image.mpr
    exact ⟨0, Finset.mem_range.mpr hn, by simp⟩
  rw [hs] at hself
  obtain ⟨k,hk,hh⟩ := Finset.mem_image.mp hself
  have hv : Nat.ModEq (2^n-1) (2^k*mersenneInverse n d) d := hh
  have hp := hv.symm.mul_right d
  rw [show 2^k*mersenneInverse n d*d = 2^k*(d*mersenneInverse n d) by ring] at hp
  exact ⟨k, Finset.mem_range.mp hk, hp.trans (by
    simpa only [mul_one] using (mersenne_inverse_spec hd).mul_left (2^k))⟩

theorem parity_normalized_self_square {m d : ℕ} (hm : 2≤m)
    (hnorm : d%(2^m-1)=2^m-2) (hd : Nat.gcd d (2^(2*m)-1)=1)
    (hs : orbit (2*m) d = orbit (2*m) (mersenneInverse (2*m) d)) :
    Nat.ModEq (2^(2*m)-1) (d^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (d^2) (2^m) := by
  obtain ⟨k,hk,hp⟩ := parity_self_orbit_square_power (by omega : 0<2*m) hd hs
  have hdiv : 2^m-1 ∣ 2^(2*m)-1 := by
    rw [parity_double_modulus]
    exact dvd_mul_right _ _
  have hsmall := (hp.of_dvd hdiv).symm.trans (parity_normalized_square_one hm hnorm)
  have hkm := parity_power_index_dvd hm hsmall
  obtain ⟨u,hu⟩ := hkm
  have hu2 : u<2 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left m h
    rw [← hu] at hle
    omega
  rcases (show u=0 ∨ u=1 by omega) with h | h
  · left
    simpa only [pow_two, hu, h, mul_zero, pow_zero] using hp
  · right
    simpa only [pow_two, hu, h, mul_one] using hp

theorem parity_normalized_square_slope {m d : ℕ} (hm : 2≤m)
    (hnorm : d%(2^m-1)=2^m-2) (hd : Nat.gcd d (2^(2*m)-1)=1)
    (hs : orbit (2*m) d = orbit (2*m) (mersenneInverse (2*m) d)) :
    d^2%(2^m+1)=1 ∨ d^2%(2^m+1)=2^m := by
  have hdiv : 2^m+1 ∣ 2^(2*m)-1 := by
    rw [parity_double_modulus]
    exact dvd_mul_left _ _
  have hq : 0 < (2:ℕ)^m := by positivity
  rcases parity_normalized_self_square hm hnorm hd hs with h | h
  · exact Or.inl ((h.of_dvd hdiv).trans (Nat.mod_eq_of_lt (by omega)))
  · exact Or.inr ((h.of_dvd hdiv).trans (Nat.mod_eq_of_lt (by omega)))

theorem parity_self_orbit_invariant {n d e : ℕ} (hn : 2≤n) (hd : Nat.gcd d (2^n-1)=1)
    (hs : orbit n d = orbit n (mersenneInverse n d)) (he : e ∈ orbit n d) :
    orbit n e = orbit n (mersenneInverse n e) := by
  have hi := mersenne_inverse_mem_of_mem hn hd he
  exact ((orbit_eq_of_mem (by omega) he).trans hs).trans (orbit_eq_of_mem (by omega) hi).symm

theorem parity_normalized_member {m d : ℕ} (hm : 2≤m)
    (hproj : orbit m (d%(2^m-1)) = orbit m (2^m-2)) :
    ∃ e ∈ orbit (2*m) d, e%(2^m-1)=2^m-2 := by
  have hq : 4≤(2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  have him : 2^m-2 ∈ orbit m (d%(2^m-1)) := by
    rw [hproj]
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt (by omega : 2^m-2<2^m-1)]
  obtain ⟨k,hk,hr⟩ := Finset.mem_image.mp him
  have hdiv : 2^m-1 ∣ 2^(2*m)-1 := by
    rw [parity_double_modulus]
    exact dvd_mul_right _ _
  refine ⟨(2^k*d)%(2^(2*m)-1), Finset.mem_image.mpr
    ⟨k, Finset.mem_range.mpr (by have h := Finset.mem_range.mp hk; omega), rfl⟩, ?_⟩
  rw [Nat.mod_mod_of_dvd _ hdiv]
  simpa only [Nat.mul_mod, Nat.mod_mod] using hr

theorem parity_inverse_projection_normalized_square {m d : ℕ} (hm : 2≤m)
    (hd : Nat.gcd d (2^(2*m)-1)=1)
    (hproj : orbit m (d%(2^m-1))=orbit m (2^m-2))
    (hs : orbit (2*m) d=orbit (2*m) (mersenneInverse (2*m) d)) :
    ∃ e∈orbit (2*m) d, e%(2^m-1)=2^m-2 ∧
      (Nat.ModEq (2^(2*m)-1) (e^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (e^2) (2^m)) := by
  obtain ⟨e,he,hn⟩ := parity_normalized_member hm hproj
  exact ⟨e, he, hn, parity_normalized_self_square hm hn
    (orbit_member_coprime (by omega) hd he) (parity_self_orbit_invariant (by omega) hd hs he)⟩

theorem parity_normalized_sign_orbit {m d : ℕ} (hm : 2≤m)
    (hdlt : d < 2^(2*m)-1) (hnorm : d%(2^m-1)=2^m-2)
    (hsign : d%(2^m+1)=1 ∨ d%(2^m+1)=2^m) :
    orbit (2*m) d = orbit (2*m) (2^(2*m)-2) := by
  let q := 2^m
  let M := 2^(2*m)-1
  let E := 2^(2*m)-2
  have hq : 4 ≤ q := Nat.pow_le_pow_right (by decide : 0<2) hm
  have hmpos : 1<M := mersenne_one_lt (by omega)
  have he : E+1=M := by dsimp only [E,M]; omega
  have hlow : q-1∣d+1 := parity_minus_one_dvd hm hnorm
  have hcop : Nat.Coprime (q-1) (q+1) := parity_factors_coprime (by omega)
  have hM : M=(q-1)*(q+1) := parity_double_modulus m
  change d<M at hdlt
  change d%(q+1)=1 ∨ d%(q+1)=q at hsign
  rcases hsign with hplus | hminus
  · have hlowq : q-1∣d+q :=
      Nat.modEq_zero_iff_dvd.mp (((power_period m).add_left d).trans hlow.modEq_zero_nat)
    have hhigh : q+1∣d+q := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hplus, Nat.mod_eq_of_lt (by omega : q<q+1),
        show 1+q=q+1 by omega, Nat.mod_self]
    have hall : M∣d+q := by
      rw [hM]
      exact hcop.mul_dvd_of_dvd_of_dvd hlowq hhigh
    have hi : M∣q*E+q := by
      rw [show q*E+q=q*M by rw [← he]; ring]
      exact dvd_mul_left _ _
    have hmod : Nat.ModEq M (q*E) d :=
      Nat.ModEq.add_right_cancel' q (hi.modEq_zero_nat.trans hall.modEq_zero_nat.symm)
    apply orbit_eq_of_mem (by omega : 0<2*m)
    apply Finset.mem_image.mpr
    refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
    exact hmod.trans (Nat.mod_eq_of_lt hdlt)
  · have hhigh : q+1∣d+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hminus, Nat.mod_eq_of_lt (by omega : 1<q+1), Nat.mod_self]
    have hall : M∣d+1 := by
      rw [hM]
      exact hcop.mul_dvd_of_dvd_of_dvd hlow hhigh
    have hle : M≤d+1 := Nat.le_of_dvd (by omega) hall
    have hde : d=E := by omega
    rw [hde]

end MathFleet.W23.A401119
