import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.InverseOrbit
import FleetResearch.W23.A401119.Inverse
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem self_inverse_orbit_iff_square_power {n d : ℕ} (hn : 2≤n) (hd : d<2^n-1)
    (hc : Nat.gcd d (2^n-1)=1) :
    orbit n d = orbit n (mersenneInverse n d) ↔
      ∃ t<n, Nat.ModEq (2^n-1) (d*d) (2^t) := by
  let e := mersenneInverse n d
  have hi : Nat.ModEq (2^n-1) (d*e) 1 := mersenne_inverse_spec hc
  constructor
  · intro he
    have hs : d ∈ orbit n d := by
      apply Finset.mem_image.mpr
      refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
      simp only [pow_zero,one_mul,Nat.mod_eq_of_lt hd]
    rw [he] at hs
    obtain ⟨t,ht,htd⟩ := Finset.mem_image.mp hs
    have hshift : Nat.ModEq (2^n-1) (2^t*e) d := by
      change (2^t*e)%(2^n-1) = d%(2^n-1)
      rw [Nat.mod_eq_of_lt hd]
      exact htd
    have hh := hshift.symm.mul_left d
    rw [show d*(2^t*e)=2^t*(d*e) by ring] at hh
    have hmul := hi.mul_left (2^t)
    exact ⟨t, Finset.mem_range.mp ht, hh.trans (by simpa only [mul_one] using hmul)⟩
  · rintro ⟨t,ht,hs⟩
    have hh := hs.mul_right e
    rw [show d*d*e = d*(d*e) by ring] at hh
    have hmul := hi.mul_left d
    have hdmod : Nat.ModEq (2^n-1) (d*(d*e)) d := by simpa only [mul_one] using hmul
    have heq := hh.symm.trans hdmod
    change (2^t*e)%(2^n-1) = d%(2^n-1) at heq
    rw [Nat.mod_eq_of_lt hd] at heq
    exact orbit_eq_of_mem (by omega) (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, heq⟩)

theorem self_inverse_shift_even {n d t : ℕ} (he : Even n)
    (h : Nat.ModEq (2^n-1) (d*d) (2^t)) : Even t := by
  rcases Nat.even_or_odd t with ht | ht
  · exact ht
  · have h3 := Nat.ModEq.of_dvd (three_dvd_mersenne_of_even he) h
    have hplus : 3 ∣ 2^t + 1 := by
      simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow 2 1
    have hpow : 2^t % 3 = 2 := by omega
    change (d*d)%3=2^t%3 at h3
    rw [Nat.mul_mod,hpow] at h3
    have hr := Nat.mod_lt d (by decide : 0 < 3)
    rcases (by omega : d%3 = 0 ∨ d%3 = 1 ∨ d%3 = 2) with hr' | hr' | hr' <;>
      rw [hr'] at h3 <;> norm_num at h3

theorem self_inverse_orbit_has_square_one {n d : ℕ} (hn : 2≤n) (he : Even n)
    (hd : d<2^n-1) (hc : Nat.gcd d (2^n-1)=1)
    (hself : orbit n d = orbit n (mersenneInverse n d)) :
    ∃ c ∈ orbit n d, Nat.ModEq (2^n-1) (c*c) 1 := by
  obtain ⟨t,ht,htp⟩ := (self_inverse_orbit_iff_square_power hn hd hc).mp hself
  obtain ⟨j,hj⟩ := self_inverse_shift_even he htp
  let k := (n-j)%n
  let c := (2^k*d)%(2^n-1)
  have hk : k<n := Nat.mod_lt _ (by omega)
  have hmem : c ∈ orbit n d := Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
  have hshift : Nat.ModEq (2^n-1) c (2^(n-j)*d) := by
    change ((2^k*d)%(2^n-1))%(2^n-1) = (2^(n-j)*d)%(2^n-1)
    rw [Nat.mod_mod]
    exact (power_index_remainder n d (n-j)).symm
  have hh := hshift.mul hshift
  rw [show (2^(n-j)*d)*(2^(n-j)*d) = (2^(n-j)*2^(n-j))*(d*d) by ring] at hh
  have hm := htp.mul_left (2^(n-j)*2^(n-j))
  have ht2 : (2^(n-j)*2^(n-j))*2^t = 2^n*2^n := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [ht2] at hm
  have hfinal : Nat.ModEq (2^n-1) (2^n*2^n) 1 := by
    simpa only [one_mul] using (power_period n).mul (power_period n)
  exact ⟨c,hmem,hh.trans (hm.trans hfinal)⟩

theorem square_one_member_self_inverse_orbit {n d c : ℕ} (hn : 2≤n)
    (hc : Nat.gcd d (2^n-1)=1) (hm : c ∈ orbit n d) (hs : Nat.ModEq (2^n-1) (c*c) 1) :
    orbit n d = orbit n (mersenneInverse n d) := by
  have hlt := mersenne_orbit_member_lt hn hm
  have hinv : mersenneInverse n c = c := mersenne_inverse_eq_of_modEq hlt hs
  have hmem := mersenne_inverse_mem_of_mem hn hc hm
  rw [hinv] at hmem
  exact (orbit_eq_of_mem (by omega) hm).symm.trans (orbit_eq_of_mem (by omega) hmem)

end MathFleet.W23.A401119
