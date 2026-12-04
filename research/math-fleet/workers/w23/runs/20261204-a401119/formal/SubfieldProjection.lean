import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.EvenFloor
import FleetResearch.W23.A401119.Orbit
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119
open Classical

theorem subfield_mersenne_dvd {t n : ℕ} (h : t ∣ n) : 2^t-1 ∣ 2^n-1 := by
  apply Nat.gcd_eq_left_iff_dvd.mp
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left_iff_dvd.mpr h]

theorem subfield_unit_residue {t n d : ℕ} (ht : 2 ≤ t) (hdiv : t ∣ n)
    (hc : Nat.gcd d (2^n-1)=1) :
    d%(2^t-1) ∈ Finset.Icc 1 (2^t-2) ∧ Nat.gcd (d%(2^t-1)) (2^t-1)=1 := by
  have hu : Nat.gcd d (2^t-1) = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a ha hb
    exact Nat.gcd_eq_one_iff.mp hc a ha (hb.trans (subfield_mersenne_dvd hdiv))
  have hr : Nat.gcd (d%(2^t-1)) (2^t-1)=1 := (Nat.mod_modEq d (2^t-1)).gcd_eq.trans hu
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hp : d%(2^t-1) ≠ 0 := by
    intro h
    rw [h, Nat.gcd_zero_left] at hr
    omega
  have hlt := Nat.mod_lt d (by omega : 0 < 2^t-1)
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,hr⟩

theorem even_subfield_preserves_four {t n d : ℕ} (ht : 2 ≤ t) (hn : 0<n) (he : Even t)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hc : Nat.gcd d (2^n-1)=1) (hdu : diffUnif n d=4) :
    diffUnif t (d%(2^t-1))=4 := by
  obtain ⟨hr,hu⟩ := subfield_unit_residue ht hdiv hc
  have hp := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  apply (diffUnif_four_iff_le_four_of_coprime_even (by omega : 0<t) he hp hu).mpr
  exact (diffUnif_subfield_mod_le (by omega : t ≠ 0) (by omega : n ≠ 0) hdiv d hd hp).trans hdu.le

theorem even_subfield_admissible_residue {t n d : ℕ} (ht : 2 ≤ t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%(2^t-1) ∈ (Finset.Icc 1 (2^t-2)).filter
      (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4) := by
  obtain ⟨hI,hc,hu⟩ := Finset.mem_filter.mp hd
  obtain ⟨hr,hcop⟩ := subfield_unit_residue ht hdiv hc
  exact Finset.mem_filter.mpr ⟨hr,hcop,even_subfield_preserves_four ht hn he hdiv
    (Nat.ne_of_gt (Finset.mem_Icc.mp hI).1) hc hu⟩

theorem frobenius_orbit_restrict {n t : ℕ} (hn : 0<n) (ht : 0<t) (hdiv : t ∣ n) (d : ℕ) :
    (orbit n d).image (fun x => x%(2^t-1)) = orbit t (d%(2^t-1)) := by
  rw [orbit_mod_base]
  have hm := subfield_mersenne_dvd hdiv
  have hle := Nat.le_of_dvd hn hdiv
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨v,hv,rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k,_,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨k%t,Finset.mem_range.mpr (Nat.mod_lt _ ht),?_⟩
    rw [Nat.mod_mod_of_dvd _ hm]
    exact (power_index_remainder t d k).symm
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨k,hk,rfl⟩
    exact Finset.mem_image.mpr ⟨(2^k*d)%(2^n-1),
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hle),rfl⟩,
      Nat.mod_mod_of_dvd _ hm⟩

theorem even_subfield_admissible_orbit {t n : ℕ} (ht : 2≤t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n) (u : Finset ℕ)
    (hu : u ∈ ((Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧
      diffUnif n j=4)).image (orbit n)) :
    u.image (fun x => x%(2^t-1)) ∈ ((Finset.Icc 1 (2^t-2)).filter
      (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4)).image (orbit t) := by
  rcases Finset.mem_image.mp hu with ⟨d,hd,rfl⟩
  exact Finset.mem_image.mpr ⟨d%(2^t-1),even_subfield_admissible_residue ht hn he hdiv hd,
    (frobenius_orbit_restrict hn (by omega) hdiv d).symm⟩

end MathFleet.W23.A401119
