import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.Inverse
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Exact degree-four classification and projection in every degree divisible by four. -/

namespace MathFleet.W23.A401119

section

section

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

theorem unique_subfield_forces_inverse_orbit {t n d : ℕ} (ht : 2≤t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n) (hone : a t=1)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit t (d%(2^t-1)) = orbit t (2^t-2) := by
  let S := ((Finset.Icc 1 (2^t-2)).filter
    (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4)).image (orbit t)
  have hc : S.card=1 := hone
  have hi : orbit t (2^t-2) ∈ S := inverse_orbit_mem ht he
  have hj : orbit t (d%(2^t-1)) ∈ S := Finset.mem_image.mpr
    ⟨d%(2^t-1),even_subfield_admissible_residue ht hn he hdiv hd,rfl⟩
  by_contra hne
  have hsub : ({orbit t (d%(2^t-1)), orbit t (2^t-2)} : Finset (Finset ℕ)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hj
    · exact hi
  have hh := Finset.card_le_card hsub
  rw [Finset.card_pair hne,hc] at hh
  omega

theorem unique_even_subfield_normal_form {t n d : ℕ} (ht : 2≤t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n) (hone : a t=1)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e ∈ orbit n d, ∃ u : ℕ, e+1=(2^t-1)*u := by
  have him := (frobenius_orbit_restrict hn (by omega) hdiv d).trans
    (unique_subfield_forces_inverse_orbit ht hn he hdiv hone hd)
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0<2) ht
  have hself : 2^t-2 ∈ orbit t (2^t-2) := by
    apply Finset.mem_image.mpr
    refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
    simp only [pow_zero,one_mul,Nat.mod_eq_of_lt (by omega : 2^t-2 < 2^t-1)]
  rw [← him] at hself
  obtain ⟨e,heorb,her⟩ := Finset.mem_image.mp hself
  refine ⟨e,heorb,e/(2^t-1)+1,?_⟩
  have hsum := Nat.mod_add_div e (2^t-1)
  change e%(2^t-1)=2^t-2 at her
  rw [mul_add,mul_one]
  omega

end

section

open OMA.S_oeis_a401119

noncomputable def modelDiffUnif (K : Type*) [Field K] (d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ a : K, a ≠ 0 ∧ ∃ b : K, m = (differenceFiber d a b).ncard}

theorem differenceFiber_equiv_ncard {K L : Type*} [Field K] [Field L] [Finite K] [Finite L]
    (e : K ≃+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard = (differenceFiber d (e a) (e b)).ncard := by
  apply Set.ncard_congr'
  refine { toFun := fun x => ⟨e x.val, ?_⟩
           invFun := fun y => ⟨e.symm y.val, ?_⟩
           left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
           right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  · change (e x.val + e a)^d + (e x.val)^d = e b
    have hx : (x.val+a)^d+x.val^d=b := x.property
    simpa only [map_add,map_pow] using congrArg e hx
  · change (e.symm y.val + a)^d + (e.symm y.val)^d = b
    apply e.injective
    simp only [map_add,map_pow,RingEquiv.apply_symm_apply]
    exact y.property

theorem modelDiffUnif_equiv {K L : Type*} [Field K] [Field L] [Finite K] [Finite L]
    (e : K ≃+* L) (d : ℕ) :
    modelDiffUnif K d = modelDiffUnif L d := by
  unfold modelDiffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨e a, (map_ne_zero e).mpr ha, e b, differenceFiber_equiv_ncard e d a b⟩
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨e.symm a, (map_ne_zero e.symm).mpr ha, e.symm b,
      differenceFiber_equiv_ncard e.symm d a b⟩

theorem modelDiffUnif_eq_canonical {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (n d : ℕ) (hcard : Nat.card K = 2 ^ n) :
    modelDiffUnif K d = diffUnif n d := by
  let e := GaloisField.algEquivGaloisField 2 n hcard
  exact modelDiffUnif_equiv e.toRingEquiv d

theorem witness_range_le_fiber {K : Type*} [Field K] [Finite K] {r : ℕ}
    (d : ℕ) (a b : K) (x : Fin r → K) (hinj : Function.Injective x)
    (hx : ∀ i, (x i + a) ^ d + x i ^ d = b) :
    r ≤ (differenceFiber d a b).ncard := by
  have hsub : Set.range x ⊆ differenceFiber d a b := by
    rintro y ⟨i, rfl⟩
    exact hx i
  have h := Set.ncard_le_ncard hsub
  simpa only [Set.ncard_range_of_injective hinj, Nat.card_fin] using h

theorem model_witness_le_diffUnif {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {n r : ℕ} (hcard : Nat.card K = 2 ^ n) (d : ℕ) (a b : K) (ha : a ≠ 0)
    (x : Fin r → K) (hinj : Function.Injective x)
    (hx : ∀ i, (x i + a) ^ d + x i ^ d = b) :
    r ≤ diffUnif n d := by
  let e := GaloisField.algEquivGaloisField 2 n hcard
  calc
    r ≤ (differenceFiber d a b).ncard := witness_range_le_fiber d a b x hinj hx
    _ = (differenceFiber d (e a) (e b)).ncard := differenceFiber_equiv_ncard e.toRingEquiv d a b
    _ ≤ diffUnif n d := ncard_differenceFiber_le_diffUnif n d (e a) (e b) ((map_ne_zero e).mpr ha)

theorem model_six_point_exclusion {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {n : ℕ} (hcard : Nat.card K = 2 ^ n) (d : ℕ) (b : K)
    (x : Fin 6 → K) (hinj : Function.Injective x)
    (hx : ∀ i, (x i + 1) ^ d + x i ^ d = b) :
    diffUnif n d ≠ 4 := by
  have h := model_witness_le_diffUnif hcard d 1 b one_ne_zero x hinj hx
  omega

theorem model_normalized_upper_bound {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {n d c : ℕ} (hcard : Nat.card K = 2 ^ n)
    (hupper : ∀ b : K, (differenceFiber d 1 b).ncard ≤ c) :
    diffUnif n d ≤ c := by
  let e := GaloisField.algEquivGaloisField 2 n hcard
  rw [diffUnif_eq_normalized]
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 n) 0).ncard, 0, rfl⟩
  · rintro m ⟨b, rfl⟩
    obtain ⟨v, rfl⟩ := e.surjective b
    change (differenceFiber d 1 (e v)).ncard ≤ c
    have hp := differenceFiber_equiv_ncard e.toRingEquiv d (1 : K) v
    change (differenceFiber d (1 : K) v).ncard = (differenceFiber d (e 1) (e v)).ncard at hp
    rw [map_one] at hp
    exact hp.symm.le.trans (hupper v)

end

end

section

open OMA.S_oeis_a401119

theorem four_unit_dichotomy : ∀ i : Fin 15, i.val.gcd 15=1 →
    (∃ j : Fin 4, i.val=2^j.val) ∨ orbit 4 i.val = orbit 4 14 := by decide +kernel

theorem dimension_four_exact : a 4 = 1 := by
  classical
  apply le_antisymm _ (one_le_a (by decide) (by decide))
  let S := ((Finset.Icc 1 (2^4-2)).filter
    (fun d => Nat.gcd d (2^4-1)=1 ∧ diffUnif 4 d=4)).image (orbit 4)
  have hs : S ⊆ {orbit 4 14} := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
    have hlt : d < 15 := by have hh := (Finset.mem_Icc.mp hr).2; omega
    rcases four_unit_dichotomy ⟨d,hlt⟩ hc with hj | he
    · obtain ⟨j,hj⟩ := hj
      change d=2^j.val at hj
      rw [hj,diffUnif_frobenius_exponent 4 j.val (by decide)] at hf
      omega
    · exact Finset.mem_singleton.mpr he
  change S.card ≤ 1
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

theorem unique_mod_fifteen_for_all_four_dimensions {n d : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit 4 (d%15) = orbit 4 14 :=
  unique_subfield_forces_inverse_orbit (by decide) hn (by decide) h4 dimension_four_exact hd

theorem minus_one_mod_fifteen_for_all_four_dimensions {n d : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e ∈ orbit n d, ∃ u : ℕ, e+1=15*u :=
  unique_even_subfield_normal_form (by decide) hn (by decide) h4 dimension_four_exact hd

end

end MathFleet.W23.A401119
