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

theorem saturated_subfield_fiber_eq_image {t n d : ℕ}
    (f : GaloisField 2 t →+* GaloisField 2 n) (a b : GaloisField 2 t) (ha : a≠0)
    (hs : (differenceFiber d a b).ncard=4) (hu : diffUnif n d≤4) :
    f '' differenceFiber d a b = differenceFiber d (f a) (f b) := by
  have hsub : f '' differenceFiber d a b ⊆ differenceFiber d (f a) (f b) := by
    rintro _ ⟨x,hx,rfl⟩
    change (f x+f a)^d+(f x)^d=f b
    have h := congrArg f (show (x+a)^d+x^d=b from hx)
    simpa only [map_add,map_pow] using h
  apply Set.eq_of_subset_of_ncard_le hsub
  rw [Set.ncard_image_of_injective _ f.injective,hs]
  exact (ncard_differenceFiber_le_diffUnif n d (f a) (f b) ((map_ne_zero f).mpr ha)).trans hu

theorem saturated_subfield_fiber_fixed {t n d : ℕ} (ht : t≠0)
    (f : GaloisField 2 t →+* GaloisField 2 n) (a b : GaloisField 2 t) (ha : a≠0)
    (hs : (differenceFiber d a b).ncard=4) (hu : diffUnif n d≤4)
    (x : GaloisField 2 n) (hx : x ∈ differenceFiber d (f a) (f b)) :
    x^(2^t)=x := by
  rw [←saturated_subfield_fiber_eq_image f a b ha hs hu] at hx
  obtain ⟨y,_,rfl⟩ := hx
  let : Fintype (GaloisField 2 t) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 t)=2^t := by
    simpa only [←Nat.card_eq_fintype_card] using GaloisField.card 2 t ht
  rw [←map_pow,←hc,FiniteField.pow_card]

theorem degree_two_fiber_one_full {d : ℕ} (hd : d≠0) (hr : d%3≠0) :
    differenceFiber d (1 : GaloisField 2 2) 1=Set.univ := by
  ext x
  simp only [Set.mem_univ,iff_true]
  change (x+1)^d+x^d=1
  have hrem (z : GaloisField 2 2) : z^d=z^(d%3) :=
    galoisField_pow_mod 2 d (by decide) hd hr z
  rw [hrem (x+1),hrem x]
  have ht := Nat.mod_lt d (by decide : 0<3)
  have ha : d%3=1 ∨ d%3=2 := by omega
  rcases ha with h | h
  · rw [h,pow_one,pow_one,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  · rw [h]
    have hc : (2 : GaloisField 2 2)=0 := CharP.cast_eq_zero _ 2
    linear_combination (x^2+x)*hc

theorem degree_two_one_fiber_fixed {n d : ℕ} (hn : n≠0) (he : Even n)
    (hd : d≠0) (hr : d%3≠0) (hu : diffUnif n d≤4) (x : GaloisField 2 n)
    (hx : (x+1)^d+x^d=1) : x^4=x := by
  obtain ⟨f⟩ := galoisField_subfield_embeds (t:=2) (by decide) hn (even_iff_two_dvd.mp he)
  have hs : (differenceFiber d (1 : GaloisField 2 2) 1).ncard=4 := by
    rw [degree_two_fiber_one_full hd hr,Set.ncard_univ]
    exact GaloisField.card 2 2 (by decide)
  have ha : x ∈ differenceFiber d (f.toRingHom 1) (f.toRingHom 1) := by
    simpa only [map_one] using (show x∈differenceFiber d 1 1 from hx)
  exact saturated_subfield_fiber_fixed (t:=2) (by decide) f.toRingHom 1 1 one_ne_zero hs hu x ha

theorem degree_two_extra_root_excludes {n d : ℕ} (hn : n≠0) (he : Even n) (hd : d≠0)
    (hr : d%3≠0) (x : GaloisField 2 n) (hx : (x+1)^d+x^d=1) (h4 : x^4≠x) :
    4 < diffUnif n d := by
  by_contra! hu
  exact h4 (degree_two_one_fiber_fixed hn he hd hr hu x hx)


end MathFleet.W23.A401119
