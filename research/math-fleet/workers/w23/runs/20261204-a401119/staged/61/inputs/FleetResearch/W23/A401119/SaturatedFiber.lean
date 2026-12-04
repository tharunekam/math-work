import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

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

theorem derivative_one_binary_factor_necessary {n d : ℕ} (hn : n≠0) (he : Even n)
    (hd : d≠0) (hr : d%3≠0) (hu : diffUnif n d≤4) :
    EuclideanDomain.gcd (binaryFieldPolynomial n) (binaryDerivativePolynomial d-1) ∣
      binaryFieldPolynomial 2 := by
  apply (binary_field_gcd_dvd_iff hn _ _).mpr
  intro x hx
  have h : (x+1)^d+x^d=1 := by
    simpa [binaryDerivativePolynomial,Polynomial.eval₂_sub,sub_eq_zero] using hx
  have hf := degree_two_one_fiber_fixed hn he hd hr hu x h
  simpa [binaryFieldPolynomial,Polynomial.eval₂_sub] using sub_eq_zero.mpr hf

theorem degree_two_extra_root_excludes {n d : ℕ} (hn : n≠0) (he : Even n) (hd : d≠0)
    (hr : d%3≠0) (x : GaloisField 2 n) (hx : (x+1)^d+x^d=1) (h4 : x^4≠x) :
    4 < diffUnif n d := by
  by_contra! hu
  exact h4 (degree_two_one_fiber_fixed hn he hd hr hu x hx)

end MathFleet.W23.A401119
