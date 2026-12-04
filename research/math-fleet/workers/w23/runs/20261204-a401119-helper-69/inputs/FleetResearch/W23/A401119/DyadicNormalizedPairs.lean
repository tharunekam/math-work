import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.DyadicFieldArithmetic
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem reciprocal_power_orbit_stable {n : ℕ} (hn : 2≤n)
    (S : Finset ℕ) (hS : S∈admissiblePowerOrbits n) :
    reciprocalPowerOrbit n S∈admissiblePowerOrbits n := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
  have hI := Finset.mem_Icc.mp hr
  have hlt : d<2^n-1 := by omega
  have hip := mersenne_inverse_pos hn hc
  have hit := mersenne_inverse_lt hn d
  have hiu := mersenne_inverse_coprime hc
  have hiE := mersenne_inverse_spec hc
  change (d*mersenneInverse n d)%(2^n-1)=1%(2^n-1) at hiE
  rw [Nat.mod_eq_of_lt (mersenne_one_lt hn)] at hiE
  have hinv := diffUnif_eq_of_mod_inverse n d (mersenneInverse n d) (by omega) (by omega)
    (by omega) hiE
  unfold reciprocalPowerOrbit
  rw [mersenne_inverse_image_orbit hn hlt hc]
  exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hip,by omega⟩,hiu,hinv.symm.trans hf⟩,rfl⟩

theorem odd_a_of_only_inverse_fixed {n : ℕ} (hn : 2≤n) (he : Even n)
    (honly : ∀ S∈admissiblePowerOrbits n, reciprocalPowerOrbit n S=S →
      S=orbit n (2^n-2)) : Odd (a n) := by
  apply odd_card_of_only_fixed_point (admissiblePowerOrbits n) (reciprocalPowerOrbit n)
    (reciprocal_power_orbit_stable hn) (reciprocal_power_orbit_involution hn)
    (orbit n (2^n-2)) (inverse_orbit_mem hn he) _ honly
  unfold reciprocalPowerOrbit
  rw [mersenne_inverse_image_orbit hn (by have h := mersenne_one_lt hn; omega)
    (inverse_exponent_gcd hn),mersenne_inverse_of_inverse_exponent hn]

theorem odd_a_of_elementwise_fixed_classification {n : ℕ} (hn : 2≤n) (he : Even n)
    (hclass : ∀ d∈(Finset.Icc 1 (2^n-2)).filter
      (fun x => Nat.gcd x (2^n-1)=1 ∧ diffUnif n x=4),
      orbit n d=orbit n (mersenneInverse n d) → orbit n d=orbit n (2^n-2)) :
    Odd (a n) := by
  apply odd_a_of_only_inverse_fixed hn he
  intro S hS hs
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hS
  have ⟨hr,hc,_⟩ := Finset.mem_filter.mp hd
  have hI := Finset.mem_Icc.mp hr
  unfold reciprocalPowerOrbit at hs
  rw [mersenne_inverse_image_orbit hn (by omega) hc] at hs
  exact hclass d hd hs.symm

def onlyOrdinaryReciprocalFixed (n : ℕ) : Prop :=
  ∀ d∈(Finset.Icc 1 (2^n-2)).filter
    (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4),
    orbit n d=orbit n (mersenneInverse n d) → orbit n d=orbit n (2^n-2)

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem difference_frobenius (d k : ℕ) (a x : K) :
    (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k ((x + a) ^ d + x ^ d) := by
  rw [map_add]
  simp only [iterateFrobenius_def, ← pow_mul, Nat.mul_comm d]

theorem differenceFiber_frobenius (d k : ℕ) (a b : K) :
    differenceFiber (2 ^ k * d) a (iterateFrobenius K 2 k b) =
      differenceFiber d a b := by
  ext x
  change (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k b ↔ (x + a) ^ d + x ^ d = b
  rw [difference_frobenius]
  exact (iterateFrobenius K 2 k).injective.eq_iff

theorem diffUnif_frobenius (n d k : ℕ) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) =
      OMA.S_oeis_a401119.diffUnif n d := by
  have hsurj : Function.Surjective (iterateFrobenius (GaloisField 2 n) 2 k) :=
    Finite.injective_iff_surjective.mp
      (iterateFrobenius (GaloisField 2 n) 2 k).injective
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    obtain ⟨c, rfl⟩ := hsurj b
    exact ⟨a, ha, c, congrArg Set.ncard (differenceFiber_frobenius d k a c)⟩
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨a, ha, iterateFrobenius (GaloisField 2 n) 2 k b,
      (congrArg Set.ncard (differenceFiber_frobenius d k a b)).symm⟩

theorem diffUnif_congr (n d e : ℕ)
    (h : ∀ x : GaloisField 2 n, x ^ d = x ^ e) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  unfold OMA.S_oeis_a401119.diffUnif
  simp_rw [h]

theorem diffUnif_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d =
      OMA.S_oeis_a401119.diffUnif n (d % (2 ^ n - 1)) := by
  exact diffUnif_congr n d (d % (2 ^ n - 1)) (galoisField_pow_mod n d hn hd hr)

theorem diffUnif_shift_mod (n d k : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : (2 ^ k * d) % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
      OMA.S_oeis_a401119.diffUnif n d := by
  calc
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
        OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) :=
      (diffUnif_mod n (2 ^ k * d) hn
        (Nat.mul_ne_zero (pow_ne_zero k (by decide)) hd) hr).symm
    _ = OMA.S_oeis_a401119.diffUnif n d := diffUnif_frobenius n d k

end

section

open OMA.S_oeis_a401119

theorem orbit_member_Icc {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    e ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hlt : e < 2 ^ n - 1 := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact Nat.mod_lt _ (by omega)
  have hcop := orbit_member_coprime (by omega : 0 < n) hd he
  have hne : e ≠ 0 := by
    intro he0
    rw [he0, Nat.gcd_zero_left] at hcop
    omega
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

end

section

open Classical
open OMA.S_oeis_a401119
open scoped BigOperators

theorem diffUnif_eq_of_mem_orbit {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (hdpos : 0 < d)
    (he : e ∈ orbit n d) :
    diffUnif n e = diffUnif n d := by
  have hepos : 0 < e := (Finset.mem_Icc.mp (orbit_member_Icc hn hd he)).1
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  exact diffUnif_shift_mod n d k (by omega) (by omega) (by omega)

theorem admissible_orbit_stable {n : ℕ} (hn : 2 ≤ n) (d : ℕ)
    (hd : d ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)) :
    orbit n d ⊆ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4) := by
  intro e he
  obtain ⟨hdrange, hdcop, hdunif⟩ := Finset.mem_filter.mp hd
  refine Finset.mem_filter.mpr
    ⟨orbit_member_Icc hn hdcop he, orbit_member_coprime (by omega) hdcop he, ?_⟩
  exact (diffUnif_eq_of_mem_orbit hn hdcop
    (Finset.mem_Icc.mp hdrange).1 he).trans hdunif

end

section

variable {K : Type*} [Field K]

theorem diffUnif_le_card (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d ≤ Nat.card (GaloisField 2 n) := by
  unfold OMA.S_oeis_a401119.diffUnif
  refine csSup_le ?_ ?_
  · exact ⟨Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = 0},
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    exact Set.ncard_le_card _

theorem diffUnif_le_pow (n d : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d ≤ 2 ^ n := by
  rw [← GaloisField.card 2 n hn]
  exact diffUnif_le_card n d

end

section

open OMA.S_oeis_a401119

theorem diffUnif_linear (t : ℕ) (ht : t ≠ 0) :
    diffUnif t 1 = 2 ^ t := by
  apply le_antisymm (diffUnif_le_pow t 1 ht)
  have hset : differenceFiber 1 (1 : GaloisField 2 t) 1 = Set.univ := by
    ext x
    change ((x + 1) ^ 1 + x ^ 1 = 1) ↔ x ∈ Set.univ
    simp only [pow_one, Set.mem_univ, iff_true]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have h := ncard_differenceFiber_le_diffUnif t 1 (1 : GaloisField 2 t) 1 one_ne_zero
  rwa [hset, Set.ncard_univ, GaloisField.card 2 t ht] at h

theorem diffUnif_frobenius_exponent (t j : ℕ) (ht : t ≠ 0) :
    diffUnif t (2 ^ j) = 2 ^ t := by
  have h := diffUnif_frobenius t 1 j
  simpa only [Nat.mul_one, diffUnif_linear t ht] using h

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

theorem frobenius_subfield_obstruction {t n d j : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) = 2 ^ j) :
    2 ^ t ≤ diffUnif n d := by
  have hp : 2 ^ j ≠ 0 := pow_ne_zero j (by decide)
  have h := diffUnif_subfield_mod_le ht hn hdiv d hd (hr.symm ▸ hp)
  rwa [hr, diffUnif_frobenius_exponent t j ht] at h

theorem four_le_diffUnif_of_coprime_even {n d : ℕ} (hn : 0 < n)
    (heven : Even n) (hd : d ≠ 0) (hcop : Nat.gcd d (2 ^ n - 1) = 1) :
    4 ≤ diffUnif n d := by
  have htwo : 2 ∣ n := even_iff_two_dvd.mp heven
  have hthree : 3 ∣ 2 ^ n - 1 := by
    have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
    have hmod := Nat.even_iff.mp heven
    norm_num [hmod] at h
    exact Nat.dvd_of_mod_eq_zero h
  have hnot : ¬ 3 ∣ d := by
    intro h
    have hh := Nat.dvd_gcd h hthree
    rw [hcop] at hh
    norm_num at hh
  have hrem : d % 3 = 1 ∨ d % 3 = 2 := by
    have hlt := Nat.mod_lt d (by decide : 0 < 3)
    have hne : d % 3 ≠ 0 := fun hz => hnot (Nat.dvd_of_mod_eq_zero hz)
    omega
  rcases hrem with h | h
  · exact frobenius_subfield_obstruction (t := 2) (j := 0)
      (by decide) (by omega) htwo hd h
  · exact frobenius_subfield_obstruction (t := 2) (j := 1)
      (by decide) (by omega) htwo hd h

theorem diffUnif_four_iff_le_four_of_coprime_even {n d : ℕ} (hn : 0 < n)
    (heven : Even n) (hd : d ≠ 0) (hcop : Nat.gcd d (2 ^ n - 1) = 1) :
    diffUnif n d = 4 ↔ diffUnif n d ≤ 4 := by
  constructor
  · intro h
    exact h.le
  · intro h
    exact le_antisymm h (four_le_diffUnif_of_coprime_even hn heven hd hcop)

end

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

theorem even_subfield_preserves_four {t n d : ℕ} (ht : 2 ≤ t) (hn : 0< n) (he : Even t)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hc : Nat.gcd d (2^n-1)=1) (hdu : diffUnif n d=4) :
    diffUnif t (d%(2^t-1))=4 := by
  obtain ⟨hr,hu⟩ := subfield_unit_residue ht hdiv hc
  have hp := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  apply (diffUnif_four_iff_le_four_of_coprime_even (by omega : 0< t) he hp hu).mpr
  exact (diffUnif_subfield_mod_le (by omega : t ≠ 0) (by omega : n ≠ 0) hdiv d hd hp).trans hdu.le

theorem even_subfield_admissible_residue {t n d : ℕ} (ht : 2 ≤ t) (hn : 0< n)
    (he : Even t) (hdiv : t ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%(2^t-1) ∈ (Finset.Icc 1 (2^t-2)).filter
      (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4) := by
  obtain ⟨hI,hc,hu⟩ := Finset.mem_filter.mp hd
  obtain ⟨hr,hcop⟩ := subfield_unit_residue ht hdiv hc
  exact Finset.mem_filter.mpr ⟨hr,hcop,even_subfield_preserves_four ht hn he hdiv
    (Nat.ne_of_gt (Finset.mem_Icc.mp hI).1) hc hu⟩

end

section

open OMA.S_oeis_a401119

theorem orbit_mod_base (n d : ℕ) :
    orbit n (d % (2 ^ n - 1)) = orbit n d := by
  simp only [orbit, Nat.mul_mod, Nat.mod_mod]

theorem shift_comp (n d i j : ℕ) :
    (2 ^ i * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
      (2 ^ (i + j) * d) % (2 ^ n - 1) := by
  simp only [pow_add, Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

theorem orbit_subset_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e ⊆ orbit n d := by
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(k + j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
  exact (power_index_remainder n d (k + j)).symm.trans (shift_comp n d k j).symm

theorem orbit_eq_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e = orbit n d := by
  have hforward := orbit_subset_of_mem hn he
  apply Finset.Subset.antisymm hforward
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  have hjlt : j < n := Finset.mem_range.mp hj
  have hback : d % (2 ^ n - 1) ∈ orbit n ((2 ^ j * d) % (2 ^ n - 1)) := by
    apply Finset.mem_image.mpr
    refine ⟨(n - j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    calc
      (2 ^ ((n - j) % n) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
          (2 ^ (n - j) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) :=
        (power_index_remainder n ((2 ^ j * d) % (2 ^ n - 1)) (n - j)).symm
      _ = (2 ^ ((n - j) + j) * d) % (2 ^ n - 1) :=
        shift_comp n d (n - j) j
      _ = (2 ^ n * d) % (2 ^ n - 1) := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hjlt)]
      _ = d % (2 ^ n - 1) := by
        simpa only [Nat.ModEq, one_mul] using (power_period n).mul_right d
  simpa only [orbit_mod_base] using orbit_subset_of_mem hn hback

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

theorem parity_normalized_member {m d : ℕ} (hm : 2≤ m)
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

theorem parity_minus_one_dvd {m d : ℕ} (hm : 2≤ m) (hnorm : d%(2^m-1)=2^m-2) :
    2^m-1 ∣ d+1 := by
  have hq : 4≤(2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hnorm, Nat.mod_eq_of_lt (by omega : 1<2^m-1),
    show 2^m-2+1=2^m-1 by omega, Nat.mod_self]

theorem parity_normalized_square_one {m d : ℕ} (hm : 2≤ m) (hnorm : d%(2^m-1)=2^m-2) :
    Nat.ModEq (2^m-1) (d*d) 1 := by
  have hd := (parity_minus_one_dvd hm hnorm).modEq_zero_nat
  have hz : (d : ZMod (2^m-1)) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
  have hdneg : (d : ZMod (2^m-1)) = -1 := by linear_combination hz
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [hdneg]

theorem power_lt_modulus {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    2 ^ k < 2 ^ n - 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
  by_cases hk0 : k = 0
  · subst k
    simp only [pow_zero]
    omega
  · have htwo : 2 ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ k by omega))
    have hstep : 2 ^ (k + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    rw [pow_succ] at hstep
    omega

theorem parity_power_index_dvd {m k : ℕ} (hm : 2≤ m)
    (h : Nat.ModEq (2^m-1) (2^k) 1) : m ∣ k := by
  have ht : k%m< m := Nat.mod_lt _ (by omega)
  have hl : 1<2^m-1 := mersenne_one_lt hm
  have hrem : 2^(k%m)%(2^m-1) = 1 := by
    calc
      _ = 2^k%(2^m-1) := by simpa only [mul_one] using (power_index_remainder m 1 k).symm
      _ = 1 := Eq.trans h (Nat.mod_eq_of_lt hl)
  have he : 2^(k%m) = (2:ℕ)^0 :=
    (Nat.mod_eq_of_lt (power_lt_modulus hm ht)).symm.trans hrem
  exact Nat.dvd_of_mod_eq_zero (Nat.pow_right_injective (by decide : 2≤(2:ℕ)) he)

theorem parity_self_orbit_square_power {n d : ℕ} (hn : 0< n) (hd : Nat.gcd d (2^n-1)=1)
    (hs : orbit n d = orbit n (mersenneInverse n d)) :
    ∃ k< n, Nat.ModEq (2^n-1) (d*d) (2^k) := by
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

theorem parity_normalized_self_square {m d : ℕ} (hm : 2≤ m)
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

theorem parity_self_orbit_invariant {n d e : ℕ} (hn : 2≤n) (hd : Nat.gcd d (2^n-1)=1)
    (hs : orbit n d = orbit n (mersenneInverse n d)) (he : e ∈ orbit n d) :
    orbit n e = orbit n (mersenneInverse n e) := by
  have hi := mersenne_inverse_mem_of_mem hn hd he
  exact ((orbit_eq_of_mem (by omega) he).trans hs).trans (orbit_eq_of_mem (by omega) hi).symm

theorem parity_inverse_projection_normalized_square {m d : ℕ} (hm : 2≤ m)
    (hd : Nat.gcd d (2^(2*m)-1)=1)
    (hproj : orbit m (d%(2^m-1))=orbit m (2^m-2))
    (hs : orbit (2*m) d=orbit (2*m) (mersenneInverse (2*m) d)) :
    ∃ e∈orbit (2*m) d, e%(2^m-1)=2^m-2 ∧
      (Nat.ModEq (2^(2*m)-1) (e^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (e^2) (2^m)) := by
  obtain ⟨e,he,hn⟩ := parity_normalized_member hm hproj
  exact ⟨e, he, hn, parity_normalized_self_square hm hn
    (orbit_member_coprime (by omega) hd he) (parity_self_orbit_invariant (by omega) hd hs he)⟩

theorem parity_factors_coprime {m : ℕ} (hm : 0< m) :
    Nat.Coprime (2^m-1) (2^m+1) := by
  have hq : 0 < (2:ℕ)^m := by positivity
  rw [show 2^m+1=(2^m-1)+2 by omega, Nat.coprime_self_add_right]
  exact (two_coprime_mersenne hm).symm

theorem parity_normalized_sign_orbit {m d : ℕ} (hm : 2≤ m)
    (hdlt : d < 2^(2*m)-1) (hnorm : d%(2^m-1)=2^m-2)
    (hsign : d%(2^m+1)=1 ∨ d%(2^m+1)=2^m) :
    orbit (2*m) d = orbit (2*m) (2^(2*m)-2) := by
  let q := 2^m
  let M := 2^(2*m)-1
  let E := 2^(2*m)-2
  have hq : 4 ≤ q := Nat.pow_le_pow_right (by decide : 0<2) hm
  have hmpos : 1< M := mersenne_one_lt (by omega)
  have he : E+1=M := by dsimp only [E,M]; omega
  have hlow : q-1∣d+1 := parity_minus_one_dvd hm hnorm
  have hcop : Nat.Coprime (q-1) (q+1) := parity_factors_coprime (by omega)
  have hM : M=(q-1)*(q+1) := parity_double_modulus m
  change d< M at hdlt
  change d%(q+1)=1 ∨ d%(q+1)=q at hsign
  rcases hsign with hplus | hminus
  · have hlowq : q-1∣d+q :=
      Nat.modEq_zero_iff_dvd.mp (((power_period m).add_left d).trans hlow.modEq_zero_nat)
    have hhigh : q+1∣d+q := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hplus, Nat.mod_eq_of_lt (by omega : q< q+1),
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
    exact Eq.trans hmod (Nat.mod_eq_of_lt hdlt)
  · have hhigh : q+1∣d+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hminus, Nat.mod_eq_of_lt (by omega : 1< q+1), Nat.mod_self]
    have hall : M∣d+1 := by
      rw [hM]
      exact hcop.mul_dvd_of_dvd_of_dvd hlow hhigh
    have hle : M≤d+1 := Nat.le_of_dvd (by omega) hall
    have hde : d=E := by omega
    rw [hde]

end

section

open OMA.S_oeis_a401119
open Classical

theorem frobenius_orbit_restrict {n t : ℕ} (hn : 0< n) (ht : 0< t) (hdiv : t ∣ n) (d : ℕ) :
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

theorem parity_inverse_restricts {n t d : ℕ} (ht : 2≤t) (hdiv : t∣n)
    (hd : Nat.gcd d (2^n-1)=1) :
    mersenneInverse n d % (2^t-1) = mersenneInverse t (d%(2^t-1)) := by
  symm
  apply mersenne_inverse_eq_of_modEq (Nat.mod_lt _ (by have h := mersenne_one_lt ht; omega))
  exact ((Nat.mod_modEq d (2^t-1)).mul (Nat.mod_modEq (mersenneInverse n d) (2^t-1))).trans
    ((mersenne_inverse_spec hd).of_dvd (subfield_mersenne_dvd hdiv))

theorem parity_self_orbit_restricts {n t d : ℕ} (ht : 2≤t) (hn : 0< n) (hdiv : t∣n)
    (hd : Nat.gcd d (2^n-1)=1)
    (hself : orbit n d=orbit n (mersenneInverse n d)) :
    orbit t (d%(2^t-1)) = orbit t (mersenneInverse t (d%(2^t-1))) := by
  have h := congrArg (fun u : Finset ℕ => u.image (fun x => x%(2^t-1))) hself
  change (orbit n d).image (fun x => x%(2^t-1)) =
    (orbit n (mersenneInverse n d)).image (fun x => x%(2^t-1)) at h
  rw [frobenius_orbit_restrict hn (by omega : 0< t) hdiv d,
    frobenius_orbit_restrict hn (by omega : 0< t) hdiv (mersenneInverse n d),
    parity_inverse_restricts ht hdiv hd] at h
  exact h

end

section

open OMA.S_oeis_a401119

theorem onlyOrdinaryReciprocalFixed_double {m : ℕ} (hm : 2 ≤ m) (he : Even m)
    (hprior : onlyOrdinaryReciprocalFixed m)
    (hgeometry : ∀ e : ℕ, e≠0 → Nat.gcd e (2^(2*m)-1)=1 → e%(2^m-1)=2^m-2 →
      (Nat.ModEq (2^(2*m)-1) (e^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (e^2) (2^m)) →
      diffUnif (2*m) e≤4 → e%(2^m+1)=1 ∨ e%(2^m+1)=2^m) :
    onlyOrdinaryReciprocalFixed (2*m) := by
  intro d hd hfix
  have hc := (Finset.mem_filter.mp hd).2.1
  have hdv : m ∣ 2*m := dvd_mul_left _ _
  have hsm := even_subfield_admissible_residue hm (by omega : 0<2*m) he hdv hd
  have hfs := parity_self_orbit_restricts hm (by omega : 0<2*m) hdv hc hfix
  have hproj := hprior _ hsm hfs
  obtain ⟨e,heorb,hebase,hesq⟩ := parity_inverse_projection_normalized_square hm hc hproj hfix
  obtain ⟨hR,hU,hD⟩ := Finset.mem_filter.mp
    (admissible_orbit_stable (by omega : 2≤2*m) d hd heorb)
  have hsg := hgeometry e (Nat.ne_of_gt (Finset.mem_Icc.mp hR).1) hU hebase hesq hD.le
  exact (orbit_eq_of_mem (by omega : 0<2*m) heorb).symm.trans
    (parity_normalized_sign_orbit hm (mersenne_orbit_member_lt (by omega) heorb) hebase hsg)

theorem onlyOrdinaryReciprocalFixed_two : onlyOrdinaryReciprocalFixed 2 := by
  intro d hd _
  have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have hb : d=1 ∨ d=2 := by omega
  rcases hb with rfl | rfl <;> decide +kernel

theorem all_dyadic_odd_of_fixed_direction_sieve
    (hgeometry : ∀ m : ℕ, 2 ≤ m → Even m → ∀ e : ℕ, e≠0 →
      Nat.gcd e (2^(2*m)-1)=1 → e%(2^m-1)=2^m-2 →
      (Nat.ModEq (2^(2*m)-1) (e^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (e^2) (2^m)) →
      diffUnif (2*m) e≤4 → e%(2^m+1)=1 ∨ e%(2^m+1)=2^m)
    (k : ℕ) : onlyOrdinaryReciprocalFixed (2^(k+1)) ∧ Odd (a (2^(k+1))) := by
  have hl (v : ℕ) : 2 ≤ 2^(v+1) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤v+1)
  have he (v : ℕ) : Even (2^(v+1)) := ⟨2^v,by rw [pow_succ]; omega⟩
  have hs (v : ℕ) : onlyOrdinaryReciprocalFixed (2^(v+1)) := by
    induction v with
    | zero => exact onlyOrdinaryReciprocalFixed_two
    | succ v ih =>
      have hh := onlyOrdinaryReciprocalFixed_double (hl v) (he v) ih
        (hgeometry _ (hl v) (he v))
      simpa only [pow_succ 2 (v+1),Nat.mul_comm (2^(v+1)) 2] using hh
  exact ⟨hs k,odd_a_of_elementwise_fixed_classification (hl k) (he k) (hs k)⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

end

section



def directionTraceSet (m : ℕ) : Set (GaloisField 2 (m+m)) :=
  {z | z^(2^m)=z ∧ asTraceSum m z=1}

end

end MathFleet.W23.A401119
