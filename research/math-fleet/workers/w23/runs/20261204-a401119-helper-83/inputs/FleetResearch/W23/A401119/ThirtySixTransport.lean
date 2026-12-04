import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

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

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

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

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem diffUnif_congr (n d e : ℕ)
    (h : ∀ x : GaloisField 2 n, x ^ d = x ^ e) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  unfold OMA.S_oeis_a401119.diffUnif
  simp_rw [h]

theorem galoisField_pow_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) (x : GaloisField 2 n) :
    x ^ d = x ^ (d % (2 ^ n - 1)) := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  by_cases hx : x = 0
  · simp [hx, hd, hr]
  have hp : x ^ (2 ^ n - 1) = 1 := by
    simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn] using
      (FiniteField.pow_card_sub_one_eq_one x hx)
  calc
    x ^ d = x ^ (d % (2 ^ n - 1) + (2 ^ n - 1) * (d / (2 ^ n - 1))) :=
      congrArg (fun e : ℕ => x ^ e) (Nat.mod_add_div d (2 ^ n - 1)).symm
    _ = x ^ (d % (2 ^ n - 1)) := by
      rw [pow_add, pow_mul, hp, one_pow, mul_one]

theorem diffUnif_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d =
      OMA.S_oeis_a401119.diffUnif n (d % (2 ^ n - 1)) := by
  exact diffUnif_congr n d (d % (2 ^ n - 1)) (galoisField_pow_mod n d hn hd hr)

end

section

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

def twelvePositiveOrbits : Finset (Finset ℕ) := {orbit 12 73, orbit 12 731, orbit 12 2047}

end

section



theorem odd_automorphism_four_slots_fixed {K : Type*} [Field K] [CharP K 2] [Finite K]
    (σ : K →+* K) (S : Set K) (hcard : S.ncard ≤ 4)
    (hpair : ∀ y ∈ S, y + 1 ∈ S) (hmap : ∀ y ∈ S, σ y ∈ S)
    {x : K} (hx : x ∈ S) {m : ℕ} (hm : Odd m)
    (hperiod : (σ : K → K)^[m] x = x) : σ x = x := by
  classical
  by_cases hfix : σ x = x
  · exact hfix
  have htwo : σ (σ x) = x ∨ σ (σ x) = x + 1 := by
    by_cases hshift : σ x = x + 1
    · left
      calc
        σ (σ x) = σ (x + 1) := congrArg σ hshift
        _ = (x + 1) + 1 := by rw [map_add, map_one, hshift]
        _ = x := CharTwo.add_cancel_right x 1
    have hneq (z : K) : z ≠ z + 1 := by
      intro h
      exact zero_ne_one (add_left_cancel ((add_zero z).trans h))
    have hcom : x ≠ σ x + 1 := by
      intro h
      apply hshift
      calc
        σ x = (σ x + 1) + 1 := (CharTwo.add_cancel_right (σ x) 1).symm
        _ = x + 1 := congrArg (fun y : K => y + 1) h.symm
    have hcard4 : ({x, x + 1, σ x, σ x + 1} : Set K).ncard = 4 := by
      have h0 : x ∉ ({x + 1, σ x, σ x + 1} : Set K) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hneq x, fun h => hfix h.symm, hcom⟩
      have h1 : x + 1 ∉ ({σ x, σ x + 1} : Set K) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hshift h.symm, fun h => hfix (add_right_cancel h).symm⟩
      rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
        Set.ncard_pair (hneq (σ x))]
    have hsub : ({x, x + 1, σ x, σ x + 1} : Set K) ⊆ S := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with h | h | h | h
      · rw [h]; exact hx
      · rw [h]; exact hpair x hx
      · rw [h]; exact hmap x hx
      · rw [h]; exact hpair (σ x) (hmap x hx)
    have hS : ({x, x + 1, σ x, σ x + 1} : Set K) = S :=
      Set.eq_of_subset_of_ncard_le hsub (hcard.trans hcard4.ge)
    have hret : σ (σ x) ∈ ({x, x + 1, σ x, σ x + 1} : Set K) := by
      rw [hS]
      exact hmap (σ x) (hmap x hx)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hret
    rcases hret with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hfix (σ.injective h))
    · apply False.elim
      apply hshift
      apply σ.injective
      simpa only [map_add, map_one] using h
  have hfour : Function.IsPeriodicPt (σ : K → K) 4 x := by
    change σ (σ (σ (σ x))) = x
    rcases htwo with h | h
    · exact (congrArg (fun z : K => σ (σ z)) h).trans h
    · calc
        σ (σ (σ (σ x))) = σ (σ (x + 1)) := congrArg (fun z : K => σ (σ z)) h
        _ = x := by rw [map_add, map_one, map_add, map_one, h, CharTwo.add_cancel_right]
  have hp : Function.IsPeriodicPt (σ : K → K) m x := hperiod
  have hcop : m.Coprime 4 := hm.coprime_two_right.mul_right hm.coprime_two_right
  have hg := hp.gcd hfour
  rw [show m.gcd 4 = 1 from hcop] at hg
  exact hg

theorem odd_relative_frobenius_iterate {K : Type*} [Field K] [CharP K 2]
    (e r : ℕ) (x : K) :
    ((iterateFrobenius K 2 e : K → K)^[r]) x = iterateFrobenius K 2 (e * r) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Nat.mul_succ, iterateFrobenius_add_apply]

theorem odd_relative_derivative_descent {n e m d : ℕ} (hn : n ≠ 0)
    (hnm : e * m = n) (hm : Odd m) (hdu : OMA.S_oeis_a401119.diffUnif n d ≤ 4)
    (b x : GaloisField 2 n) (hb : b ^ (2 ^ e) = b)
    (hx : (x + 1) ^ d + x ^ d = b) : x ^ (2 ^ e) = x := by
  classical
  let K := GaloisField 2 n
  let σ := iterateFrobenius K 2 e
  let S := differenceFiber d (1 : K) b
  have hcard : S.ncard ≤ 4 :=
    (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero).trans hdu
  have hpair (y : K) (hy : y ∈ S) : y + 1 ∈ S := by
    change ((y + 1) + 1) ^ d + (y + 1) ^ d = b
    rw [CharTwo.add_cancel_right, add_comm]
    exact hy
  have hmap (y : K) (hy : y ∈ S) : σ y ∈ S := by
    change (σ y + 1) ^ d + (σ y) ^ d = b
    have hh := congrArg σ (show (y + 1) ^ d + y ^ d = b from hy)
    simp only [map_add, map_pow, map_one] at hh
    exact hh.trans (by simpa only [σ, iterateFrobenius_def] using hb)
  have hp : (σ : K → K)^[m] x = x := by
    let : Fintype K := Fintype.ofFinite _
    have hc : Fintype.card K = 2 ^ n := by
      simpa only [K, Nat.card_eq_fintype_card] using GaloisField.card 2 n hn
    change ((iterateFrobenius K 2 e : K → K)^[m]) x = x
    rw [odd_relative_frobenius_iterate, hnm, iterateFrobenius_def, ← hc]
    exact FiniteField.pow_card x
  have hf := odd_automorphism_four_slots_fixed σ S hcard hpair hmap
    (show x ∈ S from hx) hm hp
  simpa only [σ, iterateFrobenius_def] using hf

theorem diffUnif_gt_four_of_odd_descent_witness {n e m d : ℕ} (hn : n ≠ 0)
    (hnm : e * m = n) (hm : Odd m) (b x : GaloisField 2 n)
    (hb : b ^ (2 ^ e) = b) (hx : (x + 1) ^ d + x ^ d = b)
    (hout : x ^ (2 ^ e) ≠ x) : 4 < OMA.S_oeis_a401119.diffUnif n d := by
  by_contra h
  exact hout (odd_relative_derivative_descent hn hnm hm (Nat.le_of_not_gt h) b x hb hx)

theorem exists_thirteenth_unity_in_twelve :
    ∃ ζ : GaloisField 2 12, ζ ≠ 1 ∧ ζ^13 = 1 := by
  let K := GaloisField 2 12
  obtain ⟨v,hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  have hcard : Nat.card K = 4096 := GaloisField.card 2 12 (by decide)
  have hv' : orderOf v = 4095 := by rw [hv,Nat.card_units,hcard]
  let u := v^(orderOf v / 13)
  have hu : orderOf u = 13 := by
    apply orderOf_pow_orderOf_div
    · rw [hv']
      decide
    · rw [hv']
      decide
  refine ⟨(u : K),?_,?_⟩
  · intro h
    have h1 : u=1 := Units.ext h
    rw [h1,orderOf_one] at hu
    omega
  · have h := pow_orderOf_eq_one u
    rw [hu] at h
    exact congrArg Units.val h

theorem phi13_root_relation {K : Type*} [Field K] [CharP K 2] {ζ : K}
    (hz : ζ ≠ 1) (hp : ζ^13 = 1) :
    ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11 := by
  let S := 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11
  have h : (ζ-1)*(S+ζ^12)=0 := by
    calc
      _ = ζ^13-1 := by dsimp [S]; ring
      _ = 0 := sub_eq_zero.mpr hp
  have h0 : S+ζ^12=0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz)
  exact (CharTwo.add_eq_zero.mp h0).symm

theorem exists_phi13_root :
    ∃ ζ : GaloisField 2 12, ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11 := by
  obtain ⟨ζ,hz,hp⟩ := exists_thirteenth_unity_in_twelve
  exact ⟨ζ,phi13_root_relation hz hp⟩

def phi13Decode (a : ℕ) (i : Fin 12) : ZMod 2 := (a / 2^i.val : ℕ)

def phi13Convolution (u v : Fin 12 → ZMod 2) : Fin 23 → ZMod 2 :=
  ![u 0*v 0, u 0*v 1+u 1*v 0, u 0*v 2+u 1*v 1+u 2*v 0, u 0*v 3+u 1*v 2+u 2*v 1+u 3*v 0, u 0*v 4+u 1*v 3+u 2*v 2+u 3*v 1+u 4*v 0, u 0*v 5+u 1*v 4+u 2*v 3+u 3*v 2+u 4*v 1+u 5*v 0, u 0*v 6+u 1*v 5+u 2*v 4+u 3*v 3+u 4*v 2+u 5*v 1+u 6*v 0, u 0*v 7+u 1*v 6+u 2*v 5+u 3*v 4+u 4*v 3+u 5*v 2+u 6*v 1+u 7*v 0, u 0*v 8+u 1*v 7+u 2*v 6+u 3*v 5+u 4*v 4+u 5*v 3+u 6*v 2+u 7*v 1+u 8*v 0, u 0*v 9+u 1*v 8+u 2*v 7+u 3*v 6+u 4*v 5+u 5*v 4+u 6*v 3+u 7*v 2+u 8*v 1+u 9*v 0, u 0*v 10+u 1*v 9+u 2*v 8+u 3*v 7+u 4*v 6+u 5*v 5+u 6*v 4+u 7*v 3+u 8*v 2+u 9*v 1+u 10*v 0, u 0*v 11+u 1*v 10+u 2*v 9+u 3*v 8+u 4*v 7+u 5*v 6+u 6*v 5+u 7*v 4+u 8*v 3+u 9*v 2+u 10*v 1+u 11*v 0, u 1*v 11+u 2*v 10+u 3*v 9+u 4*v 8+u 5*v 7+u 6*v 6+u 7*v 5+u 8*v 4+u 9*v 3+u 10*v 2+u 11*v 1, u 2*v 11+u 3*v 10+u 4*v 9+u 5*v 8+u 6*v 7+u 7*v 6+u 8*v 5+u 9*v 4+u 10*v 3+u 11*v 2, u 3*v 11+u 4*v 10+u 5*v 9+u 6*v 8+u 7*v 7+u 8*v 6+u 9*v 5+u 10*v 4+u 11*v 3, u 4*v 11+u 5*v 10+u 6*v 9+u 7*v 8+u 8*v 7+u 9*v 6+u 10*v 5+u 11*v 4, u 5*v 11+u 6*v 10+u 7*v 9+u 8*v 8+u 9*v 7+u 10*v 6+u 11*v 5, u 6*v 11+u 7*v 10+u 8*v 9+u 9*v 8+u 10*v 7+u 11*v 6, u 7*v 11+u 8*v 10+u 9*v 9+u 10*v 8+u 11*v 7, u 8*v 11+u 9*v 10+u 10*v 9+u 11*v 8, u 9*v 11+u 10*v 10+u 11*v 9, u 10*v 11+u 11*v 10, u 11*v 11]

end

end MathFleet.W23.A401119
