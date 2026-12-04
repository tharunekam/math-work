import OMAStatements.S_oeis_a401119
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Complete finite dimension-twelve orbit count; helper diagnostics only. -/

namespace MathFleet.W23.A401119

section

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

theorem difference_scale (d : ℕ) (a x : K) :
    (a * x + a) ^ d + (a * x) ^ d =
      a ^ d * ((x + 1) ^ d + x ^ d) := by
  rw [show a * x + a = a * (x + 1) by ring]
  rw [mul_pow, mul_pow, mul_add]

def fiberScalingEquiv (d : ℕ) (a b : K) (ha : a ≠ 0) :
    differenceFiber d (1 : K) b ≃ differenceFiber d a (a ^ d * b) where
  toFun x := by
    refine ⟨a * (x : K), ?_⟩
    change (a * (x : K) + a) ^ d + (a * (x : K)) ^ d = a ^ d * b
    rw [difference_scale]
    exact congrArg (fun z : K => a ^ d * z) x.property
  invFun y := by
    refine ⟨a⁻¹ * (y : K), ?_⟩
    change (a⁻¹ * (y : K) + 1) ^ d + (a⁻¹ * (y : K)) ^ d = b
    have hs := difference_scale d a (a⁻¹ * (y : K))
    have hc : a * (a⁻¹ * (y : K)) = (y : K) := by
      simp [ha]
    rw [hc] at hs
    have hy : ((y : K) + a) ^ d + (y : K) ^ d = a ^ d * b := y.property
    exact mul_left_cancel₀ (pow_ne_zero d ha) (hs.symm.trans hy)
  left_inv := by
    intro x
    apply Subtype.ext
    change a⁻¹ * (a * (x : K)) = (x : K)
    simp [ha]
  right_inv := by
    intro y
    apply Subtype.ext
    change a * (a⁻¹ * (y : K)) = (y : K)
    simp [ha]

theorem ncard_differenceFiber_scale (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a (a ^ d * b)).ncard =
      (differenceFiber d (1 : K) b).ncard := by
  exact (Set.ncard_congr' (fiberScalingEquiv d a b ha)).symm

theorem ncard_differenceFiber_normalize (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a b).ncard =
      (differenceFiber d (1 : K) ((a ^ d)⁻¹ * b)).ncard := by
  have h := ncard_differenceFiber_scale d a ((a ^ d)⁻¹ * b) ha
  have hc : a ^ d * ((a ^ d)⁻¹ * b) = b := by
    simp [pow_ne_zero d ha]
  rw [hc] at h
  exact h

theorem diffUnif_eq_normalized (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d =
      sSup {m : ℕ | ∃ b : GaloisField 2 n,
        m = Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b}} := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨(a ^ d)⁻¹ * b, ncard_differenceFiber_normalize d a b ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨1, one_ne_zero, b, rfl⟩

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


def inversePowerFiberEquiv (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x)
    (hrev : ∀ x : K, (x ^ e) ^ d = x) (a b : K) :
    differenceFiber d a b ≃ differenceFiber e b a where
  toFun x := by
    refine ⟨(x : K) ^ d, ?_⟩
    change ((x : K) ^ d + b) ^ e + ((x : K) ^ d) ^ e = a
    have hs : (x : K) ^ d + b = ((x : K) + a) ^ d :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp x.property).symm
    rw [hs, hinv, hinv]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  invFun y := by
    refine ⟨(y : K) ^ e, ?_⟩
    change ((y : K) ^ e + a) ^ d + ((y : K) ^ e) ^ d = b
    have hs : (y : K) ^ e + a = ((y : K) + b) ^ e :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp y.property).symm
    rw [hs, hrev, hrev]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  left_inv := by
    intro x
    apply Subtype.ext
    exact hinv (x : K)
  right_inv := by
    intro y
    apply Subtype.ext
    exact hrev (y : K)

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

theorem differenceFiber_zero_eq_empty_of_injective (d : ℕ)
    (hinj : Function.Injective (fun x : K => x ^ d)) (a : K) (ha : a ≠ 0) :
    differenceFiber d a 0 = ∅ := by
  ext x
  constructor
  · intro hx
    have heq : (x + a) ^ d = x ^ d := CharTwo.add_eq_zero.mp hx
    have hxa : x + a = x := hinj heq
    have ha0 : a = 0 := add_left_cancel (hxa.trans (add_zero x).symm)
    exact (ha ha0).elim
  · intro hx
    exact hx.elim

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

theorem diffUnif_le_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d ≤ OMA.S_oeis_a401119.diffUnif n e := by
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 n) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    by_cases hb : b = 0
    · subst b
      change (differenceFiber d a 0).ncard ≤ _
      rw [differenceFiber_zero_eq_empty_of_injective d
        (power_injective_of_inverse d e hinv) a ha, Set.ncard_empty]
      exact Nat.zero_le _
    · calc
        (differenceFiber d a b).ncard = (differenceFiber e b a).ncard :=
          Set.ncard_congr' (inversePowerFiberEquiv d e hinv hrev a b)
        _ ≤ OMA.S_oeis_a401119.diffUnif n e :=
          ncard_differenceFiber_le_diffUnif n e b a hb

theorem diffUnif_eq_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e :=
  le_antisymm (diffUnif_le_of_power_inverse n d e hinv hrev)
    (diffUnif_le_of_power_inverse n e d hrev hinv)

theorem power_comp_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1)
    (x : GaloisField 2 n) :
    (x ^ d) ^ e = x := by
  calc
    (x ^ d) ^ e = x ^ (d * e) := (pow_mul x d e).symm
    _ = x ^ ((d * e) % (2 ^ n - 1)) :=
      galoisField_pow_mod n (d * e) hn (Nat.mul_ne_zero hd he) (by omega) x
    _ = x := by rw [hde, pow_one]

theorem diffUnif_eq_of_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  apply diffUnif_eq_of_power_inverse n d e
  · exact power_comp_mod_inverse n d e hn hd he hde
  · apply power_comp_mod_inverse n e d hn he hd
    simpa only [Nat.mul_comm e d] using hde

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

theorem linear_subfield_obstruction {t n d : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) = 1) :
    2 ^ t ≤ diffUnif n d := by
  have h := diffUnif_subfield_mod_le ht hn hdiv d hd (by omega)
  rwa [hr, diffUnif_linear t ht] at h

theorem nonadmissible_of_linear_subfield {t n d : ℕ} (ht : 3 ≤ t) (hn : n ≠ 0)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) = 1) :
    diffUnif n d ≠ 4 := by
  have h := linear_subfield_obstruction (by omega) hn hdiv hd hr
  have height : 8 ≤ 2 ^ t := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  omega

end

section

open OMA.S_oeis_a401119

theorem diffUnif_frobenius_exponent (t j : ℕ) (ht : t ≠ 0) :
    diffUnif t (2 ^ j) = 2 ^ t := by
  have h := diffUnif_frobenius t 1 j
  simpa only [Nat.mul_one, diffUnif_linear t ht] using h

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

end

section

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

end

section

/-- Coefficients of a polynomial-basis word in GF(2)[X]/(1+X+...+X^12). -/
def phi13Decode (a : ℕ) (i : Fin 12) : ZMod 2 := (a / 2^i.val : ℕ)

def phi13Convolution (u v : Fin 12 → ZMod 2) : Fin 23 → ZMod 2 :=
  ![u 0*v 0, u 0*v 1+u 1*v 0, u 0*v 2+u 1*v 1+u 2*v 0, u 0*v 3+u 1*v 2+u 2*v 1+u 3*v 0, u 0*v 4+u 1*v 3+u 2*v 2+u 3*v 1+u 4*v 0, u 0*v 5+u 1*v 4+u 2*v 3+u 3*v 2+u 4*v 1+u 5*v 0, u 0*v 6+u 1*v 5+u 2*v 4+u 3*v 3+u 4*v 2+u 5*v 1+u 6*v 0, u 0*v 7+u 1*v 6+u 2*v 5+u 3*v 4+u 4*v 3+u 5*v 2+u 6*v 1+u 7*v 0, u 0*v 8+u 1*v 7+u 2*v 6+u 3*v 5+u 4*v 4+u 5*v 3+u 6*v 2+u 7*v 1+u 8*v 0, u 0*v 9+u 1*v 8+u 2*v 7+u 3*v 6+u 4*v 5+u 5*v 4+u 6*v 3+u 7*v 2+u 8*v 1+u 9*v 0, u 0*v 10+u 1*v 9+u 2*v 8+u 3*v 7+u 4*v 6+u 5*v 5+u 6*v 4+u 7*v 3+u 8*v 2+u 9*v 1+u 10*v 0, u 0*v 11+u 1*v 10+u 2*v 9+u 3*v 8+u 4*v 7+u 5*v 6+u 6*v 5+u 7*v 4+u 8*v 3+u 9*v 2+u 10*v 1+u 11*v 0, u 1*v 11+u 2*v 10+u 3*v 9+u 4*v 8+u 5*v 7+u 6*v 6+u 7*v 5+u 8*v 4+u 9*v 3+u 10*v 2+u 11*v 1, u 2*v 11+u 3*v 10+u 4*v 9+u 5*v 8+u 6*v 7+u 7*v 6+u 8*v 5+u 9*v 4+u 10*v 3+u 11*v 2, u 3*v 11+u 4*v 10+u 5*v 9+u 6*v 8+u 7*v 7+u 8*v 6+u 9*v 5+u 10*v 4+u 11*v 3, u 4*v 11+u 5*v 10+u 6*v 9+u 7*v 8+u 8*v 7+u 9*v 6+u 10*v 5+u 11*v 4, u 5*v 11+u 6*v 10+u 7*v 9+u 8*v 8+u 9*v 7+u 10*v 6+u 11*v 5, u 6*v 11+u 7*v 10+u 8*v 9+u 9*v 8+u 10*v 7+u 11*v 6, u 7*v 11+u 8*v 10+u 9*v 9+u 10*v 8+u 11*v 7, u 8*v 11+u 9*v 10+u 10*v 9+u 11*v 8, u 9*v 11+u 10*v 10+u 11*v 9, u 10*v 11+u 11*v 10, u 11*v 11]

/-- Linear reduction: coefficient 12 adds to all twelve low coefficients;
degrees 13..22 wrap around since zeta^13=1. -/
def phi13Mul (u v : Fin 12 → ZMod 2) : Fin 12 → ZMod 2 :=
  let c:=phi13Convolution u v
  ![c 0+c 12+c 13, c 1+c 12+c 14, c 2+c 12+c 15, c 3+c 12+c 16, c 4+c 12+c 17, c 5+c 12+c 18, c 6+c 12+c 19, c 7+c 12+c 20, c 8+c 12+c 21, c 9+c 12+c 22, c 10+c 12, c 11+c 12]

variable {K : Type*} [Field K]

def phi13Eval (ι : ZMod 2 →+* K) (ζ : K) (v : Fin 12 → ZMod 2) : K :=
  ι (v 0)+ι (v 1)*ζ+ι (v 2)*ζ^2+ι (v 3)*ζ^3+ι (v 4)*ζ^4+ι (v 5)*ζ^5+ι (v 6)*ζ^6+ι (v 7)*ζ^7+ι (v 8)*ζ^8+ι (v 9)*ζ^9+ι (v 10)*ζ^10+ι (v 11)*ζ^11

def phi13WordVal (ι : ZMod 2 →+* K) (ζ : K) (a : ℕ) : K := phi13Eval ι ζ (phi13Decode a)

theorem phi13_eval_add (ι : ZMod 2 →+* K) (ζ : K) (u v : Fin 12 → ZMod 2) :
    phi13Eval ι ζ (u+v)=phi13Eval ι ζ u+phi13Eval ι ζ v := by
  simp only [phi13Eval, Pi.add_apply, map_add]
  ring

theorem phi13_pow_thirteen [CharP K 2] (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) : ζ^13=1 := by
  have h2 : (1:K)+1=0 := CharTwo.add_self_eq_zero _
  calc
    ζ^13=ζ*ζ^12 := by ring
    _=ζ*(1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) := congrArg (ζ*·) hζ
    _=ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11+ζ^12 := by ring
    _=1 := by rw [hζ]; linear_combination (ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11)*h2

set_option maxHeartbeats 1500000 in
theorem phi13_eval_mul [CharP K 2] (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) (u v : Fin 12 → ZMod 2) :
    phi13Eval ι ζ (phi13Mul u v)=phi13Eval ι ζ u*phi13Eval ι ζ v := by
  let c:=phi13Convolution u v
  have h13:=phi13_pow_thirteen ζ hζ
  have h14 : ζ^14=ζ := by
    calc
      _=ζ^13*ζ^1 := by ring
      _=_ := by simp only [h13,one_mul,pow_one]
  have h15 : ζ^15=ζ^2 := by
    calc
      _=ζ^13*ζ^2 := by ring
      _=_ := by rw [h13,one_mul]
  have h16 : ζ^16=ζ^3 := by
    calc
      _=ζ^13*ζ^3 := by ring
      _=_ := by rw [h13,one_mul]
  have h17 : ζ^17=ζ^4 := by
    calc
      _=ζ^13*ζ^4 := by ring
      _=_ := by rw [h13,one_mul]
  have h18 : ζ^18=ζ^5 := by
    calc
      _=ζ^13*ζ^5 := by ring
      _=_ := by rw [h13,one_mul]
  have h19 : ζ^19=ζ^6 := by
    calc
      _=ζ^13*ζ^6 := by ring
      _=_ := by rw [h13,one_mul]
  have h20 : ζ^20=ζ^7 := by
    calc
      _=ζ^13*ζ^7 := by ring
      _=_ := by rw [h13,one_mul]
  have h21 : ζ^21=ζ^8 := by
    calc
      _=ζ^13*ζ^8 := by ring
      _=_ := by rw [h13,one_mul]
  have h22 : ζ^22=ζ^9 := by
    calc
      _=ζ^13*ζ^9 := by ring
      _=_ := by rw [h13,one_mul]
  calc
    phi13Eval ι ζ (phi13Mul u v)=ι (c 0)+ι (c 1)*ζ+ι (c 2)*ζ^2+ι (c 3)*ζ^3+ι (c 4)*ζ^4+ι (c 5)*ζ^5+ι (c 6)*ζ^6+ι (c 7)*ζ^7+ι (c 8)*ζ^8+ι (c 9)*ζ^9+ι (c 10)*ζ^10+ι (c 11)*ζ^11+ι (c 12)*ζ^12+ι (c 13)*ζ^13+ι (c 14)*ζ^14+ι (c 15)*ζ^15+ι (c 16)*ζ^16+ι (c 17)*ζ^17+ι (c 18)*ζ^18+ι (c 19)*ζ^19+ι (c 20)*ζ^20+ι (c 21)*ζ^21+ι (c 22)*ζ^22 := by
      change ι (c 0+c 12+c 13)+ι (c 1+c 12+c 14)*ζ+ι (c 2+c 12+c 15)*ζ^2+ι (c 3+c 12+c 16)*ζ^3+ι (c 4+c 12+c 17)*ζ^4+ι (c 5+c 12+c 18)*ζ^5+ι (c 6+c 12+c 19)*ζ^6+ι (c 7+c 12+c 20)*ζ^7+ι (c 8+c 12+c 21)*ζ^8+ι (c 9+c 12+c 22)*ζ^9+ι (c 10+c 12)*ζ^10+ι (c 11+c 12)*ζ^11=_
      rw [hζ,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22]
      simp only [map_add]
      ring
    _ = phi13Eval ι ζ u*phi13Eval ι ζ v := by
      change ι (u 0*v 0)+ι (u 0*v 1+u 1*v 0)*ζ+ι (u 0*v 2+u 1*v 1+u 2*v 0)*ζ^2+ι (u 0*v 3+u 1*v 2+u 2*v 1+u 3*v 0)*ζ^3+ι (u 0*v 4+u 1*v 3+u 2*v 2+u 3*v 1+u 4*v 0)*ζ^4+ι (u 0*v 5+u 1*v 4+u 2*v 3+u 3*v 2+u 4*v 1+u 5*v 0)*ζ^5+ι (u 0*v 6+u 1*v 5+u 2*v 4+u 3*v 3+u 4*v 2+u 5*v 1+u 6*v 0)*ζ^6+ι (u 0*v 7+u 1*v 6+u 2*v 5+u 3*v 4+u 4*v 3+u 5*v 2+u 6*v 1+u 7*v 0)*ζ^7+ι (u 0*v 8+u 1*v 7+u 2*v 6+u 3*v 5+u 4*v 4+u 5*v 3+u 6*v 2+u 7*v 1+u 8*v 0)*ζ^8+ι (u 0*v 9+u 1*v 8+u 2*v 7+u 3*v 6+u 4*v 5+u 5*v 4+u 6*v 3+u 7*v 2+u 8*v 1+u 9*v 0)*ζ^9+ι (u 0*v 10+u 1*v 9+u 2*v 8+u 3*v 7+u 4*v 6+u 5*v 5+u 6*v 4+u 7*v 3+u 8*v 2+u 9*v 1+u 10*v 0)*ζ^10+ι (u 0*v 11+u 1*v 10+u 2*v 9+u 3*v 8+u 4*v 7+u 5*v 6+u 6*v 5+u 7*v 4+u 8*v 3+u 9*v 2+u 10*v 1+u 11*v 0)*ζ^11+ι (u 1*v 11+u 2*v 10+u 3*v 9+u 4*v 8+u 5*v 7+u 6*v 6+u 7*v 5+u 8*v 4+u 9*v 3+u 10*v 2+u 11*v 1)*ζ^12+ι (u 2*v 11+u 3*v 10+u 4*v 9+u 5*v 8+u 6*v 7+u 7*v 6+u 8*v 5+u 9*v 4+u 10*v 3+u 11*v 2)*ζ^13+ι (u 3*v 11+u 4*v 10+u 5*v 9+u 6*v 8+u 7*v 7+u 8*v 6+u 9*v 5+u 10*v 4+u 11*v 3)*ζ^14+ι (u 4*v 11+u 5*v 10+u 6*v 9+u 7*v 8+u 8*v 7+u 9*v 6+u 10*v 5+u 11*v 4)*ζ^15+ι (u 5*v 11+u 6*v 10+u 7*v 9+u 8*v 8+u 9*v 7+u 10*v 6+u 11*v 5)*ζ^16+ι (u 6*v 11+u 7*v 10+u 8*v 9+u 9*v 8+u 10*v 7+u 11*v 6)*ζ^17+ι (u 7*v 11+u 8*v 10+u 9*v 9+u 10*v 8+u 11*v 7)*ζ^18+ι (u 8*v 11+u 9*v 10+u 10*v 9+u 11*v 8)*ζ^19+ι (u 9*v 11+u 10*v 10+u 11*v 9)*ζ^20+ι (u 10*v 11+u 11*v 10)*ζ^21+ι (u 11*v 11)*ζ^22=_
      simp only [phi13Eval,map_add,map_mul]
      ring

theorem phi13Word_one (ι : ZMod 2 →+* K) (ζ : K) : phi13WordVal ι ζ 1=1 := by
  change ι (1)+ι (0)*ζ+ι (0)*ζ^2+ι (0)*ζ^3+ι (0)*ζ^4+ι (0)*ζ^5+ι (0)*ζ^6+ι (0)*ζ^7+ι (0)*ζ^8+ι (0)*ζ^9+ι (0)*ζ^10+ι (0)*ζ^11=1
  simp

theorem phi13_add_words (ι : ZMod 2 →+* K) (ζ : K) (a b c : ℕ)
    (h : ∀ i : Fin 12, phi13Decode c i=(phi13Decode a+phi13Decode b) i) :
    phi13WordVal ι ζ a+phi13WordVal ι ζ b=phi13WordVal ι ζ c := by
  unfold phi13WordVal
  rw [←phi13_eval_add,←funext h]

theorem phi13_mul_words [CharP K 2] (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) (a b c : ℕ)
    (h : ∀ i : Fin 12, phi13Decode c i=phi13Mul (phi13Decode a) (phi13Decode b) i) :
    phi13WordVal ι ζ a*phi13WordVal ι ζ b=phi13WordVal ι ζ c := by
  unfold phi13WordVal
  rw [←phi13_eval_mul ι ζ hζ,←funext h]

theorem phi13_ne_words [CharP K 2] (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) (a b c t : ℕ)
    (hadd : ∀ i : Fin 12, phi13Decode c i=(phi13Decode a+phi13Decode b) i)
    (hmul : ∀ i : Fin 12, phi13Decode 1 i=phi13Mul (phi13Decode c) (phi13Decode t) i) :
    phi13WordVal ι ζ a≠phi13WordVal ι ζ b := by
  intro he
  have hz := phi13_add_words ι ζ a b c hadd
  rw [he,CharTwo.add_self_eq_zero] at hz
  have h1 := phi13_mul_words ι ζ hζ c t 1 hmul
  rw [←hz,zero_mul,phi13Word_one] at h1
  exact zero_ne_one h1

end

end MathFleet.W23.A401119
