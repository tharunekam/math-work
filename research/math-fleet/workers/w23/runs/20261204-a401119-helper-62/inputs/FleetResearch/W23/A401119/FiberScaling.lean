import OMAStatements.S_oeis_a401119
import Mathlib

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

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

def kasamiExponent (k : ℕ) : ℕ :=
  2 ^ (2 * k) - 2 ^ k + 1

theorem kasami_exponent_positive (k : ℕ) : 0 < kasamiExponent k := by
  unfold kasamiExponent
  omega

theorem kasami_exponent_add (k : ℕ) :
    kasamiExponent k + 2 ^ k = 2 ^ (2 * k) + 1 := by
  have hle : 2 ^ k ≤ 2 ^ (2 * k) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 2 * k)
  unfold kasamiExponent
  omega

end

end

section

open OMA.S_oeis_a401119
open scoped BigOperators

theorem additive_agreement_pair_bound {K : Type*} [Field K] [CharP K 2]
    [Fintype K] [DecidableEq K] (f : K → K) (L : K →+ K) (s : Finset K) (D : ℕ)
    (hag : ∀ x ∈ s, f x = L x)
    (hD : ∀ a : K, a ≠ 0 →
      (Finset.univ.filter (fun x : K => f (x + a) + f x = L a)).card ≤ D) :
    s.card * (s.card - 1) ≤ (Fintype.card K - 1) * D := by
  let inc : K × K → K := fun p => p.1 + p.2
  let T : Finset K := Finset.univ.erase 0
  have hmaps : Set.MapsTo inc (s.offDiag : Set (K × K)) (T : Set K) := by
    intro p hp
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hz
    change p.1 + p.2 = 0 at hz
    exact (Finset.mem_offDiag.mp hp).2.2 (CharTwo.add_eq_zero.mp hz)
  have hcount (a : K) :
      (s.offDiag.filter (fun p => inc p = a)).card ≤
        (Finset.univ.filter (fun x : K => f (x + a) + f x = L a)).card := by
    apply Finset.card_le_card_of_injOn (fun p : K × K => p.1)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp hp
      change x + y = a at he
      subst a
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change f (x + (x + y)) + f x = L (x + y)
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, hag y hy, hag x hx, map_add]
      exact add_comm _ _
    · rintro ⟨x,y⟩ hp ⟨w,z⟩ hq hfirst
      change x = w at hfirst
      subst w
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp hq).2
      change x + y = a at h1
      change x + z = a at h2
      exact Prod.ext rfl (add_left_cancel (h1.trans h2.symm))
  calc
    s.card * (s.card - 1) = s.offDiag.card := by
      rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
    _ = ∑ a ∈ T, (s.offDiag.filter (fun p => inc p = a)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _a ∈ T, D := Finset.sum_le_sum fun a ha =>
      (hcount a).trans (hD a (Finset.mem_erase.mp ha).1)
    _ = (Fintype.card K - 1) * D := by
      simp [T]

theorem power_additive_agreement_sieve {n d : ℕ} (hn : 0 < n)
    (L : GaloisField 2 n →+ GaloisField 2 n) (s : Finset (GaloisField 2 n))
    (hag : ∀ x ∈ s, x ^ d = L x) :
    s.card * (s.card - 1) ≤ (2 ^ n - 1) * diffUnif n d := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hD (a : GaloisField 2 n) (ha : a ≠ 0) :
      (Finset.univ.filter (fun x : GaloisField 2 n => (x + a)^d + x^d = L a)).card ≤
        diffUnif n d := by
    let t := Finset.univ.filter (fun x : GaloisField 2 n => (x + a)^d + x^d = L a)
    have heq : (t : Set (GaloisField 2 n)) = differenceFiber d a (L a) := by
      ext x
      simp [t, differenceFiber]
    calc
      t.card = (t : Set (GaloisField 2 n)).ncard := (Set.ncard_coe_finset t).symm
      _ = (differenceFiber d a (L a)).ncard := congrArg Set.ncard heq
      _ ≤ diffUnif n d := ncard_differenceFiber_le_diffUnif n d a (L a) ha
  have hh := additive_agreement_pair_bound (fun x : GaloisField 2 n => x^d) L s
    (diffUnif n d) hag hD
  simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn.ne'] using hh

theorem power_agreement_finset {K : Type*} [Field K] [Finite K]
    {g d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hg : g ∣ Nat.card K - 1) (hde : Nat.ModEq g d e) :
    ∃ s : Finset K, s.card = g + 1 ∧ ∀ x ∈ s, x ^ d = x ^ e := by
  classical
  obtain ⟨v, hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  have hgo : g ∣ orderOf v := by rwa [hv, Nat.card_units]
  have hnz : orderOf v ≠ 0 := by rw [hv]; exact Nat.card_pos.ne'
  let H := Subgroup.zpowers (v ^ (orderOf v / g))
  have hcardH : Nat.card H = g := by
    change Nat.card (Subgroup.zpowers (v ^ (orderOf v / g))) = g
    rw [Nat.card_zpowers, orderOf_pow_orderOf_div hnz hgo]
  let : Fintype H := Fintype.ofFinite H
  let f : H → K := fun u => ((u : Kˣ) : K)
  have hf : Function.Injective f := fun u v h => Subtype.ext (Units.ext h)
  have hzero : (0 : K) ∉ Finset.univ.image f := by
    intro h
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
    exact (u : Kˣ).ne_zero hu
  refine ⟨insert 0 (Finset.univ.image f), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzero, Finset.card_image_of_injective _ hf,
      Finset.card_univ, ← Nat.card_eq_fintype_card, hcardH]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [zero_pow hd, zero_pow he]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      have hup : u ^ g = 1 := by rw [← hcardH]; exact pow_card_eq_one'
      have hu := pow_eq_pow_of_modEq hde hup
      have hu' := congrArg (fun y : H => ((y : Kˣ) : K)) hu
      simpa only [f, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] using hu'

theorem frobenius_agreement_divisor_sieve {n d g : ℕ} (hn : 0 < n) (hd : d ≠ 0)
    (i : ℕ) (hg : g ∣ 2 ^ n - 1) (hde : Nat.ModEq g d (2 ^ i)) :
    (g + 1) * g ≤ (2 ^ n - 1) * diffUnif n d := by
  have hcard : Nat.card (GaloisField 2 n) = 2 ^ n := GaloisField.card 2 n hn.ne'
  obtain ⟨s, hs, hag⟩ := power_agreement_finset (K := GaloisField 2 n) hd
    (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0)) (hcard.symm ▸ hg) hde
  let L := (iterateFrobenius (GaloisField 2 n) 2 i).toAddMonoidHom
  have hl (x : GaloisField 2 n) : L x = x^(2^i) := iterateFrobenius_def ..
  have hh := power_additive_agreement_sieve hn L s (fun x hx => (hag x hx).trans (hl x).symm)
  simpa only [hs, Nat.add_sub_cancel] using hh

theorem frobenius_agreement_gcd_sieve {n d : ℕ} (hn : 0 < n) (hd : d ≠ 0) (i : ℕ) :
    let g := Nat.gcd (max d (2 ^ i) - min d (2 ^ i)) (2 ^ n - 1)
    (g + 1) * g ≤ (2 ^ n - 1) * diffUnif n d := by
  let g := Nat.gcd (max d (2 ^ i) - min d (2 ^ i)) (2 ^ n - 1)
  have hdiff : g ∣ max d (2 ^ i) - min d (2 ^ i) := Nat.gcd_dvd_left _ _
  have hmod : Nat.ModEq g d (2 ^ i) := by
    rcases le_total d (2 ^ i) with h | h
    · exact (Nat.modEq_iff_dvd' h).mpr (by simpa only [max_eq_right h, min_eq_left h] using hdiff)
    · exact ((Nat.modEq_iff_dvd' h).mpr (by simpa only [max_eq_left h, min_eq_right h] using hdiff)).symm
  exact frobenius_agreement_divisor_sieve hn hd i (Nat.gcd_dvd_right _ _) hmod

theorem frobenius_agreement_exclusion {n d : ℕ} (hn : 0 < n) (hd : d ≠ 0) (i : ℕ)
    (hbig : let g := Nat.gcd (max d (2 ^ i) - min d (2 ^ i)) (2 ^ n - 1)
      (2 ^ n - 1) * 4 < (g + 1) * g) : diffUnif n d ≠ 4 := by
  intro h
  have hs := frobenius_agreement_gcd_sieve hn hd i
  rw [h] at hs
  exact (Nat.not_lt_of_ge hs) hbig

theorem agreement_sieve_dimension_twenty_eight : 666 ≤ diffUnif 28 12259273 := by
  have h := frobenius_agreement_divisor_sieve (n := 28) (d := 12259273) (g := 422733)
    (by decide) (by decide) 4 (by decide) (by decide)
  change 178703612022 ≤ 268435455 * diffUnif 28 12259273 at h
  omega

theorem agreement_sieve_dimension_thirty_two : 66052 ≤ diffUnif 32 2155839359 := by
  have h := frobenius_agreement_divisor_sieve (n := 32) (d := 2155839359) (g := 16843009)
    (by decide) (by decide) 24 (by decide) (by decide)
  change 283686969017090 ≤ 4294967295 * diffUnif 32 2155839359 at h
  omega

end

section

open OMA.S_oeis_a401119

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

end

section

open OMA.S_oeis_a401119

theorem diffUnif_eq_of_frobenius_or_inverse_residue {t d r j : ℕ} (ht : 2 ≤ t)
    (hd : d ≠ 0) (hr : r ≠ 0) (hj : j < t)
    (h : d = (2 ^ j * r) % (2 ^ t - 1) ∨
      (d * r) % (2 ^ t - 1) = 2 ^ j) : diffUnif t d = diffUnif t r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod t r j (by omega) hr hd
  · have hfour : 4 ≤ 2 ^ t := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have hone : 2 ^ t % (2 ^ t - 1) = 1 := by
      have hp : Nat.ModEq (2 ^ t - 1) (2 ^ t) 1 := Nat.modEq_sub (by omega)
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ t - 1)] using hp
    have hm : (d * (2 ^ (t - j) * r)) % (2 ^ t - 1) = 1 := by
      calc
        _ = ((d * r) * 2 ^ (t - j)) % (2 ^ t - 1) := by ac_rfl
        _ = (((d * r) % (2 ^ t - 1)) * 2 ^ (t - j)) % (2 ^ t - 1) :=
          (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h, ← pow_add, show j + (t - j) = t by omega, hone]
    exact (diffUnif_eq_of_mod_inverse t d (2 ^ (t - j) * r) (by omega) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr) hm).trans
        (diffUnif_frobenius t r (t - j))

theorem witness_lifts_through_subfield_symmetries {t n d r j w : ℕ}
    (ht : 2 ≤ t) (hn : n ≠ 0) (htn : t ∣ n) (hd : d ≠ 0)
    (hdmod : d % (2 ^ t - 1) ≠ 0) (hr : r ≠ 0) (hj : j < t)
    (hc : d % (2 ^ t - 1) = (2 ^ j * r) % (2 ^ t - 1) ∨
      ((d % (2 ^ t - 1)) * r) % (2 ^ t - 1) = 2 ^ j) (hw : w ≤ diffUnif t r) :
    w ≤ diffUnif n d := by
  have hsym := diffUnif_eq_of_frobenius_or_inverse_residue ht hdmod hr hj hc
  have hsub := diffUnif_subfield_mod_le (by omega : t ≠ 0) hn htn d hd hdmod
  rw [hsym] at hsub
  exact hw.trans hsub

theorem finite_fiber_excludes_congruence_class {t n d r j : ℕ}
    (ht : 2 ≤ t) (hn : n ≠ 0) (htn : t ∣ n) (hd : d ≠ 0)
    (hdmod : d % (2 ^ t - 1) ≠ 0) (hr : r ≠ 0) (hj : j < t)
    (hc : d % (2 ^ t - 1) = (2 ^ j * r) % (2 ^ t - 1) ∨
      ((d % (2 ^ t - 1)) * r) % (2 ^ t - 1) = 2 ^ j)
    (b : GaloisField 2 t) (hw : 6 ≤ (differenceFiber r 1 b).ncard) :
    6 ≤ diffUnif n d :=
  witness_lifts_through_subfield_symmetries ht hn htn hd hdmod hr hj hc
    (hw.trans (ncard_differenceFiber_le_diffUnif t r 1 b one_ne_zero))

end

end MathFleet.W23.A401119
