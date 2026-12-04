import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PhaseArithmetic
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). General simultaneous CRT phases and the unconditional three-seed restriction for every dimension divisible by 24. Unreferenced lemmas are absent; each present declaration is individually guarded. -/

namespace MathFleet.W23.A401119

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

variable {K : Type*} [Field K] [CharP K 2]

theorem kasami_thirteen_derivative_polynomial (x : K) :
    (x + 1) ^ 13 + x ^ 13 =
      (x ^ 2 + x) ^ 4 * (x ^ 2 + x) ^ 2 + (x ^ 2 + x) ^ 4 * (x ^ 2 + x) +
        (x ^ 2 + x) ^ 2 + (x ^ 2 + x) + 1 := by
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  linear_combination (x ^ 13 + 6 * x ^ 12 + 36 * x ^ 11 + 135 * x ^ 10 + 345 * x ^ 9 + 631 * x ^ 8 + 850 * x ^ 7 + 855 * x ^ 6 + 643 * x ^ 5 + 357 * x ^ 4 + 142 * x ^ 3 + 38 * x ^ 2 + 6 * x) * hchar

theorem kasami_six_fiber_certificate [Finite K] (b t : K)
    (hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0) (ht : t ^ 2 + t = b) :
    6 ≤ (differenceFiber 13 (1 : K) (b ^ 2)).ncard := by
  classical
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hneq {x y c : K} (h : (x - y) * c = 1) : x ≠ y := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hD0 : ((t) + 1) ^ 13 + (t) ^ 13 = b ^ 2 := by
    have hz : (t) ^ 2 + (t) = (b) := by
      linear_combination (1) * ht
    have hz4 : (b) ^ 4 = (b ^ 3 + b ^ 2 + b + 1) := by
      calc
        (b) ^ 4 = ((b) ^ 2) ^ 2 := by ring
        _ = (b ^ 2) ^ 2 := by rfl
        _ = (b ^ 3 + b ^ 2 + b + 1) := by
          linear_combination (1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4]
    linear_combination (b + 1) * hb
  have hD1 : ((t + 1) + 1) ^ 13 + (t + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD0
  have hD2 : ((t + b ^ 4) + 1) ^ 13 + (t + b ^ 4) ^ 13 = b ^ 2 := by
    have hz : (t + b ^ 4) ^ 2 + (t + b ^ 4) = (b ^ 2 + 1) := by
      linear_combination (1) * ht + (2 * t + b ^ 4 - b ^ 3 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t - t - b ^ 2 - 1) * hchar
    have hz2 : (b ^ 2 + 1) ^ 2 = (b ^ 3 + b ^ 2 + b) := by
      linear_combination (1) * hb + (-b ^ 3 - b) * hchar
    have hz4 : (b ^ 2 + 1) ^ 4 = (b ^ 3 + 1) := by
      calc
        (b ^ 2 + 1) ^ 4 = ((b ^ 2 + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 3 + b ^ 2 + b) ^ 2 := by rw [hz2]
        _ = (b ^ 3 + 1) := by
          linear_combination (b ^ 2 + b + 1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 2 + b - 1) * hb + (b ^ 3 + b ^ 2 + b + 2) * hchar
  have hD3 : ((t + b ^ 4 + 1) + 1) ^ 13 + (t + b ^ 4 + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD2
  have hD4 : ((b ^ 2 * t + b ^ 3) + 1) ^ 13 + (b ^ 2 * t + b ^ 3) ^ 13 = b ^ 2 := by
    have hz : (b ^ 2 * t + b ^ 3) ^ 2 + (b ^ 2 * t + b ^ 3) = (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) := by
      linear_combination (b ^ 4) * ht + (2 * b * t - 3 * t + b ^ 2 - 1) * hb + (b ^ 2 * t + t) * hchar
    have hz2 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2 = (b ^ 2 * t + b * t + t + b ^ 3 + 1) := by
      linear_combination (b ^ 6 + 2 * b ^ 4 + 2 * b ^ 3 + b ^ 2 + 2 * b + 1) * ht + (b ^ 2 * t - b * t + 2 * t + b ^ 3 + b + 2) * hb + (-b ^ 2 * t - t - b ^ 3 - 1) * hchar
    have hz4 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = (b ^ 3 * t + b * t + b ^ 3) := by
      calc
        (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = ((b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 2 * t + b * t + t + b ^ 3 + 1) ^ 2 := by rw [hz2]
        _ = (b ^ 3 * t + b * t + b ^ 3) := by
          linear_combination (b ^ 4 + 2 * b ^ 3 + 3 * b ^ 2 + 2 * b + 1) * ht + (2 * b * t - t + b ^ 2 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t + t + b ^ 3) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 6 + b ^ 5 + 3 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + 2 * b) * ht + (2 * b ^ 2 * t - 2 * b * t + 2 * t + b ^ 3 + 2 * b ^ 2 + 1) * hb + (-b ^ 2 * t + b * t + b ^ 3 - b ^ 2 + 1) * hchar
  have hD5 : ((b ^ 2 * t + b ^ 3 + 1) + 1) ^ 13 + (b ^ 2 * t + b ^ 3 + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD4
  have h01 : (t) ≠ (t + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h02 : (t) ≠ (t + b ^ 4) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h03 : (t) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (-1) * hchar
  have h04 : (t) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h05 : (t) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (-b ^ 2 * t - b * t - t + b ^ 2 + b - 1) * hchar
  have h12 : (t + 1) ≠ (t + b ^ 4) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (b ^ 3 + b) * hchar
  have h13 : (t + 1) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h14 : (t + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (b ^ 2 + b) * hchar
  have h15 : (t + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h23 : (t + b ^ 4) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h24 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h25 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-2 * b ^ 2 * t - t - b ^ 3 - b - 2) * hchar
  have h34 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-b ^ 2 * t - t - b - 1) * hchar
  have h35 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h45 : (b ^ 2 * t + b ^ 3) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have hnot0 : (t) ∉ ({(t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h01, h02, h03, h04, h05⟩
  have hnot1 : (t + 1) ∉ ({(t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have hnot2 : (t + b ^ 4) ∉ ({(t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h23, h24, h25⟩
  have hnot3 : (t + b ^ 4 + 1) ∉ ({(b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem hnot0, Set.ncard_insert_of_notMem hnot1, Set.ncard_insert_of_notMem hnot2, Set.ncard_insert_of_notMem hnot3, Set.ncard_pair h45]
  have hsub : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) ⊆ differenceFiber 13 1 (b ^ 2) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hD0
    · exact hD1
    · exact hD2
    · exact hD3
    · exact hD4
    · exact hD5
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

theorem exists_nontrivial_fifth_root_256 :
    ∃ b : GaloisField 2 8, b ≠ 1 ∧ b ^ 5 = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdiv : 5 ∣ Nat.card (GaloisField 2 8)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 8 (by decide : (8 : ℕ) ≠ 0)]
    decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 8)ˣ) 5 hdiv
  refine ⟨(u : GaloisField 2 8), ?_, ?_⟩
  · intro h
    have h1 : u = 1 := Units.ext h
    simp [h1] at hu
  · have h5 : u ^ 5 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 8)ˣ => (v : GaloisField 2 8)) h5
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

theorem six_le_diffUnif_eight_thirteen : 6 ≤ diffUnif 8 13 := by
  obtain ⟨b, hb1, hb5⟩ := exists_nontrivial_fifth_root_256
  have hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 := by
    have h : (b - 1) * (b ^ 4 + b ^ 3 + b ^ 2 + b + 1) = 0 := by
      calc
        _ = b ^ 5 - 1 := by ring
        _ = 0 := by rw [hb5, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hb1)
  have hfixed : b ^ (2 ^ 4) = b := by
    calc
      _ = (b ^ 5) ^ 3 * b := by ring
      _ = b := by rw [hb5, one_pow, one_mul]
  obtain ⟨t, ht⟩ := (galoisField_artinSchreier_iff (n := 8) (by decide) b).mpr
    (asTraceSum_double_of_fixed (m := 4) hfixed)
  exact (kasami_six_fiber_certificate b t hb ht).trans
    (ncard_differenceFiber_le_diffUnif 8 13 1 (b ^ 2) one_ne_zero)

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_341 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^341+x^341=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 4082)^1=V 4082 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 4082 4082 4082 2129 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 4082 2129 2129 3326 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_5 := phi13_pow_step ι ζ hζ 4082 3326 4082 372 4 1 p0_4 p0_1 (by decide +kernel)
  have p0_10 := phi13_pow_step ι ζ hζ 4082 372 372 2791 5 5 p0_5 p0_5 (by decide +kernel)
  have p0_20 := phi13_pow_step ι ζ hζ 4082 2791 2791 2504 10 10 p0_10 p0_10 (by decide +kernel)
  have p0_21 := phi13_pow_step ι ζ hζ 4082 2504 4082 1103 20 1 p0_20 p0_1 (by decide +kernel)
  have p0_42 := phi13_pow_step ι ζ hζ 4082 1103 1103 3882 21 21 p0_21 p0_21 (by decide +kernel)
  have p0_84 := phi13_pow_step ι ζ hζ 4082 3882 3882 1772 42 42 p0_42 p0_42 (by decide +kernel)
  have p0_85 := phi13_pow_step ι ζ hζ 4082 1772 4082 2379 84 1 p0_84 p0_1 (by decide +kernel)
  have p0_170 := phi13_pow_step ι ζ hζ 4082 2379 2379 3506 85 85 p0_85 p0_85 (by decide +kernel)
  have p0_340 := phi13_pow_step ι ζ hζ 4082 3506 3506 1934 170 170 p0_170 p0_170 (by decide +kernel)
  have p0_341 := phi13_pow_step ι ζ hζ 4082 1934 4082 1536 340 1 p0_340 p0_1 (by decide +kernel)
  have p1_1 : (V 4083)^1=V 4083 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 4083 4083 4083 2128 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 4083 2128 2128 3327 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_5 := phi13_pow_step ι ζ hζ 4083 3327 4083 633 4 1 p1_4 p1_1 (by decide +kernel)
  have p1_10 := phi13_pow_step ι ζ hζ 4083 633 633 2718 5 5 p1_5 p1_5 (by decide +kernel)
  have p1_20 := phi13_pow_step ι ζ hζ 4083 2718 2718 886 10 10 p1_10 p1_10 (by decide +kernel)
  have p1_21 := phi13_pow_step ι ζ hζ 4083 886 4083 2092 20 1 p1_20 p1_1 (by decide +kernel)
  have p1_42 := phi13_pow_step ι ζ hζ 4083 2092 2092 1616 21 21 p1_21 p1_21 (by decide +kernel)
  have p1_84 := phi13_pow_step ι ζ hζ 4083 1616 1616 3679 42 42 p1_42 p1_42 (by decide +kernel)
  have p1_85 := phi13_pow_step ι ζ hζ 4083 3679 4083 854 84 1 p1_84 p1_1 (by decide +kernel)
  have p1_170 := phi13_pow_step ι ζ hζ 4083 854 854 3779 85 85 p1_85 p1_85 (by decide +kernel)
  have p1_340 := phi13_pow_step ι ζ hζ 4083 3779 3779 3416 170 170 p1_170 p1_170 (by decide +kernel)
  have p1_341 := phi13_pow_step ι ζ hζ 4083 3416 4083 1777 340 1 p1_340 p1_1 (by decide +kernel)
  have p2_1 : (V 2926)^1=V 2926 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 2926 2926 2926 2435 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 2926 2435 2435 527 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_5 := phi13_pow_step ι ζ hζ 2926 527 2926 2096 4 1 p2_4 p2_1 (by decide +kernel)
  have p2_10 := phi13_pow_step ι ζ hζ 2926 2096 2096 1792 5 5 p2_5 p2_5 (by decide +kernel)
  have p2_20 := phi13_pow_step ι ζ hζ 2926 1792 1792 168 10 10 p2_10 p2_10 (by decide +kernel)
  have p2_21 := phi13_pow_step ι ζ hζ 2926 168 2926 404 20 1 p2_20 p2_1 (by decide +kernel)
  have p2_42 := phi13_pow_step ι ζ hζ 2926 404 404 282 21 21 p2_21 p2_21 (by decide +kernel)
  have p2_84 := phi13_pow_step ι ζ hζ 2926 282 282 332 42 42 p2_42 p2_42 (by decide +kernel)
  have p2_85 := phi13_pow_step ι ζ hζ 2926 332 2926 774 84 1 p2_84 p2_1 (by decide +kernel)
  have p2_170 := phi13_pow_step ι ζ hζ 2926 774 774 60 85 85 p2_85 p2_85 (by decide +kernel)
  have p2_340 := phi13_pow_step ι ζ hζ 2926 60 60 1360 170 170 p2_170 p2_170 (by decide +kernel)
  have p2_341 := phi13_pow_step ι ζ hζ 2926 1360 2926 1466 340 1 p2_340 p2_1 (by decide +kernel)
  have p3_1 : (V 2927)^1=V 2927 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 2927 2927 2927 2434 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 2927 2434 2434 526 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_5 := phi13_pow_step ι ζ hζ 2927 526 2927 336 4 1 p3_4 p3_1 (by decide +kernel)
  have p3_10 := phi13_pow_step ι ζ hζ 2927 336 336 3831 5 5 p3_5 p3_5 (by decide +kernel)
  have p3_20 := phi13_pow_step ι ζ hζ 2927 3831 3831 2120 10 10 p3_10 p3_10 (by decide +kernel)
  have p3_21 := phi13_pow_step ι ζ hζ 2927 2120 2927 1416 20 1 p3_20 p3_1 (by decide +kernel)
  have p3_42 := phi13_pow_step ι ζ hζ 2927 1416 1416 202 21 21 p3_21 p3_21 (by decide +kernel)
  have p3_84 := phi13_pow_step ι ζ hζ 2927 202 202 4025 42 42 p3_42 p3_42 (by decide +kernel)
  have p3_85 := phi13_pow_step ι ζ hζ 2927 4025 2927 2813 84 1 p3_84 p3_1 (by decide +kernel)
  have p3_170 := phi13_pow_step ι ζ hζ 2927 2813 2813 2188 85 85 p3_85 p3_85 (by decide +kernel)
  have p3_340 := phi13_pow_step ι ζ hζ 2927 2188 2188 594 170 170 p3_170 p3_170 (by decide +kernel)
  have p3_341 := phi13_pow_step ι ζ hζ 2927 594 2927 1355 340 1 p3_340 p3_1 (by decide +kernel)
  have p4_1 : (V 118)^1=V 118 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 118 118 118 2795 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 118 2795 2795 2456 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_5 := phi13_pow_step ι ζ hζ 118 2456 118 1584 4 1 p4_4 p4_1 (by decide +kernel)
  have p4_10 := phi13_pow_step ι ζ hζ 118 1584 1584 1440 5 5 p4_5 p4_5 (by decide +kernel)
  have p4_20 := phi13_pow_step ι ζ hζ 118 1440 1440 1162 10 10 p4_10 p4_10 (by decide +kernel)
  have p4_21 := phi13_pow_step ι ζ hζ 118 1162 118 83 20 1 p4_20 p4_1 (by decide +kernel)
  have p4_42 := phi13_pow_step ι ζ hζ 118 83 83 3834 21 21 p4_21 p4_21 (by decide +kernel)
  have p4_84 := phi13_pow_step ι ζ hζ 118 3834 3834 2073 42 42 p4_42 p4_42 (by decide +kernel)
  have p4_85 := phi13_pow_step ι ζ hζ 118 2073 118 2884 84 1 p4_84 p4_1 (by decide +kernel)
  have p4_170 := phi13_pow_step ι ζ hζ 118 2884 2884 3527 85 85 p4_85 p4_85 (by decide +kernel)
  have p4_340 := phi13_pow_step ι ζ hζ 118 3527 3527 3424 170 170 p4_170 p4_170 (by decide +kernel)
  have p4_341 := phi13_pow_step ι ζ hζ 118 3424 118 3408 340 1 p4_340 p4_1 (by decide +kernel)
  have p5_1 : (V 119)^1=V 119 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 119 119 119 2794 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 119 2794 2794 2457 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_5 := phi13_pow_step ι ζ hζ 119 2457 119 4063 4 1 p5_4 p5_1 (by decide +kernel)
  have p5_10 := phi13_pow_step ι ζ hζ 119 4063 4063 3072 5 5 p5_5 p5_5 (by decide +kernel)
  have p5_20 := phi13_pow_step ι ζ hζ 119 3072 3072 640 10 10 p5_10 p5_10 (by decide +kernel)
  have p5_21 := phi13_pow_step ι ζ hζ 119 640 119 2681 20 1 p5_20 p5_1 (by decide +kernel)
  have p5_42 := phi13_pow_step ι ζ hζ 119 2681 2681 2206 21 21 p5_21 p5_21 (by decide +kernel)
  have p5_84 := phi13_pow_step ι ζ hζ 119 2206 2206 854 42 42 p5_42 p5_42 (by decide +kernel)
  have p5_85 := phi13_pow_step ι ζ hζ 119 854 119 646 84 1 p5_84 p5_1 (by decide +kernel)
  have p5_170 := phi13_pow_step ι ζ hζ 119 646 646 54 85 85 p5_85 p5_85 (by decide +kernel)
  have p5_340 := phi13_pow_step ι ζ hζ 119 54 54 1300 170 170 p5_170 p5_170 (by decide +kernel)
  have p5_341 := phi13_pow_step ι ζ hζ 119 1300 119 3489 340 1 p5_340 p5_1 (by decide +kernel)
  have a0 : V 4082+1=V 4083 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 4082 1 4083 (by decide +kernel)
  have d0 : (V 4082+1)^341+(V 4082)^341=V 241 := by
    rw [a0]
    change (phi13WordVal ι ζ 4083)^341+(phi13WordVal ι ζ 4082)^341=phi13WordVal ι ζ 241
    rw [p1_341,p0_341]
    exact phi13_add_words ι ζ 1777 1536 241 (by decide +kernel)
  have d1 : (V 4083+1)^341+(V 4083)^341=V 241 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 2926+1=V 2927 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2926 1 2927 (by decide +kernel)
  have d2 : (V 2926+1)^341+(V 2926)^341=V 241 := by
    rw [a2]
    change (phi13WordVal ι ζ 2927)^341+(phi13WordVal ι ζ 2926)^341=phi13WordVal ι ζ 241
    rw [p3_341,p2_341]
    exact phi13_add_words ι ζ 1355 1466 241 (by decide +kernel)
  have d3 : (V 2927+1)^341+(V 2927)^341=V 241 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 118+1=V 119 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 118 1 119 (by decide +kernel)
  have d4 : (V 118+1)^341+(V 118)^341=V 241 := by
    rw [a4]
    change (phi13WordVal ι ζ 119)^341+(phi13WordVal ι ζ 118)^341=phi13WordVal ι ζ 241
    rw [p5_341,p4_341]
    exact phi13_add_words ι ζ 3489 3408 241 (by decide +kernel)
  have d5 : (V 119+1)^341+(V 119)^341=V 241 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 4082,V 4083,V 2926,V 2927,V 118,V 119]
  have hmem (i : Fin 6) : (f i+1)^341+(f i)^341=V 241 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 4083 4082 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 2926 4082 1180 3047 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 2926 4083 1181 919 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 2927 4082 1181 919 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 2927 4083 1180 3047 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 2927 2926 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 118 4082 3972 2740 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 118 4083 3973 769 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 118 2926 2840 1807 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 118 2927 2841 577 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 119 4082 3973 769 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 119 4083 3972 2740 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 119 2926 2841 577 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 119 2927 2840 1807 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 119 118 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 241,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_59 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^59+x^59=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 6)^1=V 6 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 6 6 6 20 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 6 20 6 120 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 6 120 120 2751 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 6 2751 6 124 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 6 124 124 2735 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 6 2735 2735 1655 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_29 := phi13_pow_step ι ζ hζ 6 1655 6 2765 28 1 p0_28 p0_1 (by decide +kernel)
  have p0_58 := phi13_pow_step ι ζ hζ 6 2765 2765 3468 29 29 p0_29 p0_29 (by decide +kernel)
  have p0_59 := phi13_pow_step ι ζ hζ 6 3468 6 3369 58 1 p0_58 p0_1 (by decide +kernel)
  have p1_1 : (V 7)^1=V 7 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 7 7 7 21 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 7 21 7 107 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 7 107 107 3002 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 7 3002 7 3544 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 7 3544 3544 3125 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 7 3125 3125 1937 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_29 := phi13_pow_step ι ζ hζ 7 1937 7 2312 28 1 p1_28 p1_1 (by decide +kernel)
  have p1_58 := phi13_pow_step ι ζ hζ 7 2312 2312 584 29 29 p1_29 p1_29 (by decide +kernel)
  have p1_59 := phi13_pow_step ι ζ hζ 7 584 7 4088 58 1 p1_58 p1_1 (by decide +kernel)
  have p2_1 : (V 264)^1=V 264 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 264 264 264 72 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 264 72 264 2626 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 264 2626 2626 3547 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 264 3547 264 2634 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 264 2634 2634 3483 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 264 3483 3483 975 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_29 := phi13_pow_step ι ζ hζ 264 975 264 3737 28 1 p2_28 p2_1 (by decide +kernel)
  have p2_58 := phi13_pow_step ι ζ hζ 264 3737 3737 995 29 29 p2_29 p2_29 (by decide +kernel)
  have p2_59 := phi13_pow_step ι ζ hζ 264 995 264 1016 58 1 p2_58 p2_1 (by decide +kernel)
  have p3_1 : (V 265)^1=V 265 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 265 265 265 73 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 265 73 265 2819 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 265 2819 2819 557 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 265 557 265 427 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 265 427 427 1103 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 265 1103 1103 3882 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_29 := phi13_pow_step ι ζ hζ 265 3882 265 1023 28 1 p3_28 p3_1 (by decide +kernel)
  have p3_58 := phi13_pow_step ι ζ hζ 265 1023 1023 2688 29 29 p3_29 p3_29 (by decide +kernel)
  have p3_59 := phi13_pow_step ι ζ hζ 265 2688 265 297 58 1 p3_58 p3_1 (by decide +kernel)
  have p4_1 : (V 1056)^1=V 1056 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 1056 1056 1056 1152 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 1056 1152 1056 3947 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 1056 3947 3947 2322 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 1056 2322 1056 2923 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 1056 2923 2923 2450 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 1056 2450 2450 782 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_29 := phi13_pow_step ι ζ hζ 1056 782 1056 1629 28 1 p4_28 p4_1 (by decide +kernel)
  have p4_58 := phi13_pow_step ι ζ hζ 1056 1629 1629 3598 29 29 p4_29 p4_29 (by decide +kernel)
  have p4_59 := phi13_pow_step ι ζ hζ 1056 3598 1056 2032 58 1 p4_58 p4_1 (by decide +kernel)
  have p5_1 : (V 1057)^1=V 1057 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 1057 1057 1057 1153 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 1057 1153 1057 4042 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 1057 4042 4042 3345 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 1057 3345 1057 2718 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 1057 2718 2718 886 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 1057 886 886 2755 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_29 := phi13_pow_step ι ζ hζ 1057 2755 1057 14 28 1 p5_28 p5_1 (by decide +kernel)
  have p5_58 := phi13_pow_step ι ζ hζ 1057 14 14 84 29 29 p5_29 p5_29 (by decide +kernel)
  have p5_59 := phi13_pow_step ι ζ hζ 1057 84 1057 1313 58 1 p5_58 p5_1 (by decide +kernel)
  have a0 : V 6+1=V 7 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 6 1 7 (by decide +kernel)
  have d0 : (V 6+1)^59+(V 6)^59=V 721 := by
    rw [a0]
    change (phi13WordVal ι ζ 7)^59+(phi13WordVal ι ζ 6)^59=phi13WordVal ι ζ 721
    rw [p1_59,p0_59]
    exact phi13_add_words ι ζ 4088 3369 721 (by decide +kernel)
  have d1 : (V 7+1)^59+(V 7)^59=V 721 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 264+1=V 265 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 264 1 265 (by decide +kernel)
  have d2 : (V 264+1)^59+(V 264)^59=V 721 := by
    rw [a2]
    change (phi13WordVal ι ζ 265)^59+(phi13WordVal ι ζ 264)^59=phi13WordVal ι ζ 721
    rw [p3_59,p2_59]
    exact phi13_add_words ι ζ 297 1016 721 (by decide +kernel)
  have d3 : (V 265+1)^59+(V 265)^59=V 721 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 1056+1=V 1057 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 1056 1 1057 (by decide +kernel)
  have d4 : (V 1056+1)^59+(V 1056)^59=V 721 := by
    rw [a4]
    change (phi13WordVal ι ζ 1057)^59+(phi13WordVal ι ζ 1056)^59=phi13WordVal ι ζ 721
    rw [p5_59,p4_59]
    exact phi13_add_words ι ζ 1313 2032 721 (by decide +kernel)
  have d5 : (V 1057+1)^59+(V 1057)^59=V 721 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 6,V 7,V 264,V 265,V 1056,V 1057]
  have hmem (i : Fin 6) : (f i+1)^59+(f i)^59=V 721 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 7 6 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 264 6 270 2673 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 264 7 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 265 6 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 265 7 270 2673 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 265 264 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 1056 6 1062 3878 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 1056 7 1063 1386 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 1056 264 1320 1513 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 1056 265 1321 2040 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 1057 6 1063 1386 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 1057 7 1062 3878 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 1057 264 1321 2040 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 1057 265 1320 1513 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 1057 1056 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 721,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_97 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^97+x^97=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 258)^1=V 258 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 258 258 258 12 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 258 12 258 3096 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 258 3096 3096 960 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_12 := phi13_pow_step ι ζ hζ 258 960 960 4053 6 6 p0_6 p0_6 (by decide +kernel)
  have p0_24 := phi13_pow_step ι ζ hζ 258 4053 4053 3140 12 12 p0_12 p0_12 (by decide +kernel)
  have p0_48 := phi13_pow_step ι ζ hζ 258 3140 3140 3439 24 24 p0_24 p0_24 (by decide +kernel)
  have p0_96 := phi13_pow_step ι ζ hζ 258 3439 3439 2338 48 48 p0_48 p0_48 (by decide +kernel)
  have p0_97 := phi13_pow_step ι ζ hζ 258 2338 258 4082 96 1 p0_96 p0_1 (by decide +kernel)
  have p1_1 : (V 259)^1=V 259 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 259 259 259 13 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 259 13 259 3351 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 259 3351 3351 925 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_12 := phi13_pow_step ι ζ hζ 259 925 925 379 6 6 p1_6 p1_6 (by decide +kernel)
  have p1_24 := phi13_pow_step ι ζ hζ 259 379 379 2738 12 12 p1_12 p1_12 (by decide +kernel)
  have p1_48 := phi13_pow_step ι ζ hζ 259 2738 2738 1830 24 24 p1_24 p1_24 (by decide +kernel)
  have p1_96 := phi13_pow_step ι ζ hζ 259 1830 1830 1212 48 48 p1_48 p1_48 (by decide +kernel)
  have p1_97 := phi13_pow_step ι ζ hζ 259 1212 259 3614 96 1 p1_96 p1_1 (by decide +kernel)
  have p2_1 : (V 3074)^1=V 3074 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 3074 3074 3074 644 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 3074 644 3074 2566 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 3074 2566 2566 564 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_12 := phi13_pow_step ι ζ hζ 3074 564 564 1328 6 6 p2_6 p2_6 (by decide +kernel)
  have p2_24 := phi13_pow_step ι ζ hζ 3074 1328 1328 1416 12 12 p2_12 p2_12 (by decide +kernel)
  have p2_48 := phi13_pow_step ι ζ hζ 3074 1416 1416 202 24 24 p2_24 p2_24 (by decide +kernel)
  have p2_96 := phi13_pow_step ι ζ hζ 3074 202 202 4025 48 48 p2_48 p2_48 (by decide +kernel)
  have p2_97 := phi13_pow_step ι ζ hζ 3074 4025 3074 3732 96 1 p2_96 p2_1 (by decide +kernel)
  have p3_1 : (V 3075)^1=V 3075 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 3075 3075 3075 645 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 3075 645 3075 1153 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 3075 1153 1153 131 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_12 := phi13_pow_step ι ζ hζ 3075 131 131 7 6 6 p3_6 p3_6 (by decide +kernel)
  have p3_24 := phi13_pow_step ι ζ hζ 3075 7 7 21 12 12 p3_12 p3_12 (by decide +kernel)
  have p3_48 := phi13_pow_step ι ζ hζ 3075 21 21 273 24 24 p3_24 p3_24 (by decide +kernel)
  have p3_96 := phi13_pow_step ι ζ hζ 3075 273 273 265 48 48 p3_48 p3_48 (by decide +kernel)
  have p3_97 := phi13_pow_step ι ζ hζ 3075 265 3075 3960 96 1 p3_96 p3_1 (by decide +kernel)
  have p4_1 : (V 978)^1=V 978 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 978 978 978 3793 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 978 3793 978 55 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 978 55 55 1301 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_12 := phi13_pow_step ι ζ hζ 978 1301 1301 409 6 6 p4_6 p4_6 (by decide +kernel)
  have p4_24 := phi13_pow_step ι ζ hζ 978 409 409 331 12 12 p4_12 p4_12 (by decide +kernel)
  have p4_48 := phi13_pow_step ι ζ hζ 978 331 331 4018 24 24 p4_24 p4_24 (by decide +kernel)
  have p4_96 := phi13_pow_step ι ζ hζ 978 4018 4018 1966 48 48 p4_48 p4_48 (by decide +kernel)
  have p4_97 := phi13_pow_step ι ζ hζ 978 1966 978 1174 96 1 p4_96 p4_1 (by decide +kernel)
  have p5_1 : (V 979)^1=V 979 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 979 979 979 3792 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 979 3792 979 3381 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 979 3381 3381 1945 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_12 := phi13_pow_step ι ζ hζ 979 1945 1945 491 6 6 p5_6 p5_6 (by decide +kernel)
  have p5_24 := phi13_pow_step ι ζ hζ 979 491 491 2992 12 12 p5_12 p5_12 (by decide +kernel)
  have p5_48 := phi13_pow_step ι ζ hζ 979 2992 2992 1834 24 24 p5_24 p5_24 (by decide +kernel)
  have p5_96 := phi13_pow_step ι ζ hζ 979 1834 1834 1260 48 48 p5_48 p5_48 (by decide +kernel)
  have p5_97 := phi13_pow_step ι ζ hζ 979 1260 979 1402 96 1 p5_96 p5_1 (by decide +kernel)
  have a0 : V 258+1=V 259 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 258 1 259 (by decide +kernel)
  have d0 : (V 258+1)^97+(V 258)^97=V 492 := by
    rw [a0]
    change (phi13WordVal ι ζ 259)^97+(phi13WordVal ι ζ 258)^97=phi13WordVal ι ζ 492
    rw [p1_97,p0_97]
    exact phi13_add_words ι ζ 3614 4082 492 (by decide +kernel)
  have d1 : (V 259+1)^97+(V 259)^97=V 492 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 3074+1=V 3075 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3074 1 3075 (by decide +kernel)
  have d2 : (V 3074+1)^97+(V 3074)^97=V 492 := by
    rw [a2]
    change (phi13WordVal ι ζ 3075)^97+(phi13WordVal ι ζ 3074)^97=phi13WordVal ι ζ 492
    rw [p3_97,p2_97]
    exact phi13_add_words ι ζ 3960 3732 492 (by decide +kernel)
  have d3 : (V 3075+1)^97+(V 3075)^97=V 492 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 978+1=V 979 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 978 1 979 (by decide +kernel)
  have d4 : (V 978+1)^97+(V 978)^97=V 492 := by
    rw [a4]
    change (phi13WordVal ι ζ 979)^97+(phi13WordVal ι ζ 978)^97=phi13WordVal ι ζ 492
    rw [p5_97,p4_97]
    exact phi13_add_words ι ζ 1402 1174 492 (by decide +kernel)
  have d5 : (V 979+1)^97+(V 979)^97=V 492 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 258,V 259,V 3074,V 3075,V 978,V 979]
  have hmem (i : Fin 6) : (f i+1)^97+(f i)^97=V 492 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 259 258 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 3074 258 3328 3738 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 3074 259 3329 1343 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 3075 258 3329 1343 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 3075 259 3328 3738 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 3075 3074 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 978 258 720 3085 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 978 259 721 3805 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 978 3074 4048 4041 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 978 3075 4049 2951 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 979 258 721 3805 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 979 259 720 3085 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 979 3074 4049 2951 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 979 3075 4048 4041 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 979 978 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 492,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

section

/- The canonical target is oeis-a401119, attributed there to @max-otc.
This module proves only the inverse-exponent baseline, not the classification. -/

theorem three_dvd_mersenne_of_even {n : ℕ} (hn : Even n) :
    3 ∣ 2 ^ n - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
  norm_num [hmod] at h
  exact h

theorem inverse_power {n : ℕ} (hn : 2 ≤ n) (x : GaloisField 2 n) :
    x ^ (2 ^ n - 2) = x⁻¹ := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hpos : 2 ^ n - 2 ≠ 0 := by omega
  by_cases hx : x = 0
  · rw [hx, zero_pow hpos, inv_zero]
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card] using
      (GaloisField.card 2 n (by omega : n ≠ 0))
  have hpow : x ^ (2 ^ n - 1) = 1 := by
    simpa only [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
  have hsucc : (2 ^ n - 2) + 1 = 2 ^ n - 1 := by omega
  have hmul : x ^ (2 ^ n - 2) * x = 1 := by
    rw [← pow_succ, hsucc]
    exact hpow
  calc
    x ^ (2 ^ n - 2) = (x ^ (2 ^ n - 2) * x) * x⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
    _ = x⁻¹ := by rw [hmul, one_mul]

variable {K : Type*} [Field K] [CharP K 2]

theorem add_one_ne_zero_of_ne_one {x : K} (hx : x ≠ 1) :
    x + 1 ≠ 0 := by
  intro h
  exact hx (CharTwo.add_eq_zero.mp h)

theorem inverse_derivative_eq {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (x + 1)⁻¹ + x⁻¹ = (x * (x + 1))⁻¹ := by
  have hxplus : x + 1 ≠ 0 := add_one_ne_zero_of_ne_one hx1
  have hp : x * (x + 1) ≠ 0 := mul_ne_zero hx0 hxplus
  have hmul : ((x + 1)⁻¹ + x⁻¹) * (x * (x + 1)) = 1 := by
    calc
      _ = ((x + 1)⁻¹ * (x + 1)) * x + (x⁻¹ * x) * (x + 1) := by ring
      _ = x + (x + 1) := by rw [inv_mul_cancel₀ hxplus, inv_mul_cancel₀ hx0]; ring
      _ = 1 := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  calc
    (x + 1)⁻¹ + x⁻¹ =
        (((x + 1)⁻¹ + x⁻¹) * (x * (x + 1))) * (x * (x + 1))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]
    _ = (x * (x + 1))⁻¹ := by rw [hmul, one_mul]

theorem inverse_derivative_same_pair {x z : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (h : (x + 1)⁻¹ + x⁻¹ = (z + 1)⁻¹ + z⁻¹) :
    x = z ∨ x = z + 1 := by
  rw [inverse_derivative_eq hx0 hx1, inverse_derivative_eq hz0 hz1] at h
  have hprod : x * (x + 1) = z * (z + 1) := by
    have hi := congrArg (fun y : K => y⁻¹) h
    simpa only [inv_inv] using hi
  have hfactor : (x - z) * (x + z + 1) = 0 := by
    calc
      _ = x * (x + 1) - z * (z + 1) := by ring
      _ = 0 := sub_eq_zero.mpr hprod
  rcases mul_eq_zero.mp hfactor with hleft | hright
  · exact Or.inl (sub_eq_zero.mp hleft)
  · apply Or.inr
    exact CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using hright)

theorem inverse_fiber_ncard_le (b : K) :
    Set.ncard {x : K | (x + 1)⁻¹ + x⁻¹ = b} ≤ 4 := by
  classical
  by_cases hz : ∃ z : K, z ≠ 0 ∧ z ≠ 1 ∧ (z + 1)⁻¹ + z⁻¹ = b
  · obtain ⟨z, hz0, hz1, hzb⟩ := hz
    have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1, z, z + 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      have hpair := inverse_derivative_same_pair hx0 hx1 hz0 hz1 (hx.trans hzb.symm)
      rcases hpair with rfl | rfl <;> simp
    have h0 := Set.ncard_insert_le (0 : K) ({1, z, z + 1} : Set K)
    have h1 := Set.ncard_insert_le (1 : K) ({z, z + 1} : Set K)
    have h2 := Set.ncard_insert_le z ({z + 1} : Set K)
    simp only [Set.ncard_singleton] at h2
    exact (Set.ncard_le_ncard hsub).trans (by omega)
  · have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      exact (hz ⟨x, hx0, hx1, hx⟩).elim
    calc
      _ ≤ ({0, 1} : Set K).ncard := Set.ncard_le_ncard hsub
      _ = 2 := Set.ncard_pair zero_ne_one
      _ ≤ 4 := by decide

theorem inverse_fiber_one_ncard_eq_four_of_cube_root [Finite K] {z : K}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz3 : z ^ 3 = 1) :
    Set.ncard {x : K | (x + 1)⁻¹ + x⁻¹ = 1} = 4 := by
  classical
  have hquad : z ^ 2 + z + 1 = 0 := by
    have hfactor : (z - 1) * (z ^ 2 + z + 1) = 0 := by
      calc
        _ = z ^ 3 - 1 := by ring
        _ = 0 := by rw [hz3, sub_self]
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hz1)
  have hprod : z * (z + 1) = 1 := by
    calc
      _ = z ^ 2 + z := by ring
      _ = 1 := CharTwo.add_eq_zero.mp hquad
  have hDz : (z + 1)⁻¹ + z⁻¹ = 1 := by
    rw [inverse_derivative_eq hz0 hz1, hprod, inv_one]
  have hDplus : ((z + 1) + 1)⁻¹ + (z + 1)⁻¹ = 1 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hDz
  have hzplus0 : z + 1 ≠ 0 := add_one_ne_zero_of_ne_one hz1
  have hzplus1 : z + 1 ≠ 1 := by
    intro h
    apply hz0
    exact add_right_cancel (h.trans (zero_add (1 : K)).symm)
  have hzplusz : z ≠ z + 1 := by
    intro h
    have hh : (0 : K) = 1 := add_left_cancel ((add_zero z).trans h)
    exact zero_ne_one hh
  have hcard : ({0, 1, z, z + 1} : Set K).ncard = 4 := by
    have h0 : (0 : K) ∉ ({1, z, z + 1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨zero_ne_one, hz0.symm, hzplus0.symm⟩
    have h1 : (1 : K) ∉ ({z, z + 1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hz1.symm, hzplus1.symm⟩
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_pair hzplusz]
  have hsub : ({0, 1, z, z + 1} : Set K) ⊆
      {x : K | (x + 1)⁻¹ + x⁻¹ = 1} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · simp [CharTwo.add_self_eq_zero]
    · exact hDz
    · exact hDplus
  apply le_antisymm (inverse_fiber_ncard_le 1)
  rw [← hcard]
  exact Set.ncard_le_ncard hsub

theorem exists_nontrivial_cube_root {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃ z : GaloisField 2 n, z ≠ 0 ∧ z ≠ 1 ∧ z ^ 3 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdiv : 3 ∣ Nat.card (GaloisField 2 n)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 n (by omega : n ≠ 0)]
    exact three_dvd_mersenne_of_even heven
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 n)ˣ) 3 hdiv
  refine ⟨(u : GaloisField 2 n), u.ne_zero, ?_, ?_⟩
  · intro h
    have hu1 : u = 1 := Units.ext h
    simp [hu1] at hu
  · have hu3 : u ^ 3 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 n)ˣ => (v : GaloisField 2 n)) hu3
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

theorem inverse_power_fiber_ncard_le {n : ℕ} (hn : 2 ≤ n) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = b} ≤ 4 := by
  simp_rw [inverse_power hn]
  exact inverse_fiber_ncard_le b

theorem inverse_power_fiber_one_ncard {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = 1} = 4 := by
  simp_rw [inverse_power hn]
  obtain ⟨z, hz0, hz1, hz3⟩ := exists_nontrivial_cube_root hn heven
  exact inverse_fiber_one_ncard_eq_four_of_cube_root hz0 hz1 hz3

theorem diffUnif_inverse {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ n - 2) = 4 := by
  rw [diffUnif_eq_normalized]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨Set.ncard {x : GaloisField 2 n |
        (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = 0}, 0, rfl⟩
    · rintro m ⟨b, rfl⟩
      exact inverse_power_fiber_ncard_le hn b
  · apply le_csSup
    · refine ⟨4, ?_⟩
      rintro m ⟨b, rfl⟩
      exact inverse_power_fiber_ncard_le hn b
    · exact ⟨1, (inverse_power_fiber_one_ncard hn heven).symm⟩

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

end MathFleet.W23.A401119
