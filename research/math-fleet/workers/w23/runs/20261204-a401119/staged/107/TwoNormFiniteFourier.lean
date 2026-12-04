import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

def blExponent (k : ℕ) : ℕ := 2 ^ (2 * k) + 2 ^ k + 1

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119

theorem bl_residue_period (k : ℕ) :
    blExponent (k + 4) % 15 = blExponent k % 15 := by
  unfold blExponent
  rw [show 2 * (k + 4) = 2 * k + 8 by omega, pow_add, pow_add (2 : ℕ) k 4]
  norm_num
  omega

theorem bl_residue_odd (k : ℕ) (hk : Odd k) :
    blExponent k % 15 = 7 ∨ blExponent k % 15 = 13 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 4
    · interval_cases k <;> norm_num [blExponent, Nat.odd_iff] at *
    · have heq : k - 4 + 4 = k := by omega
      have hpar := Nat.odd_iff.mp hk
      have ho : Odd (k - 4) := Nat.odd_iff.mpr (by omega)
      have hp := bl_residue_period (k - 4)
      rw [heq] at hp
      rw [hp]
      exact ih (k - 4) (by omega) ho

end

section

variable {K : Type*} [Field K] [CharP K 2]

def blPoly (x y z : K) : K := x * y + x * z + y * z + x + y + z + 1

def blDerivative (s : K →+* K) (x : K) : K := blPoly x (s x) (s (s x))

def blSlope (s : K →+* K) (x : K) : K := x + s x

theorem blPoly_translate_fixed (x y z u : K) :
    blPoly (x + u) (y + u) (z + u) = blPoly x y z + u ^ 2 + u := by
  calc
    _ = (blPoly x y z + u ^ 2 + u) +
        ((x + y + z) * u + (x + y + z) * u) +
        (u ^ 2 + u ^ 2) + (u + u) := by
      unfold blPoly
      ring
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

theorem bl_translate_fixed (s : K →+* K) (x u : K) (hu : s u = u) :
    blDerivative s (x + u) = blDerivative s x + u ^ 2 + u := by
  unfold blDerivative
  simp only [map_add, hu]
  exact blPoly_translate_fixed x (s x) (s (s x)) u

theorem bl_same_slope_pair (s : K →+* K) (x y : K)
    (he : blDerivative s x = blDerivative s y) (hs : blSlope s x = blSlope s y) :
    x = y ∨ x = y + 1 := by
  let u := x - y
  have hu : s u = u := by
    change s (x - y) = x - y
    rw [map_sub]
    unfold blSlope at hs
    rw [← CharTwo.neg_eq (s x), ← CharTwo.neg_eq (s y)] at hs
    linear_combination -hs
  have hxy : y + u = x := by dsimp [u]; ring
  have h := bl_translate_fixed s y u hu
  rw [hxy, he] at h
  have hz : u * (u + 1) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp hz with hzero | hone
  · left
    rw [hzero, add_zero] at hxy
    exact hxy.symm
  · right
    have h1 : u = 1 := CharTwo.add_eq_zero.mp hone
    rw [h1] at hxy
    exact hxy.symm

omit [CharP K 2] in
theorem blPoly_map (s : K →+* K) (x y z : K) :
    s (blPoly x y z) = blPoly (s x) (s y) (s z) := by
  simp only [blPoly, map_add, map_mul, map_one]

theorem blPoly_pair (x y z w : K) :
    blPoly y z w + blPoly z w x = (x + y) * (z + w) + (x + y) := by
  calc
    _ = ((x + y) * (z + w) + (x + y)) +
        (z * w + z * w) + (z + z) + (w + w) + (1 + 1) := by
      unfold blPoly
      ring
    _ = _ := by
      simp only [CharTwo.add_self_eq_zero, add_zero]

theorem blPoly_trace (x y z w : K) :
    blPoly x y z + blPoly y z w + blPoly z w x + blPoly w x y =
      (x + y) + (z + w) := by
  calc
    _ = (blPoly y z w + blPoly z w x) + (blPoly w x y + blPoly x y z) := by abel
    _ = ((x + y) * (z + w) + (x + y)) + ((z + w) * (x + y) + (z + w)) := by
      rw [blPoly_pair, blPoly_pair]
    _ = ((x + y) + (z + w)) +
        ((x + y) * (z + w) + (x + y) * (z + w)) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

def blTrace (s : K →+* K) (b : K) : K := b + s b + s (s b) + s (s (s b))

theorem blSlope_quadratic (s : K →+* K) (hperiod : ∀ x : K, s (s (s (s x))) = x)
    (x b : K) (hx : blDerivative s x = b) :
    (blSlope s x) ^ 2 + (blTrace s b + 1) * blSlope s x = s b + s (s b) := by
  let A := x + s x
  let C := s (s x) + s (s (s x))
  have h0 : b = blPoly x (s x) (s (s x)) := hx.symm
  have h1 : s b = blPoly (s x) (s (s x)) (s (s (s x))) := by
    rw [h0, blPoly_map]
  have h2 : s (s b) = blPoly (s (s x)) (s (s (s x))) x := by
    rw [h1, blPoly_map, hperiod]
  have h3 : s (s (s b)) = blPoly (s (s (s x))) x (s x) := by
    rw [h2, blPoly_map, hperiod]
  have htrace : blTrace s b = A + C := by
    unfold blTrace
    rw [h3, h2, h1, h0]
    exact blPoly_trace x (s x) (s (s x)) (s (s (s x)))
  have hpair : s b + s (s b) = A * C + A := by
    rw [h2, h1]
    exact blPoly_pair x (s x) (s (s x)) (s (s (s x)))
  change A ^ 2 + (blTrace s b + 1) * A = _
  rw [htrace, hpair]
  calc
    _ = (A ^ 2 + A ^ 2) + (A * C + A) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

theorem bl_equal_quadratic_cases (A B t : K)
    (h : A ^ 2 + t * A = B ^ 2 + t * B) :
    A = B ∨ A = B + t := by
  have hz : (A - B) * (A + B + t) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using h2))

theorem bl_slope_cases (s : K →+* K) (hp : ∀ x : K, s (s (s (s x))) = x)
    (x z b : K) (hx : blDerivative s x = b) (hz : blDerivative s z = b) :
    blSlope s x = blSlope s z ∨
      blSlope s x = blSlope s z + (blTrace s b + 1) := by
  apply bl_equal_quadratic_cases
  exact (blSlope_quadratic s hp x b hx).trans (blSlope_quadratic s hp z b hz).symm

theorem bl_fiber_ncard_le_four [Finite K] (s : K →+* K)
    (hp : ∀ x : K, s (s (s (s x))) = x) (b : K) :
    Set.ncard {x : K | blDerivative s x = b} ≤ 4 := by
  classical
  by_cases hfirst : ∃ z : K, blDerivative s z = b
  · obtain ⟨z, hz⟩ := hfirst
    by_cases hsecond : ∃ y : K, blDerivative s y = b ∧ blSlope s y ≠ blSlope s z
    · obtain ⟨y, hy, hdiff⟩ := hsecond
      have hys := (bl_slope_cases s hp y z b hy hz).resolve_left hdiff
      have hsub : {x : K | blDerivative s x = b} ⊆ ({z, z + 1, y, y + 1} : Set K) := by
        intro x hx
        change blDerivative s x = b at hx
        by_cases hxz : blSlope s x = blSlope s z
        · rcases bl_same_slope_pair s x z (hx.trans hz.symm) hxz with h | h <;> simp [h]
        · have hxs := (bl_slope_cases s hp x z b hx hz).resolve_left hxz
          rcases bl_same_slope_pair s x y (hx.trans hy.symm) (hxs.trans hys.symm) with h | h <;> simp [h]
      have h0 := Set.ncard_insert_le z ({z + 1, y, y + 1} : Set K)
      have h1 := Set.ncard_insert_le (z + 1) ({y, y + 1} : Set K)
      have h2 := Set.ncard_insert_le y ({y + 1} : Set K)
      simp only [Set.ncard_singleton] at h2
      exact (Set.ncard_le_ncard hsub).trans (by omega)
    · have hsub : {x : K | blDerivative s x = b} ⊆ ({z, z + 1} : Set K) := by
        intro x hx
        change blDerivative s x = b at hx
        have hs : blSlope s x = blSlope s z := by
          by_contra h
          exact hsecond ⟨x, hx, h⟩
        rcases bl_same_slope_pair s x z (hx.trans hz.symm) hs with h | h <;> simp [h]
      have hcard := Set.ncard_insert_le z ({z + 1} : Set K)
      simp only [Set.ncard_singleton] at hcard
      exact (Set.ncard_le_ncard hsub).trans (by omega)
  · have hempty : {x : K | blDerivative s x = b} = ∅ := by
      ext x
      change blDerivative s x = b ↔ False
      exact ⟨fun h => hfirst ⟨x, h⟩, False.elim⟩
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

theorem bl_frobenius_period {k : ℕ} (hk : 0 < k) (x : GaloisField 2 (4 * k)) :
    let s := iterateFrobenius (GaloisField 2 (4 * k)) 2 k
    s (s (s (s x))) = x := by
  classical
  let : Fintype (GaloisField 2 (4 * k)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 (4 * k)) = 2 ^ (4 * k) := by
    simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 (4 * k) (by omega)
  calc
    _ = iterateFrobenius (GaloisField 2 (4 * k)) 2 (k + (k + (k + k))) x := by
      simp only [iterateFrobenius_add_apply]
    _ = iterateFrobenius (GaloisField 2 (4 * k)) 2 (4 * k) x := by rw [show k + (k + (k + k)) = 4 * k by omega]
    _ = x := by
      rw [iterateFrobenius_def, ← hcard]
      exact FiniteField.pow_card x

theorem bl_power_product (k : ℕ) (x : K) :
    x ^ blExponent k = iterateFrobenius K 2 k (iterateFrobenius K 2 k x) *
      iterateFrobenius K 2 k x * x := by
  have h : iterateFrobenius K 2 k (iterateFrobenius K 2 k x) = x ^ (2 ^ (2 * k)) := by
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, ← two_mul]
  rw [blExponent, pow_succ, pow_add, h, iterateFrobenius_def]

theorem bl_normalized_derivative (k : ℕ) (x : K) :
    (x + 1) ^ blExponent k + x ^ blExponent k =
      blDerivative (iterateFrobenius K 2 k) x := by
  let s := iterateFrobenius K 2 k
  rw [bl_power_product, bl_power_product]
  change s (s (x + 1)) * s (x + 1) * (x + 1) + s (s x) * s x * x =
      blPoly x (s x) (s (s x))
  simp only [map_add, map_one]
  calc
    _ = blPoly x (s x) (s (s x)) + (s (s x) * s x * x + s (s x) * s x * x) := by
      unfold blPoly
      ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

end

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

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem diffUnif_bl_le_four {k : ℕ} (hk : 0 < k) :
    OMA.S_oeis_a401119.diffUnif (4 * k) (blExponent k) ≤ 4 := by
  rw [diffUnif_eq_normalized]
  apply csSup_le
  · exact ⟨(differenceFiber (blExponent k) (1 : GaloisField 2 (4 * k)) 0).ncard, 0, rfl⟩
  · rintro m ⟨b, rfl⟩
    simp_rw [bl_normalized_derivative]
    exact bl_fiber_ncard_le_four _ (bl_frobenius_period hk) b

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

end

section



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

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem inverse_power_fiber_ncard_le {n : ℕ} (hn : 2 ≤ n) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = b} ≤ 4 := by
  simp_rw [inverse_power hn]
  exact inverse_fiber_ncard_le b

end

section



theorem three_dvd_mersenne_of_even {n : ℕ} (hn : Even n) :
    3 ∣ 2 ^ n - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
  norm_num [hmod] at h
  exact h

end

section

variable {K : Type*} [Field K] [CharP K 2]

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

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119

theorem diffUnif_four_seven : diffUnif 4 7 = 4 := by
  have hi : diffUnif 4 14 = 4 := diffUnif_inverse (n := 4) (by decide) (by decide)
  exact (diffUnif_shift_mod 4 14 3 (by decide) (by decide) (by decide)).trans hi

theorem diffUnif_four_thirteen : diffUnif 4 13 = 4 := by
  have hi : diffUnif 4 14 = 4 := diffUnif_inverse (n := 4) (by decide) (by decide)
  exact (diffUnif_shift_mod 4 14 1 (by decide) (by decide) (by decide)).trans hi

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

end

end MathFleet.W23.A401119
