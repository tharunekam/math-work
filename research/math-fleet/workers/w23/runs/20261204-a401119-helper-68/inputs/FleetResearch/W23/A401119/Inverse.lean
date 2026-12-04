import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Complete finite dimension-twelve orbit count; helper diagnostics only. -/

namespace MathFleet.W23.A401119

section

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

/- Bracken-Leander derivative, following the four-conjugate identities in
Kim, Mesnager and Kim, arXiv:2305.12645, equations (1)-(4). -/

variable {K : Type*} [Field K] [CharP K 2]

def blPoly (x y z : K) : K := x * y + x * z + y * z + x + y + z + 1

def blDerivative (s : K →+* K) (x : K) : K := blPoly x (s x) (s (s x))

def blSlope (s : K →+* K) (x : K) : K := x + s x

def blTrace (s : K →+* K) (b : K) : K := b + s b + s (s b) + s (s (s b))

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

def blExponent (k : ℕ) : ℕ := 2 ^ (2 * k) + 2 ^ k + 1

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

theorem diffUnif_bl_le_four {k : ℕ} (hk : 0 < k) :
    OMA.S_oeis_a401119.diffUnif (4 * k) (blExponent k) ≤ 4 := by
  rw [diffUnif_eq_normalized]
  apply csSup_le
  · exact ⟨(differenceFiber (blExponent k) (1 : GaloisField 2 (4 * k)) 0).ncard, 0, rfl⟩
  · rintro m ⟨b, rfl⟩
    simp_rw [bl_normalized_derivative]
    exact bl_fiber_ncard_le_four _ (bl_frobenius_period hk) b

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

theorem diffUnif_four_seven : diffUnif 4 7 = 4 := by
  have hi : diffUnif 4 14 = 4 := diffUnif_inverse (n := 4) (by decide) (by decide)
  exact (diffUnif_shift_mod 4 14 3 (by decide) (by decide) (by decide)).trans hi

theorem diffUnif_four_thirteen : diffUnif 4 13 = 4 := by
  have hi : diffUnif 4 14 = 4 := diffUnif_inverse (n := 4) (by decide) (by decide)
  exact (diffUnif_shift_mod 4 14 1 (by decide) (by decide) (by decide)).trans hi

theorem diffUnif_bl_eq_four {k : ℕ} (hk : 0 < k) (ho : Odd k) :
    diffUnif (4 * k) (blExponent k) = 4 := by
  have hd : blExponent k ≠ 0 := Nat.succ_ne_zero (2 ^ (2 * k) + 2 ^ k)
  have hr : blExponent k % (2 ^ 4 - 1) ≠ 0 := by
    change blExponent k % 15 ≠ 0
    rcases bl_residue_odd k ho with h | h <;> omega
  have h := diffUnif_subfield_mod_le (t := 4) (n := 4 * k)
    (by decide) (by omega) (dvd_mul_right 4 k) (blExponent k) hd hr
  change diffUnif 4 (blExponent k % 15) ≤ diffUnif (4 * k) (blExponent k) at h
  apply le_antisymm (diffUnif_bl_le_four hk)
  rcases bl_residue_odd k ho with hres | hres
  · rwa [hres, diffUnif_four_seven] at h
  · rwa [hres, diffUnif_four_thirteen] at h

theorem two_pow_odd_mod_three (k : ℕ) (hk : Odd k) : 2 ^ k % 3 = 2 := by
  obtain ⟨j, rfl⟩ := hk
  have h4 : Nat.ModEq 3 4 1 := by decide
  have hpow := h4.pow j
  have htwo : Nat.ModEq 3 (4 ^ j * 2) (1 ^ j * 2) := hpow.mul_right 2
  simpa only [pow_succ, pow_mul, Nat.reducePow, one_pow, one_mul, Nat.ModEq,
    Nat.reduceMod] using htwo

theorem bl_exponent_gcd {k : ℕ} (hk : Odd k) :
    Nat.gcd (blExponent k) (2 ^ (4 * k) - 1) = 1 := by
  let q := 2 ^ k
  have hq : 0 < q := pow_pos (by decide : 0 < 2) k
  have hd : blExponent k = q ^ 2 + q + 1 := by
    unfold blExponent
    rw [Nat.mul_comm 2 k, pow_mul]
  apply Nat.gcd_eq_one_iff.mpr
  intro c hcD hcM
  have hfactor : (q - 1) * (q ^ 2 + q + 1) = q ^ 3 - 1 := by
    have hq1 : q - 1 + 1 = q := by omega
    have h3p : 0 < q ^ 3 := pow_pos hq 3
    have h3 : q ^ 3 - 1 + 1 = q ^ 3 := by omega
    nlinarith
  have hc3 : c ∣ q ^ 3 - 1 := by
    rw [← hfactor]
    exact dvd_mul_of_dvd_right (hd ▸ hcD) _
  have hcQ : c ∣ q - 1 := by
    have hh := Nat.dvd_gcd hcM hc3
    change c ∣ Nat.gcd (2 ^ (4 * k) - 1) ((2 ^ k) ^ 3 - 1) at hh
    rw [← pow_mul, Nat.pow_sub_one_gcd_pow_sub_one] at hh
    rw [Nat.mul_comm 4 k, Nat.gcd_mul_left] at hh
    norm_num at hh
    exact hh
  have hprod : (q - 1) * (q + 2) + 3 = q ^ 2 + q + 1 := by
    have hq1 : q - 1 + 1 = q := by omega
    nlinarith
  have hdiff : (q ^ 2 + q + 1) - (q - 1) * (q + 2) = 3 := by omega
  have hcThree : c ∣ 3 := by
    rw [← hdiff]
    exact Nat.dvd_sub (hd ▸ hcD) (dvd_mul_of_dvd_left hcQ _)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hcThree with h | h
  · exact h
  · subst c
    have hmod : q % 3 = 2 := two_pow_odd_mod_three k hk
    have hzero := Nat.mod_eq_zero_of_dvd hcQ
    omega

theorem bl_exponent_mem_Icc {k : ℕ} (hk : 0 < k) :
    blExponent k ∈ Finset.Icc 1 (2 ^ (4 * k) - 2) := by
  let q := 2 ^ k
  have hq : 2 ≤ q := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hd : blExponent k = q ^ 2 + q + 1 := by
    unfold blExponent
    rw [Nat.mul_comm 2 k, pow_mul]
  have h4 : 2 ^ (4 * k) = q ^ 4 := by
    rw [Nat.mul_comm 4 k, pow_mul]
  have hp : q ^ 2 + q + 3 ≤ q ^ 4 := by
    nlinarith [Nat.mul_le_mul_left (q ^ 2) hq,
      Nat.mul_le_mul_left (q ^ 3) hq, Nat.mul_le_mul_left q hq]
  rw [hd, h4]
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

end

section

open OMA.S_oeis_a401119

theorem bl_square_reduced {k : ℕ} (hk : 3 ≤ k) :
    let q := 2 ^ k
    Nat.ModEq (2 ^ (4 * k) - 1) (blExponent k * blExponent k)
      (2*q^3 + 3*q^2 + 2*q + 2) ∧
        2*q^3 + 3*q^2 + 2*q + 2 < 2 ^ (4 * k) - 1 := by
  let q := 2 ^ k
  have hq : 8 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h4 : 2 ^ (4 * k) = q ^ 4 := by rw [Nat.mul_comm 4 k, pow_mul]
  have hd : blExponent k = q ^ 2 + q + 1 := by
    unfold blExponent
    rw [Nat.mul_comm 2 k, pow_mul]
  let r := 2*q^3 + 3*q^2 + 2*q + 2
  change Nat.ModEq (2 ^ (4 * k) - 1) (blExponent k * blExponent k) r ∧ r < 2 ^ (4 * k) - 1
  rw [h4, hd]
  have hpos : 0 < q^4 := pow_pos (by omega) 4
  have hsub : q^4-1+1=q^4 := by omega
  constructor
  · have hsplit : (q^2+q+1)*(q^2+q+1) = (q^4-1)+r := by
      dsimp [r]
      nlinarith
    rw [hsplit]
    simp only [Nat.ModEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  · dsimp [r]
    nlinarith [Nat.mul_le_mul_left (q ^ 3) hq,
      Nat.mul_le_mul_left (q ^ 2) hq, Nat.mul_le_mul_left q hq]

theorem bl_square_not_power {k : ℕ} (hk : 3 ≤ k) (t : ℕ) :
    ¬ Nat.ModEq (2 ^ (4*k) - 1) (blExponent k * blExponent k) (2^t) := by
  intro h
  let q := 2^k
  let r := 2*q^3 + 3*q^2 + 2*q + 2
  have hq : 8 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hred := bl_square_reduced hk
  have hper : Nat.ModEq (2^(4*k)-1) (2^t) (2^(t%(4*k))) := by
    simpa only [Nat.ModEq, mul_one] using power_index_remainder (4*k) 1 t
  have heq : r = 2^(t%(4*k)) := (hred.1.symm.trans (h.trans hper)).eq_of_lt_of_lt
    hred.2 (power_lt_modulus (by omega) (Nat.mod_lt _ (by omega)))
  have hbig : 2 < r := by dsimp [r]; omega
  have ht : 2 ≤ t%(4*k) := by
    by_contra! hlow
    have hu : 2^(t%(4*k)) ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t%(4*k) ≤ 1)
    omega
  have h4r : 4 ∣ r := by rw [heq]; exact pow_dvd_pow (2 : ℕ) ht
  have h4q : 4 ∣ q := pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ k)
  have hm : 4 ∣ q*(2*q^2+3*q+2) := dvd_mul_of_dvd_left h4q _
  have hr : r = q*(2*q^2+3*q+2)+2 := by dsimp [r]; ring
  omega

theorem bl_orbit_ne_mersenne_inverse {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    orbit (4*k) (blExponent k) ≠ orbit (4*k) (mersenneInverse (4*k) (blExponent k)) := by
  let n := 4*k
  let d := blExponent k
  have hcop : Nat.gcd d (2^n-1) = 1 := bl_exponent_gcd ho
  have hrange := Finset.mem_Icc.mp (bl_exponent_mem_Icc (by omega : 0 < k))
  have hq : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [n]; omega : 2 ≤ n)
  have hlt : d < 2^n-1 := by change blExponent k < 2^(4*k)-1; change 4 ≤ 2^(4*k) at hq; omega
  have hs : d ∈ orbit n d := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by dsimp [n]; omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hlt]
  intro horb
  change orbit n d = orbit n (mersenneInverse n d) at horb
  rw [horb] at hs
  obtain ⟨t, _, he⟩ := Finset.mem_image.mp hs
  have hsh : Nat.ModEq (2^n-1) (2^t*mersenneInverse n d) d := by
    change (2^t*mersenneInverse n d)%(2^n-1) = d%(2^n-1)
    rw [Nat.mod_eq_of_lt hlt]
    exact he
  have hh := hsh.symm.mul_left d
  rw [show d*(2^t*mersenneInverse n d)=2^t*(d*mersenneInverse n d) by ring] at hh
  have hmul := (mersenne_inverse_spec hcop).mul_left (2^t)
  have hmul' : Nat.ModEq (2^n-1) (2^t*(d*mersenneInverse n d)) (2^t) := by
    simpa only [mul_one] using hmul
  exact bl_square_not_power hk t (hh.trans hmul')

theorem bl_orbit_ne_ordinary_inverse {k : ℕ} (hk : 3 ≤ k) :
    orbit (4*k) (blExponent k) ≠ orbit (4*k) (2^(4*k)-2) := by
  let n := 4*k
  let q := 2^k
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hq : 8 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h4 : 2^n = q^4 := by dsimp [n,q]; rw [Nat.mul_comm 4 k, pow_mul]
  have hd : blExponent k = q^2+q+1 := by
    unfold blExponent
    rw [Nat.mul_comm 2 k, pow_mul]
  have hdouble : 2^(n-1)*2=2^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hsmall : blExponent k < 2^(n-1)-1 := by
    rw [h4] at hdouble
    rw [hd]
    have hu : (q^2+q+2)*2 < q^4 := by
      nlinarith [Nat.mul_le_mul_left (q^3) hq, Nat.mul_le_mul_left (q^2) hq,
        Nat.mul_le_mul_left q hq]
    omega
  have hlt : blExponent k < 2^n-1 := by omega
  have hs : blExponent k ∈ orbit n (blExponent k) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hlt]
  intro heq
  change orbit n (blExponent k) = orbit n (2^n-2) at heq
  rw [heq] at hs
  exact (Nat.not_lt_of_ge (inverse_orbit_member_lower hn hs)) hsmall

theorem inverse_bl_orbit_ne_ordinary_inverse {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    orbit (4*k) (mersenneInverse (4*k) (blExponent k)) ≠ orbit (4*k) (2^(4*k)-2) := by
  let n := 4*k
  let d := blExponent k
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hc : Nat.gcd d (2^n-1) = 1 := bl_exponent_gcd ho
  have hm : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hi := Finset.mem_Icc.mp (bl_exponent_mem_Icc (by omega : 0 < k))
  have hd : d < 2^n-1 := by change blExponent k < 2^(4*k)-1; change 4 ≤ 2^(4*k) at hm; omega
  intro h
  change orbit n (mersenneInverse n d) = orbit n (2^n-2) at h
  have he := h.trans (congrArg (orbit n) (mersenne_inverse_of_inverse_exponent hn).symm)
  exact bl_orbit_ne_ordinary_inverse hk ((mersenne_inverse_orbit_eq_iff hn hd hc (by omega)
    (inverse_exponent_gcd hn)).mp he)

theorem three_le_a_bracken {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) : 3 ≤ a (4*k) := by
  classical
  let n := 4*k
  let d := blExponent k
  let e := mersenneInverse n d
  let S := ((Finset.Icc 1 (2^n-2)).filter
    (fun j => Nat.gcd j (2^n-1) = 1 ∧ diffUnif n j = 4)).image (orbit n)
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hq : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have heven : Even n := ⟨2*k, by dsimp [n]; omega⟩
  have hd : d ∈ Finset.Icc 1 (2^n-2) := bl_exponent_mem_Icc (by omega : 0 < k)
  have hc : Nat.gcd d (2^n-1) = 1 := bl_exponent_gcd ho
  have hf : diffUnif n d = 4 := diffUnif_bl_eq_four (by omega : 0 < k) ho
  have hepos : 0 < e := mersenne_inverse_pos hn hc
  have helt : e < 2^n-1 := mersenne_inverse_lt hn d
  have hep : (d*e) % (2^n-1) = 1 := by
    have h := mersenne_inverse_spec hc
    change (d*e) % (2^n-1) = 1 % (2^n-1) at h
    rwa [Nat.mod_eq_of_lt (mersenne_one_lt hn)] at h
  have hdf := diffUnif_eq_of_mod_inverse n d e (by omega) (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1) (Nat.ne_of_gt hepos) hep
  have h1 : orbit n d ∈ S := Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hc, hf⟩, rfl⟩
  have h2 : orbit n e ∈ S := Finset.mem_image.mpr ⟨e,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      mersenne_inverse_coprime hc, hdf.symm.trans hf⟩, rfl⟩
  have h3 : orbit n (2^n-2) ∈ S := Finset.mem_image.mpr ⟨2^n-2,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, inverse_exponent_gcd hn,
      diffUnif_inverse hn heven⟩, rfl⟩
  have h12 : orbit n d ≠ orbit n e := bl_orbit_ne_mersenne_inverse hk ho
  have h13 : orbit n d ≠ orbit n (2^n-2) := bl_orbit_ne_ordinary_inverse hk
  have h23 : orbit n e ≠ orbit n (2^n-2) := inverse_bl_orbit_ne_ordinary_inverse hk ho
  have hs : ({orbit n d, orbit n e, orbit n (2^n-2)} : Finset (Finset ℕ)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hsize := Finset.card_le_card hs
  have hcard : ({orbit n d, orbit n e, orbit n (2^n-2)} : Finset (Finset ℕ)).card = 3 := by
    simp [h12,h13,h23]
  rw [hcard] at hsize
  exact hsize

theorem three_le_a_of_mod_eight_four {n : ℕ} (hn : 12 ≤ n) (hmod : n % 8 = 4) :
    3 ≤ a n := by
  have ho : Odd (n/4) := Nat.odd_iff.mpr (by omega)
  have h := three_le_a_bracken (by omega : 3 ≤ n/4) ho
  rwa [show 4 * (n/4) = n by omega] at h

end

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

end MathFleet.W23.A401119
