import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import Mathlib

namespace MathFleet.W23.A401119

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

end MathFleet.W23.A401119
