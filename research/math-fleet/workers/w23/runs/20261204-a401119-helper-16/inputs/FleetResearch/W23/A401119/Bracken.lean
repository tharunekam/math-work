import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.Inverse
import Mathlib

namespace MathFleet.W23.A401119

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
  exact bl_square_not_power hk t (hh.trans (by simpa only [mul_one] using
    (mersenne_inverse_spec hcop).mul_left (2^t)))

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

end MathFleet.W23.A401119
