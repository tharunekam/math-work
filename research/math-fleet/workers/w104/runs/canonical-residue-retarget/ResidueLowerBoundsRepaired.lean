import OMAReductions.R_oeis_a401119_R1
import Mathlib

/-! This step incorporates the W23 A401119 research proofs from the audited
FiveFamilyCount and ModEightExhaustion helper chains, on the statement
contributed by @max-otc. The local adaptation identifies their named orbits
with the explicit finite sets of this reduction. -/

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

end

section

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

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open scoped BigOperators

def goldIndices (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun k => Nat.gcd n k = 2)

def goldOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldIndices n).image (fun k => orbit n (2 ^ k + 1))

end

section

open OMA.S_oeis_a401119

noncomputable def mersenneInverse (n d : ℕ) : ℕ :=
  ((d : ZMod (2 ^ n - 1))⁻¹).val

end

section

open OMA.S_oeis_a401119
open Classical

noncomputable def inverseGoldOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldOrbitFamily n).image (fun u => u.image (mersenneInverse n))

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical

def kasamiExponent (k : ℕ) : ℕ :=
  2 ^ (2 * k) - 2 ^ k + 1

end

section

open OMA.S_oeis_a401119

def kasamiOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldIndices n).image (fun k => orbit n (kasamiExponent k))

end

section

open OMA.S_oeis_a401119
open Classical

noncomputable def inverseKasamiOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (kasamiOrbitFamily n).image (fun u => u.image (mersenneInverse n))

noncomputable def explicitOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  insert (orbit n (2 ^ n - 2))
    ((goldOrbitFamily n ∪ inverseGoldOrbitFamily n) ∪ (kasamiOrbitFamily n ∪ inverseKasamiOrbitFamily n))

end

section

variable {K : Type*} [Field K] [CharP K 2]

def goldLinear (k : ℕ) (x : K) : K :=
  x ^ (2 ^ k) + x

theorem goldLinear_add (k : ℕ) (x y : K) :
    goldLinear k (x + y) = goldLinear k x + goldLinear k y := by
  unfold goldLinear
  rw [add_pow_char_pow]
  ring

def goldKernelFiberEquiv (k : ℕ) (b z : K) (hz : goldLinear k z = b) :
    {x : K // goldLinear k x = 0} ≃ {x : K // goldLinear k x = b} where
  toFun x := by
    refine ⟨(x : K) + z, ?_⟩
    rw [goldLinear_add, x.property, zero_add]
    exact hz
  invFun y := by
    refine ⟨(y : K) + z, ?_⟩
    rw [goldLinear_add, y.property, hz, CharTwo.add_self_eq_zero]
  left_inv := by
    intro x
    apply Subtype.ext
    exact CharTwo.add_cancel_right (x : K) z
  right_inv := by
    intro y
    apply Subtype.ext
    exact CharTwo.add_cancel_right (y : K) z

theorem gold_fixed_iff_zero_or_cube {n k : ℕ} (hn : 2 ≤ n)
    (hg : Nat.gcd n k = 2) (x : GaloisField 2 n) :
    x ^ (2 ^ k) = x ↔ x = 0 ∨ x ^ 3 = 1 := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hexp : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  by_cases hx : x = 0
  · simp [hx]
  simp only [hx, false_or]
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card] using
      (GaloisField.card 2 n (by omega : n ≠ 0))
  have hM : x ^ (2 ^ n - 1) = 1 := by
    simpa only [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
  have hsucc : (2 ^ k - 1) + 1 = 2 ^ k := by
    have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero hexp
    omega
  have hpowiff : x ^ (2 ^ k) = x ↔ x ^ (2 ^ k - 1) = 1 := by
    constructor
    · intro h
      apply mul_right_cancel₀ hx
      calc
        x ^ (2 ^ k - 1) * x = x ^ (2 ^ k) := by rw [← pow_succ, hsucc]
        _ = x := h
        _ = 1 * x := (one_mul x).symm
    · intro h
      calc
        x ^ (2 ^ k) = x ^ (2 ^ k - 1) * x := by rw [← pow_succ, hsucc]
        _ = x := by rw [h, one_mul]
  have hGcd : Nat.gcd (2 ^ n - 1) (2 ^ k - 1) = 3 := by
    rw [Nat.pow_sub_one_gcd_pow_sub_one, hg]
    norm_num
  apply hpowiff.trans
  constructor
  · intro hr
    have h : x ^ Nat.gcd (2 ^ n - 1) (2 ^ k - 1) = 1 :=
      pow_gcd_eq_one.mpr ⟨hM, hr⟩
    simpa only [hGcd] using h
  · intro h3
    have h : x ^ Nat.gcd (2 ^ n - 1) (2 ^ k - 1) = 1 := by
      simpa only [hGcd] using h3
    exact (pow_gcd_eq_one.mp h).2

theorem inverse_derivative_one_iff (x : K) :
    (x + 1)⁻¹ + x⁻¹ = 1 ↔ x = 0 ∨ x ^ 3 = 1 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hx1 : x = 1
  · simp [hx1, CharTwo.add_self_eq_zero]
  simp only [hx0, false_or]
  rw [inverse_derivative_eq hx0 hx1]
  constructor
  · intro h
    have hprod : x * (x + 1) = 1 := by
      have hi := congrArg (fun y : K => y⁻¹) h
      simpa only [inv_inv, inv_one] using hi
    have hquad : x ^ 2 + x + 1 = 0 := by
      calc
        _ = x * (x + 1) + 1 := by ring
        _ = 0 := by rw [hprod, CharTwo.add_self_eq_zero]
    calc
      x ^ 3 = (x - 1) * (x ^ 2 + x + 1) + 1 := by ring
      _ = 1 := by rw [hquad, mul_zero, zero_add]
  · intro h3
    have hquad : x ^ 2 + x + 1 = 0 := by
      have hfactor : (x - 1) * (x ^ 2 + x + 1) = 0 := by
        calc
          _ = x ^ 3 - 1 := by ring
          _ = 0 := by rw [h3, sub_self]
      exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hx1)
    have hprod : x * (x + 1) = 1 := by
      calc
        _ = x ^ 2 + x := by ring
        _ = 1 := CharTwo.add_eq_zero.mp hquad
    rw [hprod, inv_one]

theorem gold_kernel_ncard {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2) :
    Set.ncard {x : GaloisField 2 n | goldLinear k x = 0} = 4 := by
  have hset : {x : GaloisField 2 n | goldLinear k x = 0} =
      {x : GaloisField 2 n | (x + 1)⁻¹ + x⁻¹ = 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, goldLinear, CharTwo.add_eq_zero]
    exact (gold_fixed_iff_zero_or_cube hn hg x).trans (inverse_derivative_one_iff x).symm
  have htwo : 2 ∣ n := by
    rw [← hg]
    exact Nat.gcd_dvd_left n k
  have heven : Even n := even_iff_two_dvd.mpr htwo
  have hi := inverse_power_fiber_one_ncard hn heven
  simp_rw [inverse_power hn] at hi
  rw [hset]
  exact hi

theorem goldLinear_fiber_ncard_le {n k : ℕ} (hn : 2 ≤ n)
    (hg : Nat.gcd n k = 2) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | goldLinear k x = b} ≤ 4 := by
  classical
  by_cases hz : ∃ z : GaloisField 2 n, goldLinear k z = b
  · obtain ⟨z, hz⟩ := hz
    calc
      _ = Set.ncard {x : GaloisField 2 n | goldLinear k x = 0} :=
        (Set.ncard_congr' (goldKernelFiberEquiv k b z hz)).symm
      _ = 4 := gold_kernel_ncard hn hg
      _ ≤ 4 := le_rfl
  · have hset : {x : GaloisField 2 n | goldLinear k x = b} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hz ⟨x, hx⟩
    rw [hset, Set.ncard_empty]
    exact Nat.zero_le _

theorem gold_derivative (k : ℕ) (x : K) :
    (x + 1) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) =
      x ^ (2 ^ k) + x + 1 := by
  rw [pow_succ, pow_succ, add_pow_char_pow, one_pow]
  calc
    (x ^ (2 ^ k) + 1) * (x + 1) + x ^ (2 ^ k) * x =
        (x ^ (2 ^ k) * x + x ^ (2 ^ k) * x) + (x ^ (2 ^ k) + x + 1) := by ring
    _ = x ^ (2 ^ k) + x + 1 := by
      rw [CharTwo.add_self_eq_zero, zero_add]

theorem gold_normalized_fiber_ncard_le {n k : ℕ} (hn : 2 ≤ n)
    (hg : Nat.gcd n k = 2) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n |
      (x + 1) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) = b} ≤ 4 := by
  have hset : {x : GaloisField 2 n |
      (x + 1) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) = b} =
      {x : GaloisField 2 n | goldLinear k x = b + 1} := by
    ext x
    change ((x + 1) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) = b) ↔
      goldLinear k x = b + 1
    rw [gold_derivative]
    exact CharTwo.add_eq_iff_eq_add
  rw [hset]
  exact goldLinear_fiber_ncard_le hn hg (b + 1)

theorem gold_normalized_fiber_one_ncard {n k : ℕ} (hn : 2 ≤ n)
    (hg : Nat.gcd n k = 2) :
    Set.ncard {x : GaloisField 2 n |
      (x + 1) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) = 1} = 4 := by
  have hset : {x : GaloisField 2 n |
      (x + 1) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) = 1} =
      {x : GaloisField 2 n | goldLinear k x = 0} := by
    ext x
    change ((x + 1) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) = 1) ↔
      goldLinear k x = 0
    rw [gold_derivative]
    change (x ^ (2 ^ k) + x + 1 = 1) ↔ (x ^ (2 ^ k) + x = 0)
    rw [CharTwo.add_eq_iff_eq_add, CharTwo.add_self_eq_zero]
  rw [hset]
  exact gold_kernel_ncard hn hg

theorem diffUnif_gold_of_gcd_two {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ k + 1) = 4 := by
  rw [diffUnif_eq_normalized]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨Set.ncard {x : GaloisField 2 n |
        (x + 1) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) = 0}, 0, rfl⟩
    · rintro m ⟨b, rfl⟩
      exact gold_normalized_fiber_ncard_le hn hg b
  · apply le_csSup
    · refine ⟨4, ?_⟩
      rintro m ⟨b, rfl⟩
      exact gold_normalized_fiber_ncard_le hn hg b
    · exact ⟨1, (gold_normalized_fiber_one_ncard hn hg).symm⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119
open Classical

theorem gcd_index_double_eq_two {n k : ℕ} (hg : Nat.gcd n k = 2)
    (hodd : Odd (n / 2)) : Nat.gcd n (2 * k) = 2 := by
  have hnTwo : 2 ∣ n := by
    rw [← hg]
    exact Nat.gcd_dvd_left n k
  have hkTwo : 2 ∣ k := by
    rw [← hg]
    exact Nat.gcd_dvd_right n k
  have hnrepr : 2 * (n / 2) = n := Nat.mul_div_cancel' hnTwo
  have hkrepr : 2 * (k / 2) = k := Nat.mul_div_cancel' hkTwo
  have hcop : Nat.Coprime (n / 2) (k / 2) := by
    simpa only [hg] using
      (Nat.coprime_div_gcd_div_gcd (m := n) (n := k) (by rw [hg]; decide))
  have htwo : Nat.Coprime 2 (n / 2) := Nat.coprime_two_left.mpr hodd
  calc
    Nat.gcd n (2 * k) =
        Nat.gcd (2 * (n / 2)) (2 * (2 * (k / 2))) := by rw [hnrepr, hkrepr]
    _ = 2 * Nat.gcd (n / 2) (2 * (k / 2)) := Nat.gcd_mul_left 2 _ _
    _ = 2 * Nat.gcd (n / 2) (k / 2) := by
      rw [Nat.Coprime.gcd_mul_left_cancel_right (k / 2) htwo]
    _ = 2 := by rw [hcop.gcd_eq_one, Nat.mul_one]

theorem gold_exponent_gcd {n k : ℕ} (hg : Nat.gcd n k = 2)
    (hodd : Odd (n / 2)) : Nat.gcd (2 ^ k + 1) (2 ^ n - 1) = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro c hcA hcM
  have hfactor : (2 ^ k + 1) * (2 ^ k - 1) = 2 ^ (2 * k) - 1 := by
    rw [Nat.mul_comm 2 k, pow_mul]
    simpa only [pow_two, Nat.mul_one] using
      (mul_self_tsub_mul_self (2 ^ k) (1 : ℕ)).symm
  have hcSquare : c ∣ 2 ^ (2 * k) - 1 := by
    rw [← hfactor]
    exact dvd_mul_of_dvd_left hcA _
  have hcThree : c ∣ 3 := by
    have h := Nat.dvd_gcd hcM hcSquare
    rw [Nat.pow_sub_one_gcd_pow_sub_one, gcd_index_double_eq_two hg hodd] at h
    exact h
  have hkTwo : 2 ∣ k := by
    rw [← hg]
    exact Nat.gcd_dvd_right n k
  have hcMinus : c ∣ 2 ^ k - 1 :=
    hcThree.trans (three_dvd_mersenne_of_even (even_iff_two_dvd.mpr hkTwo))
  have hdiff : (2 ^ k + 1) - (2 ^ k - 1) = 2 := by
    have hpos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    omega
  have hcTwo : c ∣ 2 := by
    rw [← hdiff]
    exact Nat.dvd_sub hcA hcMinus
  apply Nat.dvd_one.mp
  have h31 : Nat.gcd 3 2 = 1 := by decide
  rw [← h31]
  exact Nat.dvd_gcd hcThree hcTwo

theorem gold_exponent_mem_Icc {n k : ℕ} (hn : 3 ≤ n) (hk : k < n) :
    2 ^ k + 1 ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have height : 8 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hdouble : 2 ^ k * 2 ≤ 2 ^ n := by
    simpa only [pow_succ] using
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ n))
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem gold_exponent_admissible {n k : ℕ} (hn : 3 ≤ n) (hk : k < n)
    (hg : Nat.gcd n k = 2) (hodd : Odd (n / 2)) :
    2 ^ k + 1 ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4) := by
  exact Finset.mem_filter.mpr
    ⟨gold_exponent_mem_Icc hn hk, gold_exponent_gcd hg hodd,
      diffUnif_gold_of_gcd_two (by omega) hg⟩

theorem gold_orbit_mem {n k : ℕ} (hn : 3 ≤ n) (hk : k < n)
    (hg : Nat.gcd n k = 2) (hodd : Odd (n / 2)) :
    orbit n (2 ^ k + 1) ∈
      ((Finset.Icc 1 (2 ^ n - 2)).filter
        (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  exact Finset.mem_image.mpr
    ⟨2 ^ k + 1, gold_exponent_admissible hn hk hg hodd, rfl⟩

end

section

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open scoped BigOperators

theorem mem_goldIndices {n k : ℕ} :
    k ∈ goldIndices n ↔ k < n ∧ Nat.gcd n k = 2 := by
  simp only [goldIndices, Finset.mem_filter, Finset.mem_range]

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical

theorem gold_family_subset_admissible {n : ℕ} (hn : 3 ≤ n) (hodd : Odd (n / 2)) :
    goldOrbitFamily n ⊆ ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  exact gold_orbit_mem hn hkn hg hodd

end

section

open OMA.S_oeis_a401119

theorem inverse_exponent_gcd {n : ℕ} (hn : 2 ≤ n) :
    Nat.gcd (2 ^ n - 2) (2 ^ n - 1) = 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hsucc : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
  change Nat.Coprime (2 ^ n - 2) (2 ^ n - 1)
  rw [hsucc, Nat.coprime_self_add_right]
  exact Nat.coprime_one_right _

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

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

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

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
open Classical

theorem gold_index_unit_bounds {n k : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2))
    (hk : k ∈ goldIndices n) :
    0 < 2 ^ k + 1 ∧ 2 ^ k + 1 < 2 ^ n - 1 ∧ Nat.gcd (2 ^ k + 1) (2 ^ n - 1) = 1 := by
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  have him := Finset.mem_Icc.mp (gold_exponent_mem_Icc (by omega : 3 ≤ n) hkn)
  have hq : 4 ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
  exact ⟨by omega, by omega, gold_exponent_gcd hg hodd⟩

end

section

open OMA.S_oeis_a401119

theorem mersenne_inverse_spec {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.ModEq (2 ^ n - 1) (d * mersenneInverse n d) 1 := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, Nat.cast_one]
  exact ZMod.mul_val_inv hd

theorem mersenne_inverse_coprime {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.gcd (mersenneInverse n d) (2 ^ n - 1) = 1 := by
  apply (Nat.coprime_of_mul_modEq_one d ?_).gcd_eq_one
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_eq_of_modEq {n d e : ℕ} (he : e < 2 ^ n - 1)
    (h : Nat.ModEq (2 ^ n - 1) (d * e) 1) : mersenneInverse n d = e := by
  have hcast : (d : ZMod (2 ^ n - 1)) * (e : ZMod (2 ^ n - 1)) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hi := ZMod.inv_eq_of_mul_eq_one _ _ _ hcast
  exact (congrArg ZMod.val hi).trans (ZMod.val_natCast_of_lt he)

theorem mersenne_inverse_involution {n d : ℕ} (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n (mersenneInverse n d) = d := by
  apply mersenne_inverse_eq_of_modEq hdlt
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_one_lt {n : ℕ} (hn : 2 ≤ n) : 1 < 2 ^ n - 1 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem mersenne_inverse_shift {n d t : ℕ} (hn : 2 ≤ n) (ht : t < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n ((2 ^ t * d) % (2 ^ n - 1)) =
      (2 ^ (n - t) * mersenneInverse n d) % (2 ^ n - 1) := by
  have hm := mersenne_one_lt hn
  apply mersenne_inverse_eq_of_modEq (Nat.mod_lt _ (by omega))
  have hs := (Nat.mod_modEq (2 ^ t * d) (2 ^ n - 1)).mul
    (Nat.mod_modEq (2 ^ (n - t) * mersenneInverse n d) (2 ^ n - 1))
  apply hs.trans
  have he : (2 ^ t * d) * (2 ^ (n - t) * mersenneInverse n d) =
      2 ^ n * (d * mersenneInverse n d) := by
    calc
      _ = 2 ^ (t + (n - t)) * (d * mersenneInverse n d) := by rw [pow_add]; ring
      _ = _ := by rw [show t + (n - t) = n by omega]
  rw [he]
  simpa only [one_mul] using (power_period n).mul (mersenne_inverse_spec hd)

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

theorem mersenne_inverse_mem_of_mem {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    mersenneInverse n e ∈ orbit n (mersenneInverse n d) := by
  rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
  have htlt := Finset.mem_range.mp ht
  apply Finset.mem_image.mpr
  refine ⟨(n - t) % n, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  exact (power_index_remainder n (mersenneInverse n d) (n - t)).symm.trans
    (mersenne_inverse_shift hn htlt hd).symm

theorem mersenne_orbit_member_lt {n d e : ℕ} (hn : 2 ≤ n) (he : e ∈ orbit n d) :
    e < 2 ^ n - 1 := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  have hm := mersenne_one_lt hn
  exact Nat.mod_lt _ (by omega)

theorem two_coprime_mersenne {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  apply Nat.coprime_of_mul_modEq_one (2 ^ (n - 1))
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact power_period n

theorem orbit_member_coprime {n d e : ℕ} (hn : 0 < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    Nat.gcd e (2 ^ n - 1) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  have hprod : Nat.Coprime (2 ^ k * d) (2 ^ n - 1) :=
    Nat.coprime_mul_iff_left.mpr ⟨(two_coprime_mersenne hn).pow_left k, hd⟩
  exact (Nat.mod_modEq (2 ^ k * d) (2 ^ n - 1)).gcd_eq.trans hprod

theorem mersenne_inverse_image_orbit {n d : ℕ} (hn : 2 ≤ n) (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).image (mersenneInverse n) = orbit n (mersenneInverse n d) := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact mersenne_inverse_mem_of_mem hn hd hx
  · intro he
    have hi := mersenne_inverse_coprime hd
    have hback := mersenne_inverse_mem_of_mem hn hi he
    rw [mersenne_inverse_involution hdlt hd] at hback
    have hecop := orbit_member_coprime (by omega : 0 < n) hi he
    exact Finset.mem_image.mpr ⟨mersenneInverse n e, hback,
      mersenne_inverse_involution (mersenne_orbit_member_lt hn he) hecop⟩

end

section

open OMA.S_oeis_a401119
open Classical

theorem mem_inverseGoldOrbitFamily {n : ℕ} {u : Finset ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    u ∈ inverseGoldOrbitFamily n ↔
      ∃ k ∈ goldIndices n, orbit n (mersenneInverse n (2 ^ k + 1)) = u := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    obtain ⟨_, hlt, hcop⟩ := gold_index_unit_bounds hn hodd hk
    exact ⟨k, hk, (mersenne_inverse_image_orbit (by omega) hlt hcop).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨_, hlt, hcop⟩ := gold_index_unit_bounds hn hodd hk
    exact Finset.mem_image.mpr ⟨orbit n (2 ^ k + 1),
      Finset.mem_image.mpr ⟨k, hk, rfl⟩, mersenne_inverse_image_orbit (by omega) hlt hcop⟩

end

section

open OMA.S_oeis_a401119

theorem mersenne_inverse_lt {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    mersenneInverse n d < 2 ^ n - 1 := by
  have hm := mersenne_one_lt hn
  let : NeZero (2 ^ n - 1) := ⟨by omega⟩
  exact ZMod.val_lt _

theorem mersenne_inverse_pos {n d : ℕ} (hn : 2 ≤ n) (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    0 < mersenneInverse n d := by
  have hm := mersenne_one_lt hn
  have hs := mersenne_inverse_spec hd
  change (d * mersenneInverse n d) % (2 ^ n - 1) = 1 % (2 ^ n - 1) at hs
  by_contra! h
  have hz : mersenneInverse n d = 0 := by omega
  rw [hz, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hm] at hs
  omega

end

section

open OMA.S_oeis_a401119
open Classical

theorem inverse_gold_family_subset_admissible {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    inverseGoldOrbitFamily n ⊆ ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  intro u hu
  rcases (mem_inverseGoldOrbitFamily hn hodd).mp hu with ⟨k, hk, rfl⟩
  have htwo : 2 ≤ n := by omega
  obtain ⟨hkpos, _, hkcop⟩ := gold_index_unit_bounds hn hodd hk
  have hpos := mersenne_inverse_pos htwo hkcop
  have hlt := mersenne_inverse_lt htwo (2 ^ k + 1)
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) htwo
  have hprod := mersenne_inverse_spec hkcop
  change ((2 ^ k + 1) * mersenneInverse n (2 ^ k + 1)) % (2 ^ n - 1) = 1 % (2 ^ n - 1) at hprod
  rw [Nat.mod_eq_of_lt (mersenne_one_lt htwo)] at hprod
  have hdu := diffUnif_eq_of_mod_inverse n (2 ^ k + 1) (mersenneInverse n (2 ^ k + 1))
    (by omega) (by omega) (by omega) hprod
  have hfour := diffUnif_gold_of_gcd_two htwo (mem_goldIndices.mp hk).2
  exact Finset.mem_image.mpr ⟨mersenneInverse n (2 ^ k + 1),
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      mersenne_inverse_coprime hkcop, hdu.symm.trans hfour⟩, rfl⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical

theorem kasami_exponent_add (k : ℕ) :
    kasamiExponent k + 2 ^ k = 2 ^ (2 * k) + 1 := by
  have hle : 2 ^ k ≤ 2 ^ (2 * k) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 2 * k)
  unfold kasamiExponent
  omega

theorem kasami_derivative_mul_identity (k : ℕ) (x : K) :
    ((x + 1) ^ kasamiExponent k + x ^ kasamiExponent k + 1) *
        (x * (x + 1)) ^ (2 ^ k) =
      (x ^ (2 ^ k) + x) ^ (2 ^ k + 1) := by
  have htwice : (x ^ (2 ^ k)) ^ (2 ^ k) = x ^ (2 ^ (2 * k)) := by
    rw [← pow_mul, ← pow_add, ← two_mul]
  calc
    ((x + 1) ^ kasamiExponent k + x ^ kasamiExponent k + 1) *
        (x * (x + 1)) ^ (2 ^ k) =
      (x + 1) ^ (kasamiExponent k + 2 ^ k) * x ^ (2 ^ k) +
        x ^ (kasamiExponent k + 2 ^ k) * (x + 1) ^ (2 ^ k) +
        x ^ (2 ^ k) * (x + 1) ^ (2 ^ k) := by
      rw [mul_pow, pow_add (x + 1) (kasamiExponent k) (2 ^ k),
        pow_add x (kasamiExponent k) (2 ^ k)]
      ring
    _ = (x + 1) ^ (2 ^ (2 * k) + 1) * x ^ (2 ^ k) +
        x ^ (2 ^ (2 * k) + 1) * (x + 1) ^ (2 ^ k) +
        x ^ (2 ^ k) * (x + 1) ^ (2 ^ k) := by
      rw [kasami_exponent_add]
    _ = ((x ^ (2 ^ (2 * k)) + 1) * (x + 1)) * x ^ (2 ^ k) +
        (x ^ (2 ^ (2 * k)) * x) * (x ^ (2 ^ k) + 1) +
        x ^ (2 ^ k) * (x ^ (2 ^ k) + 1) := by
      rw [pow_succ, pow_succ,
        add_pow_char_pow x 1 2 (2 * k), one_pow,
        add_pow_char_pow x 1 2 k, one_pow]
    _ = (x ^ (2 ^ (2 * k)) * x * x ^ (2 ^ k) +
          x ^ (2 ^ (2 * k)) * x * x ^ (2 ^ k)) +
        (x ^ (2 ^ k) + x ^ (2 ^ k)) +
        (x ^ (2 ^ (2 * k)) + x ^ (2 ^ k)) * (x ^ (2 ^ k) + x) := by ring
    _ = (x ^ (2 ^ (2 * k)) + x ^ (2 ^ k)) * (x ^ (2 ^ k) + x) := by
      simp only [CharTwo.add_self_eq_zero, zero_add]
    _ = (x ^ (2 ^ k) + x) ^ (2 ^ k + 1) := by
      rw [pow_succ, add_pow_char_pow, htwice]

theorem kasami_exponent_positive (k : ℕ) : 0 < kasamiExponent k := by
  unfold kasamiExponent
  omega

theorem kasami_derivative_one_iff (k : ℕ) (x : K) :
    (x + 1) ^ kasamiExponent k + x ^ kasamiExponent k = 1 ↔
      x ^ (2 ^ k) = x := by
  have hd : kasamiExponent k ≠ 0 := Nat.ne_of_gt (kasami_exponent_positive k)
  by_cases hx0 : x = 0
  · simp [hx0, hd]
  by_cases hx1 : x = 1
  · simp [hx1, CharTwo.add_self_eq_zero, hd]
  have hxplus : x + 1 ≠ 0 := add_one_ne_zero_of_ne_one hx1
  have hden : (x * (x + 1)) ^ (2 ^ k) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hx0 hxplus)
  constructor
  · intro h
    have hid := kasami_derivative_mul_identity k x
    rw [h, CharTwo.add_self_eq_zero, zero_mul] at hid
    have hz : x ^ (2 ^ k) + x = 0 :=
      (pow_eq_zero_iff (Nat.succ_ne_zero ((2 : ℕ) ^ k))).mp hid.symm
    exact CharTwo.add_eq_zero.mp hz
  · intro h
    have hid := kasami_derivative_mul_identity k x
    rw [h, CharTwo.add_self_eq_zero, zero_pow (Nat.succ_ne_zero ((2 : ℕ) ^ k))] at hid
    have hz := (mul_eq_zero.mp hid).resolve_right hden
    exact CharTwo.add_eq_zero.mp hz

theorem kasami_fiber_one_ncard {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2) :
    Set.ncard {x : GaloisField 2 n |
      (x + 1) ^ kasamiExponent k + x ^ kasamiExponent k = 1} = 4 := by
  have hset : {x : GaloisField 2 n |
      (x + 1) ^ kasamiExponent k + x ^ kasamiExponent k = 1} =
      {x : GaloisField 2 n | goldLinear k x = 0} := by
    ext x
    change ((x + 1) ^ kasamiExponent k + x ^ kasamiExponent k = 1) ↔
      (x ^ (2 ^ k) + x = 0)
    rw [kasami_derivative_one_iff, CharTwo.add_eq_zero]
  rw [hset]
  exact gold_kernel_ncard hn hg

theorem four_le_diffUnif_kasami {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2) :
    4 ≤ OMA.S_oeis_a401119.diffUnif n (kasamiExponent k) := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨a, ha, b, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨1, one_ne_zero, 1, (kasami_fiber_one_ncard hn hg).symm⟩

end

section

open OMA.S_oeis_a401119

theorem gold_power_preimage {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n/2)) :
    ∃ root : GaloisField 2 n → GaloisField 2 n, ∀ x, (root x)^(2^k+1) = x := by
  let d := 2^k+1
  let e := mersenneInverse n d
  have hc : Nat.gcd d (2^n-1) = 1 := gold_exponent_gcd hg ho
  have hpos : 0 < e := mersenne_inverse_pos hn hc
  have hmod := mersenne_inverse_spec hc
  change (d*e)%(2^n-1) = 1%(2^n-1) at hmod
  rw [Nat.mod_eq_of_lt (mersenne_one_lt hn)] at hmod
  refine ⟨fun x => x^e, ?_⟩
  intro x
  exact power_comp_mod_inverse n e d (by omega) (Nat.ne_of_gt hpos)
    (Nat.succ_ne_zero (2^k)) (by rw [Nat.mul_comm e d]; exact hmod) x

theorem kasami_cube_factor (k : ℕ) :
    (2 ^ k + 1) * kasamiExponent k = (2 ^ k) ^ 3 + 1 := by
  have ha := kasami_exponent_add k
  rw [show 2 * k = k + k by omega, pow_add] at ha
  have hb : (2 ^ k + 1) * (kasamiExponent k + 2 ^ k) =
      (2 ^ k + 1) * (2 ^ k * 2 ^ k + 1) := congrArg (fun z => (2 ^ k + 1) * z) ha
  nlinarith

theorem kasami_graph_image {K : Type*} [Field K] (k : ℕ) (u : K) :
    (u^(2^k+1))^kasamiExponent k = u^((2^k)^3+1) := by
  rw [← pow_mul, kasami_cube_factor]

theorem kasami_normalized_fiber_of_pair_sums {n k : ℕ} (hn : 2 ≤ n)
    (hg : Nat.gcd n k = 2) (ho : Odd (n/2))
    (hrigid : ∀ u v w z : GaloisField 2 n,
      u^(2^k+1) + v^(2^k+1) = w^(2^k+1) + z^(2^k+1) →
      u^((2^k)^3+1) + v^((2^k)^3+1) = w^((2^k)^3+1) + z^((2^k)^3+1) →
      u+v=w+z) (b : GaloisField 2 n) :
    (differenceFiber (kasamiExponent k) 1 b).ncard ≤ 4 := by
  classical
  obtain ⟨root, hroot⟩ := gold_power_preimage hn hg ho
  have hinj : Function.Injective root := by
    intro x y hxy
    calc
      x = (root x)^(2^k+1) := (hroot x).symm
      _ = (root y)^(2^k+1) := congrArg (fun u : GaloisField 2 n => u^(2^k+1)) hxy
      _ = y := hroot y
  have hdom (x : GaloisField 2 n) :
      (root x)^(2^k+1)+(root (x+1))^(2^k+1)=1 := by
    rw [hroot, hroot, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have himg (x : GaloisField 2 n) (hx : x ∈ differenceFiber (kasamiExponent k) 1 b) :
      (root x)^((2^k)^3+1)+(root (x+1))^((2^k)^3+1)=b := by
    rw [← kasami_graph_image, ← kasami_graph_image, hroot, hroot, add_comm]
    exact hx
  by_cases hA : ∃ z : GaloisField 2 n, z ∈ differenceFiber (kasamiExponent k) 1 b
  · obtain ⟨z, hz⟩ := hA
    let r := root z + root (z+1)
    have hr : r ≠ 0 := by
      intro hz0
      have he : root z = root (z+1) := CharTwo.add_eq_zero.mp hz0
      have hh := (hdom z)
      rw [← he, CharTwo.add_self_eq_zero] at hh
      exact zero_ne_one hh
    have hle : (differenceFiber (kasamiExponent k) 1 b).ncard ≤
        (differenceFiber (2^k+1) r (1 : GaloisField 2 n)).ncard := by
      apply Set.ncard_le_ncard_of_injOn root
      · intro x hx
        have hpair : root x + root (x+1) = r :=
          hrigid _ _ _ _ ((hdom x).trans (hdom z).symm) ((himg x hx).trans (himg z hz).symm)
        have hv : root x + r = root (x+1) := by
          rw [← hpair, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        change (root x + r)^(2^k+1) + (root x)^(2^k+1) = 1
        rw [hv, add_comm]
        exact hdom x
      · exact hinj.injOn
    exact hle.trans ((ncard_differenceFiber_le_diffUnif n (2^k+1) r 1 hr).trans
      (diffUnif_gold_of_gcd_two hn hg).le)
  · have he : differenceFiber (kasamiExponent k) 1 b = ∅ := by
      ext u
      change u ∈ differenceFiber (kasamiExponent k) 1 b ↔ False
      exact ⟨fun hu => hA ⟨u,hu⟩, False.elim⟩
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _

theorem diffUnif_kasami_of_pair_sums {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n/2))
    (hrigid : ∀ u v w z : GaloisField 2 n,
      u^(2^k+1) + v^(2^k+1) = w^(2^k+1) + z^(2^k+1) →
      u^((2^k)^3+1) + v^((2^k)^3+1) = w^((2^k)^3+1) + z^((2^k)^3+1) →
      u+v=w+z) : diffUnif n (kasamiExponent k) = 4 := by
  apply le_antisymm _ (four_le_diffUnif_kasami hn hg)
  rw [diffUnif_eq_normalized]
  apply csSup_le
  · exact ⟨(differenceFiber (kasamiExponent k) (1 : GaloisField 2 n) 0).ncard, 0, rfl⟩
  · rintro m ⟨b, rfl⟩
    exact kasami_normalized_fiber_of_pair_sums hn hg ho hrigid b

end

section

open scoped BigOperators

noncomputable def kasamiFrobenius (n k : ℕ) : GaloisField 2 n ≃+* GaloisField 2 n :=
  RingEquiv.ofBijective (iterateFrobenius (GaloisField 2 n) 2 k)
    ⟨(iterateFrobenius (GaloisField 2 n) 2 k).injective,
      Finite.injective_iff_surjective.mp (iterateFrobenius (GaloisField 2 n) 2 k).injective⟩

end

section

open scoped BigOperators
open Module Submodule
variable {K : Type*} [Field K]

def kasamiVectorStep (σ : K ≃+* K) (v : Fin 4 → K) : Fin 4 → K := fun i => σ (v i)

theorem kasami_pair_span_dim (u v : Fin 4 → K) (hu : u ≠ 0)
    (hind : ∀ c : K, c • u ≠ v) : Module.finrank K (Submodule.span K ({u, v} : Set (Fin 4 → K))) = 2 := by
  have hli : LinearIndependent K ![v, u] := linearIndependent_fin2.mpr ⟨hu, hind⟩
  have hrange : Set.range ![v, u] = ({u, v} : Set (Fin 4 → K)) := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  have hd := finrank_span_eq_card hli
  rw [hrange, Fintype.card_fin] at hd
  exact hd

theorem kasami_four_dim_recurrence (a b c p q : Fin 4 → K)
    (ha : a ≠ 0) (hab : ∀ z : K, z • a ≠ b)
    (hp : p ≠ 0) (hpq : ∀ z : K, z • p ≠ q)
    (hpa : dotProduct p a = 0) (hqa : dotProduct q a = 0)
    (hpb : dotProduct p b = 0) (hqb : dotProduct q b = 0)
    (hpc : dotProduct p c = 0) (hqc : dotProduct q c = 0) :
    ∃ A B : K, A • a + B • b = c := by
  let F : LinearMap.BilinForm K (Fin 4 → K) := dotProductBilin K K
  have hF : F.Nondegenerate := by
    constructor
    · intro v hv
      funext i
      exact (dotProduct_single_one v i).symm.trans (hv (Pi.single i 1))
    · intro v hv
      funext i
      exact (single_one_dotProduct i v).symm.trans (hv (Pi.single i 1))
  let U := Submodule.span K ({a, b} : Set (Fin 4 → K))
  let W := Submodule.span K ({p, q} : Set (Fin 4 → K))
  have hmem (v : Fin 4 → K) (hpv : dotProduct p v = 0) (hqv : dotProduct q v = 0) :
      v ∈ F.orthogonal W := by
    intro w hw
    rcases Submodule.mem_span_pair.mp hw with ⟨r, s, rfl⟩
    change dotProduct (r • p + s • q) v = 0
    simp only [add_dotProduct, smul_dotProduct, hpv, hqv, smul_zero, zero_add]
  have hle : U ≤ F.orthogonal W := by
    apply Submodule.span_le.mpr
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hmem _ hpa hqa
    · exact hmem _ hpb hqb
  have hu : Module.finrank K U = 2 := kasami_pair_span_dim a b ha hab
  have hw : Module.finrank K W = 2 := kasami_pair_span_dim p q hp hpq
  have hr := LinearMap.BilinForm.finrank_orthogonal hF W
  rw [Module.finrank_fin_fun, hw] at hr
  have heq : U = F.orthogonal W := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hc : c ∈ U := by rw [heq]; exact hmem c hpc hqc
  exact Submodule.mem_span_pair.mp hc

theorem kasami_vector_step_add (σ : K ≃+* K) (v w : Fin 4 → K) :
    kasamiVectorStep σ (v + w) = kasamiVectorStep σ v + kasamiVectorStep σ w := by
  funext i
  exact map_add σ (v i) (w i)

theorem kasami_vector_step_dot (σ : K ≃+* K) (v w : Fin 4 → K) :
    dotProduct (kasamiVectorStep σ v) (kasamiVectorStep σ w) = σ (dotProduct v w) := by
  simp only [kasamiVectorStep, dotProduct, map_sum, map_mul]

theorem kasami_vector_step_injective (σ : K ≃+* K) : Function.Injective (kasamiVectorStep σ) := by
  intro v w h
  exact funext fun i => σ.injective (congrFun h i)

theorem kasami_vector_step_smul (σ : K ≃+* K) (a : K) (v : Fin 4 → K) :
    kasamiVectorStep σ (a • v) = σ a • kasamiVectorStep σ v := by
  funext i
  exact map_mul σ a (v i)

theorem kasami_four_coordinate_orthogonality (σ : K ≃+* K) (m : ℕ) (hm : Odd m)
    (hperiod : ∀ z : K, (σ : K → K)^[m] z = z) (x : Fin 4 → K)
    (h1 : ∑ i, x i * σ (x i) = 0)
    (h3 : ∑ i, x i * (σ : K → K)^[3] (x i) = 0) : ∑ i, x i * x i = 0 := by
  by_cases hx : x = 0
  · subst x
    simp
  let v (t : ℕ) : Fin 4 → K := fun i => (σ : K → K)^[t] (x i)
  have hs (t : ℕ) : v (t + 1) = kasamiVectorStep σ (v t) := by
    funext i
    exact Function.iterate_succ_apply' (σ : K → K) t (x i)
  have hnext (i j : ℕ) (h : dotProduct (v i) (v j) = 0) :
      dotProduct (v (i + 1)) (v (j + 1)) = 0 := by
    rw [hs i, hs j, kasami_vector_step_dot, h, map_zero]
  have h01 : dotProduct (v 0) (v 1) = 0 := h1
  have h03 : dotProduct (v 0) (v 3) = 0 := h3
  have h12 := hnext 0 1 h01
  have h23 := hnext 1 2 h12
  have h34 := hnext 2 3 h23
  have h14 := hnext 0 3 h03
  have hrec0 : ∃ A B : K, A • v 0 + B • v 2 = v 4 := by
    by_cases hd : ∃ z : K, z • v 0 = v 2
    · obtain ⟨z, hz⟩ := hd
      have h2 : σ z • v 1 = v 3 := by
        simpa only [kasami_vector_step_smul, ← hs] using congrArg (kasamiVectorStep σ) hz
      have h4 : σ (σ z) • v 2 = v 4 := by
        simpa only [kasami_vector_step_smul, ← hs] using congrArg (kasamiVectorStep σ) h2
      exact ⟨0, σ (σ z), by rw [zero_smul, zero_add, h4]⟩
    · have ha : v 0 ≠ 0 := hx
      have hp : v 1 ≠ 0 := by
        intro h
        apply hx
        funext i
        apply σ.injective
        have hzero : σ (x i) = 0 := congrFun h i
        exact hzero.trans (map_zero σ).symm
      have hpi (z : K) : z • v 1 ≠ v 3 := by
        intro h
        apply hd
        refine ⟨σ.symm z, kasami_vector_step_injective σ ?_⟩
        calc
          kasamiVectorStep σ (σ.symm z • v 0) = z • v 1 := by
            rw [kasami_vector_step_smul, σ.apply_symm_apply, ← hs]
          _ = v 3 := h
          _ = kasamiVectorStep σ (v 2) := hs 2
      exact kasami_four_dim_recurrence (v 0) (v 2) (v 4) (v 1) (v 3)
        ha (fun z h => hd ⟨z, h⟩) hp hpi
        ((dotProduct_comm _ _).trans h01) ((dotProduct_comm _ _).trans h03) h12
        ((dotProduct_comm _ _).trans h23) h14 h34
  have hrec (t : ℕ) : ∃ A B : K, A • v t + B • v (t + 2) = v (t + 4) := by
    induction t with
    | zero => exact hrec0
    | succ t ih =>
      obtain ⟨A, B, h⟩ := ih
      refine ⟨σ A, σ B, ?_⟩
      simpa only [kasami_vector_step_add, kasami_vector_step_smul, ← hs] using
        congrArg (kasamiVectorStep σ) h
  have hodd (j : ℕ) : dotProduct (v 0) (v (2 * j + 1)) = 0 ∧
      dotProduct (v 0) (v (2 * j + 3)) = 0 := by
    induction j with
    | zero => exact ⟨h01, h03⟩
    | succ j ih =>
      obtain ⟨A, B, hh⟩ := hrec (2 * j + 1)
      constructor
      · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega]
        exact ih.2
      · rw [show 2 * (j + 1) + 3 = (2 * j + 1) + 4 by omega, ← hh,
          dotProduct_add, dotProduct_smul, dotProduct_smul, ih.1]
        have hprev : dotProduct (v 0) (v ((2 * j + 1) + 2)) = 0 := ih.2
        rw [hprev, smul_zero, smul_zero, zero_add]
  obtain ⟨j, hj⟩ := hm
  have hlast : dotProduct (v 0) (v m) = 0 := by
    rw [show m = 2 * j + 1 by omega]
    exact (hodd j).1
  have hv : v m = x := funext fun i => hperiod (x i)
  rw [hv] at hlast
  exact hlast

end

section

open scoped BigOperators

theorem kasami_sum_four {K A : Type*} [AddCommMonoid A] (u v w z : K) (f : K → A) :
    (∑ i : Fin 4, f (![u, v, w, z] i)) = (f u + f v) + (f w + f z) := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem kasami_four_powers {K : Type*} [Field K] [CharP K 2] (d : ℕ) (u v w z : K)
    (h : u ^ d + v ^ d = w ^ d + z ^ d) :
    (∑ i : Fin 4, (![u, v, w, z] i) ^ d) = 0 := by
  rw [kasami_sum_four u v w z (fun y => y ^ d)]
  exact CharTwo.add_eq_zero.mpr h

theorem kasami_frobenius_apply (n k : ℕ) (x : GaloisField 2 n) :
    kasamiFrobenius n k x = x ^ (2 ^ k) := by
  change iterateFrobenius (GaloisField 2 n) 2 k x = _
  rw [iterateFrobenius_def]

theorem kasami_frobenius_iterate (n k r : ℕ) (x : GaloisField 2 n) :
    (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[r] x =
      iterateFrobenius (GaloisField 2 n) 2 (k * r) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Nat.mul_succ, iterateFrobenius_add_apply]
    simp only [kasami_frobenius_apply, iterateFrobenius_def]

theorem kasami_frobenius_iterate_pow (n k r : ℕ) (x : GaloisField 2 n) :
    (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[r] x =
      x ^ ((2 ^ k) ^ r) := by
  rw [kasami_frobenius_iterate, iterateFrobenius_def, pow_mul]

theorem kasami_frobenius_period {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (x : GaloisField 2 n) :
    (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[n / 2] x = x := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 n (by omega)
  have hbase (z : GaloisField 2 n) : iterateFrobenius (GaloisField 2 n) 2 n z = z := by
    rw [iterateFrobenius_def, ← hcard]
    exact FiniteField.pow_card z
  have hmultiple (t : ℕ) : iterateFrobenius (GaloisField 2 n) 2 (n * t) x = x := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, iterateFrobenius_add_apply, hbase, ih]
  have htwoN : 2 ∣ n := by simpa only [hg] using Nat.gcd_dvd_left n k
  have htwoK : 2 ∣ k := by simpa only [hg] using Nat.gcd_dvd_right n k
  obtain ⟨t, ht⟩ := htwoK
  have hdiv : 2 * (n / 2) = n := by omega
  have hkm : k * (n / 2) = n * t := by
    calc
      k * (n / 2) = (2 * t) * (n / 2) := by rw [ht]
      _ = (2 * (n / 2)) * t := by ring
      _ = n * t := by rw [hdiv]
  rw [kasami_frobenius_iterate, hkm, hmultiple]

theorem kasami_pair_sum_rigidity {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n / 2)) (u v w z : GaloisField 2 n)
    (hfirst : u ^ (2 ^ k + 1) + v ^ (2 ^ k + 1) =
      w ^ (2 ^ k + 1) + z ^ (2 ^ k + 1))
    (hthird : u ^ ((2 ^ k) ^ 3 + 1) + v ^ ((2 ^ k) ^ 3 + 1) =
      w ^ ((2 ^ k) ^ 3 + 1) + z ^ ((2 ^ k) ^ 3 + 1)) : u + v = w + z := by
  let x : Fin 4 → GaloisField 2 n := ![u, v, w, z]
  have h1 : (∑ i, x i * kasamiFrobenius n k (x i)) = 0 := by
    simpa only [x, kasami_frobenius_apply, ← pow_succ'] using
      kasami_four_powers (2 ^ k + 1) u v w z hfirst
  have h3 : (∑ i, x i *
      (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[3] (x i)) = 0 := by
    simpa only [x, kasami_frobenius_iterate_pow, ← pow_succ'] using
      kasami_four_powers ((2 ^ k) ^ 3 + 1) u v w z hthird
  have h0 := kasami_four_coordinate_orthogonality (kasamiFrobenius n k) (n / 2) ho
    (kasami_frobenius_period hn hg) x h1 h3
  have hsq : u * u + v * v = w * w + z * z := by
    apply CharTwo.add_eq_zero.mp
    exact (kasami_sum_four u v w z (fun y => y * y)).symm.trans h0
  apply (kasamiFrobenius n 1).injective
  rw [map_add, map_add]
  simpa only [kasami_frobenius_apply, pow_one, pow_two] using hsq

end

section

open OMA.S_oeis_a401119
open Classical

theorem diffUnif_kasami_of_gcd_two {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n/2)) : diffUnif n (kasamiExponent k) = 4 :=
  diffUnif_kasami_of_pair_sums hn hg ho (kasami_pair_sum_rigidity hn hg ho)

end

section

open OMA.S_oeis_a401119

theorem even_plus_exponent_coprime {n k : ℕ} (hn : 0 < n) (hne : Even n)
    (hke : Even k) (hodd : Odd (n / 2)) : Nat.gcd (2 ^ k + 1) (2 ^ n - 1) = 1 := by
  have hnrepr : 2 * (n / 2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hne)
  have hkrepr : 2 * (k / 2) = k := Nat.mul_div_cancel' (even_iff_two_dvd.mp hke)
  have hexp : k * (n / 2) = n * (k / 2) := by
    calc
      k * (n / 2) = (2 * (k / 2)) * (n / 2) := by rw [hkrepr]
      _ = (2 * (n / 2)) * (k / 2) := by ring
      _ = n * (k / 2) := by rw [hnrepr]
  have hpow : Nat.ModEq (2 ^ n - 1) ((2 ^ k) ^ (n / 2)) 1 := by
    rw [← pow_mul, hexp, pow_mul]
    simpa only [one_pow] using (power_period n).pow (k / 2)
  apply Nat.gcd_eq_one_iff.mpr
  intro c hcplus hcmod
  have hodddiv : 2 ^ k + 1 ∣ (2 ^ k) ^ (n / 2) + 1 := by
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (2 ^ k) 1
  have hminus : c ∣ (2 ^ k) ^ (n / 2) - 1 := hcmod.trans hpow.symm.dvd'
  have htwo := Nat.dvd_sub (hcplus.trans hodddiv) hminus
  have hp : 0 < (2 ^ k) ^ (n / 2) := pow_pos (pow_pos (by decide : 0 < 2) k) _
  rw [show (2 ^ k) ^ (n / 2) + 1 - ((2 ^ k) ^ (n / 2) - 1) = 2 by omega] at htwo
  have hone := Nat.dvd_gcd htwo hcmod
  rw [(two_coprime_mersenne hn).gcd_eq_one] at hone
  exact Nat.dvd_one.mp hone

theorem kasami_exponent_gcd_of_even {n k : ℕ} (hn : 0 < n) (hne : Even n)
    (hke : Even k) (hodd : Odd (n / 2)) : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1 := by
  have h3ke : Even (3 * k) :=
    even_iff_two_dvd.mpr (dvd_mul_of_dvd_right (even_iff_two_dvd.mp hke) 3)
  have hunit := even_plus_exponent_coprime hn hne h3ke hodd
  have hdiv : kasamiExponent k ∣ 2 ^ (3 * k) + 1 := by
    rw [show 3 * k = k * 3 by omega, pow_mul, ← kasami_cube_factor]
    exact dvd_mul_left _ _
  apply Nat.gcd_eq_one_iff.mpr
  intro c hc hcm
  exact Nat.gcd_eq_one_iff.mp hunit c (hc.trans hdiv) hcm

theorem kasami_exponent_gcd {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (hodd : Odd (n / 2)) : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1 := by
  have hne : 2 ∣ n := hg ▸ Nat.gcd_dvd_left n k
  have hke : 2 ∣ k := hg ▸ Nat.gcd_dvd_right n k
  exact kasami_exponent_gcd_of_even (by omega) (even_iff_two_dvd.mpr hne)
    (even_iff_two_dvd.mpr hke) hodd

end

section

open OMA.S_oeis_a401119
open Classical

theorem diffUnif_inverse_kasami_of_gcd_two {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n/2)) : diffUnif n (mersenneInverse n (kasamiExponent k)) = 4 := by
  let d := kasamiExponent k
  let e := mersenneInverse n d
  have hc : Nat.gcd d (2^n-1) = 1 := kasami_exponent_gcd hn hg ho
  have hp : 0 < e := mersenne_inverse_pos hn hc
  have hm := mersenne_inverse_spec hc
  change (d*e)%(2^n-1) = 1%(2^n-1) at hm
  rw [Nat.mod_eq_of_lt (mersenne_one_lt hn)] at hm
  exact (diffUnif_eq_of_mod_inverse n d e (by omega) (Nat.ne_of_gt (kasami_exponent_positive k))
    (Nat.ne_of_gt hp) hm).symm.trans (diffUnif_kasami_of_gcd_two hn hg ho)

theorem inverse_kasami_orbit_mem {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2) (ho : Odd (n/2)) :
    orbit n (mersenneInverse n (kasamiExponent k)) ∈ ((Finset.Icc 1 (2^n-2)).filter
      (fun d => Nat.gcd d (2^n-1)=1 ∧ diffUnif n d=4)).image (orbit n) := by
  let d := kasamiExponent k
  let e := mersenneInverse n d
  have hc : Nat.gcd d (2^n-1) = 1 := kasami_exponent_gcd hn hg ho
  have hpos : 0 < e := mersenne_inverse_pos hn hc
  have hlt : e < 2^n-1 := mersenne_inverse_lt hn d
  have hq : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    mersenne_inverse_coprime hc, diffUnif_inverse_kasami_of_gcd_two hn hg ho⟩,rfl⟩

theorem mersenne_inverse_mod_base (n d : ℕ) :
    mersenneInverse n (d % (2 ^ n - 1)) = mersenneInverse n d := by
  have he : ((d % (2 ^ n - 1) : ℕ) : ZMod (2 ^ n - 1)) = (d : ZMod (2 ^ n - 1)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)
  exact congrArg (fun z : ZMod (2 ^ n - 1) => (z⁻¹).val) he

end

section

open OMA.S_oeis_a401119

theorem orbit_mod_base (n d : ℕ) :
    orbit n (d % (2 ^ n - 1)) = orbit n d := by
  simp only [orbit, Nat.mul_mod, Nat.mod_mod]

end

section

open OMA.S_oeis_a401119
open Classical

theorem mersenne_inverse_image_orbit_unit {n d : ℕ} (hn : 2 ≤ n) (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).image (mersenneInverse n) = orbit n (mersenneInverse n d) := by
  have hm := mersenne_one_lt hn
  have hc := (Nat.mod_modEq d (2 ^ n - 1)).gcd_eq.trans hd
  have hh := mersenne_inverse_image_orbit hn (Nat.mod_lt d (by omega : 0 < 2 ^ n - 1)) hc
  simpa only [orbit_mod_base, mersenne_inverse_mod_base] using hh

theorem mem_inverseKasamiOrbitFamily {n : ℕ} {u : Finset ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    u ∈ inverseKasamiOrbitFamily n ↔
      ∃ k ∈ goldIndices n, orbit n (mersenneInverse n (kasamiExponent k)) = u := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have hcop := kasami_exponent_gcd (by omega : 2 ≤ n) (mem_goldIndices.mp hk).2 hodd
    exact ⟨k, hk, (mersenne_inverse_image_orbit_unit (by omega) hcop).symm⟩
  · rintro ⟨k, hk, rfl⟩
    have hcop := kasami_exponent_gcd (by omega : 2 ≤ n) (mem_goldIndices.mp hk).2 hodd
    exact Finset.mem_image.mpr ⟨orbit n (kasamiExponent k),
      Finset.mem_image.mpr ⟨k, hk, rfl⟩, mersenne_inverse_image_orbit_unit (by omega) hcop⟩

theorem inverse_kasami_family_subset_admissible {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    inverseKasamiOrbitFamily n ⊆ ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  intro u hu
  rcases (mem_inverseKasamiOrbitFamily hn hodd).mp hu with ⟨k, hk, rfl⟩
  exact inverse_kasami_orbit_mem (by omega) (mem_goldIndices.mp hk).2 hodd

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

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

theorem kasami_reduced_exponent_domain {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (hodd : Odd (n / 2)) :
    kasamiExponent k % (2 ^ n - 1) ∈ Finset.Icc 1 (2 ^ n - 2) ∧
      Nat.gcd (kasamiExponent k % (2 ^ n - 1)) (2 ^ n - 1) = 1 := by
  have hm : kasamiExponent k % (2 ^ n - 1) ∈ orbit n (kasamiExponent k) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul]
  have hcop := kasami_exponent_gcd hn hg hodd
  exact ⟨orbit_member_Icc hn hcop hm, orbit_member_coprime (by omega) hcop hm⟩

end

section

open OMA.S_oeis_a401119
open Classical

theorem kasami_family_subset_admissible {n : ℕ} (hn : 2 ≤ n) (ho : Odd (n/2)) :
    kasamiOrbitFamily n ⊆ ((Finset.Icc 1 (2^n-2)).filter
      (fun d => Nat.gcd d (2^n-1)=1 ∧ diffUnif n d=4)).image (orbit n) := by
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k,hk,rfl⟩
  have hg := (mem_goldIndices.mp hk).2
  obtain ⟨hdr,hcop⟩ := kasami_reduced_exponent_domain hn hg ho
  have hpos := (Finset.mem_Icc.mp hdr).1
  have h := diffUnif_mod n (kasamiExponent k) (by omega) (Nat.ne_of_gt (kasami_exponent_positive k))
    (Nat.ne_of_gt hpos)
  exact Finset.mem_image.mpr ⟨kasamiExponent k % (2^n-1),
    Finset.mem_filter.mpr ⟨hdr,hcop,h.symm.trans (diffUnif_kasami_of_gcd_two hn hg ho)⟩,
    orbit_mod_base n (kasamiExponent k)⟩

theorem explicit_orbit_family_subset {n : ℕ} (hn : 14 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    explicitOrbitFamily n ⊆ ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  apply Finset.insert_subset_iff.mpr
  have htwo : 2 ≤ n := by omega
  refine ⟨?_, ?_⟩
  · apply Finset.mem_image.mpr
    refine ⟨2 ^ n - 2, Finset.mem_filter.mpr ⟨?_, inverse_exponent_gcd htwo,
      diffUnif_inverse htwo heven⟩, rfl⟩
    have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) htwo
    exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with hg | hk
    · rcases Finset.mem_union.mp hg with hg | hi
      · exact gold_family_subset_admissible (by omega) hodd hg
      · exact inverse_gold_family_subset_admissible (by omega) hodd hi
    · rcases Finset.mem_union.mp hk with hk | hi
      · exact kasami_family_subset_admissible htwo hodd hk
      · exact inverse_kasami_family_subset_admissible (by omega) hodd hi

end

section

variable {K : Type*} [Field K] [CharP K 2]

def blExponent (k : ℕ) : ℕ := 2 ^ (2 * k) + 2 ^ k + 1

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119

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

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical

theorem inverse_orbit_member_lower {n e : ℕ} (hn : 2 ≤ n)
    (he : e ∈ orbit n (2 ^ n - 2)) :
    2 ^ (n - 1) - 1 ≤ e := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  have hkn : k < n := Finset.mem_range.mp hk
  have hplt : 2 ^ k < 2 ^ n - 1 := power_lt_modulus hn hkn
  have hppos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  have hqpos : 0 < 2 ^ n := pow_pos (by decide : 0 < 2) n
  have hdecomp : 2 ^ k * (2 ^ n - 2) =
      (2 ^ k - 1) * (2 ^ n - 1) + (2 ^ n - 1 - 2 ^ k) := by
    have hp : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    have hq : 2 ^ n - 2 + 1 = 2 ^ n - 1 := by omega
    have ht : 2 ^ n - 1 - 2 ^ k + 2 ^ k = 2 ^ n - 1 := by omega
    nlinarith
  have hmod : (2 ^ k * (2 ^ n - 2)) % (2 ^ n - 1) =
      2 ^ n - 1 - 2 ^ k := by
    rw [hdecomp]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
      Nat.zero_mod, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have hple : 2 ^ k ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hdouble : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  omega

end

section

open OMA.S_oeis_a401119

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

end

section

open OMA.S_oeis_a401119
open Classical

noncomputable def brackenNamedOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  {orbit n (blExponent (n / 4)), orbit n (mersenneInverse n (blExponent (n / 4))),
    orbit n (2 ^ n - 2)}

noncomputable def canonicalOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 (2 ^ n - 2)).filter
    (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n)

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

theorem diffUnif_bl_le_four {k : ℕ} (hk : 0 < k) :
    OMA.S_oeis_a401119.diffUnif (4 * k) (blExponent k) ≤ 4 := by
  rw [diffUnif_eq_normalized]
  apply csSup_le
  · exact ⟨(differenceFiber (blExponent k) (1 : GaloisField 2 (4 * k)) 0).ncard, 0, rfl⟩
  · rintro m ⟨b, rfl⟩
    simp_rw [bl_normalized_derivative]
    exact bl_fiber_ncard_le_four _ (bl_frobenius_period hk) b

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

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119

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

end

section

open OMA.S_oeis_a401119

theorem mersenne_inverse_of_inverse_exponent {n : ℕ} (hn : 2 ≤ n) :
    mersenneInverse n (2 ^ n - 2) = 2 ^ n - 2 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  apply mersenne_inverse_eq_of_modEq (by omega)
  have hprod : (2 ^ n - 2) * (2 ^ n - 2) = (2 ^ n - 3) * (2 ^ n - 1) + 1 := by
    have ha : 2 ^ n - 3 + 1 = 2 ^ n - 2 := by omega
    have hb : 2 ^ n - 3 + 2 = 2 ^ n - 1 := by omega
    rw [← ha, ← hb]
    ring
  rw [hprod]
  simp only [Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
    Nat.zero_mod, zero_add, Nat.mod_mod]

theorem mersenne_inverse_orbit_eq_iff {n d e : ℕ} (hn : 2 ≤ n)
    (hdlt : d < 2 ^ n - 1) (hd : Nat.gcd d (2 ^ n - 1) = 1)
    (helt : e < 2 ^ n - 1) (he : Nat.gcd e (2 ^ n - 1) = 1) :
    orbit n (mersenneInverse n d) = orbit n (mersenneInverse n e) ↔ orbit n d = orbit n e := by
  constructor
  · intro hi
    have hh := congrArg (fun u : Finset ℕ => u.image (mersenneInverse n)) hi
    change (orbit n (mersenneInverse n d)).image (mersenneInverse n) =
      (orbit n (mersenneInverse n e)).image (mersenneInverse n) at hh
    rw [mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn d) (mersenne_inverse_coprime hd),
      mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn e) (mersenne_inverse_coprime he),
      mersenne_inverse_involution hdlt hd, mersenne_inverse_involution helt he] at hh
    exact hh
  · intro h
    rw [← mersenne_inverse_image_orbit hn hdlt hd, ← mersenne_inverse_image_orbit hn helt he, h]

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

end

section

open OMA.S_oeis_a401119
open Classical

theorem bracken_named_card_subset {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    (brackenNamedOrbitFamily (4 * k)).card = 3 ∧
      brackenNamedOrbitFamily (4 * k) ⊆ canonicalOrbitFamily (4 * k) := by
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
  have hcard : ({orbit n d, orbit n e, orbit n (2^n-2)} : Finset (Finset ℕ)).card = 3 := by
    simp [h12,h13,h23]
  have hn4 : (4 * k) / 4 = k := by omega
  have hT : brackenNamedOrbitFamily (4 * k) = {orbit n d, orbit n e, orbit n (2^n-2)} := by
    rw [brackenNamedOrbitFamily, hn4]
  rw [hT]
  exact ⟨hcard, hs⟩

def ordinaryInverseOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  {orbit n (2 ^ n - 2)}

theorem ordinary_inverse_named_subset {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    ordinaryInverseOrbitFamily n ⊆ canonicalOrbitFamily n := by
  classical
  have hq : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  intro u hu
  have hu' : u = orbit n (2 ^ n - 2) := Finset.mem_singleton.mp hu
  rw [hu']
  exact Finset.mem_image.mpr ⟨2^n-2,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      inverse_exponent_gcd hn, diffUnif_inverse hn he⟩, rfl⟩

end

end MathFleet.W23.A401119



/-! Retarget to the landed residue-case reduction, PR #213503 by @thread3d.
The preceding helper proofs are extracted from the verified W23/W104 candidate
blob 927f006b9cb7a41d8b759ef5f28b0bd242042579. Preserve @max-otc statement credit.
This is research-only: none of the upper bounds is established here. -/
/-! Cardinality helper chain recovered verbatim (apart from namespace) from
W23/W104 conditionally checked H2, blob df7b87604abe075eb9fdb91f45f843fb5bd116ea.
No old reduction hypotheses or solution declaration are included. -/
namespace MathFleet.W104.ResidueCardinality

section

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open scoped BigOperators

def goldIndices (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun k => Nat.gcd n k = 2)

def goldOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldIndices n).image (fun k => orbit n (2 ^ k + 1))

end

section

open OMA.S_oeis_a401119

noncomputable def mersenneInverse (n d : ℕ) : ℕ :=
  ((d : ZMod (2 ^ n - 1))⁻¹).val

end

section

open OMA.S_oeis_a401119
open Classical

noncomputable def inverseGoldOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldOrbitFamily n).image (fun u => u.image (mersenneInverse n))

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical

def kasamiExponent (k : ℕ) : ℕ :=
  2 ^ (2 * k) - 2 ^ k + 1

end

section

open OMA.S_oeis_a401119

def kasamiOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldIndices n).image (fun k => orbit n (kasamiExponent k))

end

section

open OMA.S_oeis_a401119
open Classical

noncomputable def inverseKasamiOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (kasamiOrbitFamily n).image (fun u => u.image (mersenneInverse n))

noncomputable def explicitOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  insert (orbit n (2 ^ n - 2))
    ((goldOrbitFamily n ∪ inverseGoldOrbitFamily n) ∪ (kasamiOrbitFamily n ∪ inverseKasamiOrbitFamily n))

end

section

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open scoped BigOperators

theorem mem_goldIndices {n k : ℕ} :
    k ∈ goldIndices n ↔ k < n ∧ Nat.gcd n k = 2 := by
  simp only [goldIndices, Finset.mem_filter, Finset.mem_range]

theorem gold_index_pos {n k : ℕ} (hn : 3 ≤ n) (hk : k ∈ goldIndices n) :
    0 < k := by
  have hg := (mem_goldIndices.mp hk).2
  by_contra! h
  have hk0 : k = 0 := by omega
  rw [hk0, Nat.gcd_zero_right] at hg
  omega

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119
open Classical

theorem gcd_index_double_eq_two {n k : ℕ} (hg : Nat.gcd n k = 2)
    (hodd : Odd (n / 2)) : Nat.gcd n (2 * k) = 2 := by
  have hnTwo : 2 ∣ n := by
    rw [← hg]
    exact Nat.gcd_dvd_left n k
  have hkTwo : 2 ∣ k := by
    rw [← hg]
    exact Nat.gcd_dvd_right n k
  have hnrepr : 2 * (n / 2) = n := Nat.mul_div_cancel' hnTwo
  have hkrepr : 2 * (k / 2) = k := Nat.mul_div_cancel' hkTwo
  have hcop : Nat.Coprime (n / 2) (k / 2) := by
    simpa only [hg] using
      (Nat.coprime_div_gcd_div_gcd (m := n) (n := k) (by rw [hg]; decide))
  have htwo : Nat.Coprime 2 (n / 2) := Nat.coprime_two_left.mpr hodd
  calc
    Nat.gcd n (2 * k) =
        Nat.gcd (2 * (n / 2)) (2 * (2 * (k / 2))) := by rw [hnrepr, hkrepr]
    _ = 2 * Nat.gcd (n / 2) (2 * (k / 2)) := Nat.gcd_mul_left 2 _ _
    _ = 2 * Nat.gcd (n / 2) (k / 2) := by
      rw [Nat.Coprime.gcd_mul_left_cancel_right (k / 2) htwo]
    _ = 2 := by rw [hcop.gcd_eq_one, Nat.mul_one]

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
open OMA.S_oeis_a401119
open Classical

theorem gold_exponent_gcd {n k : ℕ} (hg : Nat.gcd n k = 2)
    (hodd : Odd (n / 2)) : Nat.gcd (2 ^ k + 1) (2 ^ n - 1) = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro c hcA hcM
  have hfactor : (2 ^ k + 1) * (2 ^ k - 1) = 2 ^ (2 * k) - 1 := by
    rw [Nat.mul_comm 2 k, pow_mul]
    simpa only [pow_two, Nat.mul_one] using
      (mul_self_tsub_mul_self (2 ^ k) (1 : ℕ)).symm
  have hcSquare : c ∣ 2 ^ (2 * k) - 1 := by
    rw [← hfactor]
    exact dvd_mul_of_dvd_left hcA _
  have hcThree : c ∣ 3 := by
    have h := Nat.dvd_gcd hcM hcSquare
    rw [Nat.pow_sub_one_gcd_pow_sub_one, gcd_index_double_eq_two hg hodd] at h
    exact h
  have hkTwo : 2 ∣ k := by
    rw [← hg]
    exact Nat.gcd_dvd_right n k
  have hcMinus : c ∣ 2 ^ k - 1 :=
    hcThree.trans (three_dvd_mersenne_of_even (even_iff_two_dvd.mpr hkTwo))
  have hdiff : (2 ^ k + 1) - (2 ^ k - 1) = 2 := by
    have hpos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    omega
  have hcTwo : c ∣ 2 := by
    rw [← hdiff]
    exact Nat.dvd_sub hcA hcMinus
  apply Nat.dvd_one.mp
  have h31 : Nat.gcd 3 2 = 1 := by decide
  rw [← h31]
  exact Nat.dvd_gcd hcThree hcTwo

theorem gold_exponent_mem_Icc {n k : ℕ} (hn : 3 ≤ n) (hk : k < n) :
    2 ^ k + 1 ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have height : 8 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hdouble : 2 ^ k * 2 ≤ 2 ^ n := by
    simpa only [pow_succ] using
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ n))
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

end

section

open OMA.S_oeis_a401119
open Classical

theorem gold_index_unit_bounds {n k : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2))
    (hk : k ∈ goldIndices n) :
    0 < 2 ^ k + 1 ∧ 2 ^ k + 1 < 2 ^ n - 1 ∧ Nat.gcd (2 ^ k + 1) (2 ^ n - 1) = 1 := by
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  have him := Finset.mem_Icc.mp (gold_exponent_mem_Icc (by omega : 3 ≤ n) hkn)
  have hq : 4 ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
  exact ⟨by omega, by omega, gold_exponent_gcd hg hodd⟩

end

section

open OMA.S_oeis_a401119

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

theorem gold_product_reduction (n k l : ℕ) :
    Nat.ModEq (2 ^ n - 1) ((2 ^ k + 1) * (2 ^ l + 1))
      (1 + 2 ^ k + 2 ^ l + 2 ^ ((k + l) % n)) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (k + l)) (2 ^ ((k + l) % n)) := by
    simpa only [Nat.ModEq, mul_one] using power_index_remainder n 1 (k + l)
  rw [show (2 ^ k + 1) * (2 ^ l + 1) = 1 + 2 ^ k + 2 ^ l + 2 ^ (k + l) by
    rw [pow_add]
    ring]
  exact hpow.add_left (1 + 2 ^ k + 2 ^ l)

theorem gold_product_reduction_lt {n k l : ℕ} (hn : 4 ≤ n) (hne : 2 ∣ n)
    (hk : k < n) (hke : 2 ∣ k) (hl : l < n) (hle : 2 ∣ l) :
    1 + 2 ^ k + 2 ^ l + 2 ^ ((k + l) % n) < 2 ^ n - 1 := by
  have hn0 : 0 < n := by omega
  have hrem : 2 ∣ (k + l) % n := (Nat.dvd_mod_iff hne).mpr (dvd_add hke hle)
  have hmax (j : ℕ) (hj : j < n) (he : 2 ∣ j) : 2 ^ j ≤ 2 ^ (n - 2) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    omega
  have hpk := hmax k hk hke
  have hpl := hmax l hl hle
  have hpr := hmax ((k + l) % n) (Nat.mod_lt _ hn0) hrem
  have hq : 2 ^ n = 2 ^ (n - 2) * 4 := by
    calc
      2 ^ n = 2 ^ ((n - 2) + 2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ n)]
      _ = 2 ^ (n - 2) * 4 := by norm_num [pow_add]
  have hp : 4 ≤ 2 ^ (n - 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n - 2)
  omega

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

theorem gold_product_not_power {n k l : ℕ} (hn : 4 ≤ n) (hne : 2 ∣ n)
    (hk0 : 0 < k) (hk : k < n) (hke : 2 ∣ k)
    (hl0 : 0 < l) (hl : l < n) (hle : 2 ∣ l) (t : ℕ) :
    ¬ Nat.ModEq (2 ^ n - 1) ((2 ^ k + 1) * (2 ^ l + 1)) (2 ^ t) := by
  intro h
  have hn0 : 0 < n := by omega
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ t) (2 ^ (t % n)) := by
    simpa only [Nat.ModEq, mul_one] using power_index_remainder n 1 t
  have heq := ((gold_product_reduction n k l).symm.trans (h.trans hpow)).eq_of_lt_of_lt
    (gold_product_reduction_lt hn hne hk hke hl hle)
    (power_lt_modulus (by omega : 2 ≤ n) (Nat.mod_lt t hn0))
  have hbig : 2 < 2 ^ (t % n) := by
    rw [← heq]
    have hp : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    have hq : 0 < 2 ^ l := pow_pos (by decide : 0 < 2) l
    have hr : 0 < 2 ^ ((k + l) % n) := pow_pos (by decide : 0 < 2) _
    omega
  have ht2 : 2 ≤ t % n := by
    by_contra! hsmall
    have hle2 : 2 ^ (t % n) ≤ 2 := Nat.pow_le_pow_right
      (by decide : 0 < 2) (by omega : t % n ≤ 1)
    omega
  have hdiv : 4 ∣ 1 + 2 ^ k + 2 ^ l + 2 ^ ((k + l) % n) := by
    rw [heq]
    exact pow_dvd_pow (2 : ℕ) ht2
  have hk4 : 4 ∣ 2 ^ k := pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ k)
  have hl4 : 4 ∣ 2 ^ l := pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ l)
  by_cases hr0 : (k + l) % n = 0
  · rw [hr0, pow_zero] at hdiv
    omega
  · have hre : 2 ∣ (k + l) % n := (Nat.dvd_mod_iff hne).mpr (dvd_add hke hle)
    have hr4 : 4 ∣ 2 ^ ((k + l) % n) :=
      pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ (k + l) % n)
    omega

theorem gold_not_mem_inverse_gold_orbit {n k l e : ℕ} (hn : 4 ≤ n) (hne : 2 ∣ n)
    (hk0 : 0 < k) (hk : k < n) (hke : 2 ∣ k)
    (hl0 : 0 < l) (hl : l < n) (hle : 2 ∣ l)
    (hinv : Nat.ModEq (2 ^ n - 1) ((2 ^ k + 1) * e) 1) :
    2 ^ l + 1 ∉ orbit n e := by
  intro hf
  rcases Finset.mem_image.mp hf with ⟨t, _ht, he⟩
  have hshift : Nat.ModEq (2 ^ n - 1) (2 ^ t * e) (2 ^ l + 1) := by
    change (2 ^ t * e) % (2 ^ n - 1) = (2 ^ l + 1) % (2 ^ n - 1)
    rw [← he, Nat.mod_mod]
  have hprod := hshift.symm.mul_left (2 ^ k + 1)
  rw [show (2 ^ k + 1) * (2 ^ t * e) = 2 ^ t * ((2 ^ k + 1) * e) by ring] at hprod
  apply gold_product_not_power hn hne hk0 hk hke hl0 hl hle t
  exact hprod.trans (by simpa only [mul_one] using hinv.mul_left (2 ^ t))

theorem mersenne_inverse_spec {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.ModEq (2 ^ n - 1) (d * mersenneInverse n d) 1 := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, Nat.cast_one]
  exact ZMod.mul_val_inv hd

theorem mersenne_inverse_coprime {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.gcd (mersenneInverse n d) (2 ^ n - 1) = 1 := by
  apply (Nat.coprime_of_mul_modEq_one d ?_).gcd_eq_one
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_eq_of_modEq {n d e : ℕ} (he : e < 2 ^ n - 1)
    (h : Nat.ModEq (2 ^ n - 1) (d * e) 1) : mersenneInverse n d = e := by
  have hcast : (d : ZMod (2 ^ n - 1)) * (e : ZMod (2 ^ n - 1)) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hi := ZMod.inv_eq_of_mul_eq_one _ _ _ hcast
  exact (congrArg ZMod.val hi).trans (ZMod.val_natCast_of_lt he)

theorem mersenne_inverse_involution {n d : ℕ} (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n (mersenneInverse n d) = d := by
  apply mersenne_inverse_eq_of_modEq hdlt
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_one_lt {n : ℕ} (hn : 2 ≤ n) : 1 < 2 ^ n - 1 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

theorem mersenne_inverse_shift {n d t : ℕ} (hn : 2 ≤ n) (ht : t < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n ((2 ^ t * d) % (2 ^ n - 1)) =
      (2 ^ (n - t) * mersenneInverse n d) % (2 ^ n - 1) := by
  have hm := mersenne_one_lt hn
  apply mersenne_inverse_eq_of_modEq (Nat.mod_lt _ (by omega))
  have hs := (Nat.mod_modEq (2 ^ t * d) (2 ^ n - 1)).mul
    (Nat.mod_modEq (2 ^ (n - t) * mersenneInverse n d) (2 ^ n - 1))
  apply hs.trans
  have he : (2 ^ t * d) * (2 ^ (n - t) * mersenneInverse n d) =
      2 ^ n * (d * mersenneInverse n d) := by
    calc
      _ = 2 ^ (t + (n - t)) * (d * mersenneInverse n d) := by rw [pow_add]; ring
      _ = _ := by rw [show t + (n - t) = n by omega]
  rw [he]
  simpa only [one_mul] using (power_period n).mul (mersenne_inverse_spec hd)

theorem mersenne_inverse_mem_of_mem {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    mersenneInverse n e ∈ orbit n (mersenneInverse n d) := by
  rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
  have htlt := Finset.mem_range.mp ht
  apply Finset.mem_image.mpr
  refine ⟨(n - t) % n, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  exact (power_index_remainder n (mersenneInverse n d) (n - t)).symm.trans
    (mersenne_inverse_shift hn htlt hd).symm

theorem mersenne_orbit_member_lt {n d e : ℕ} (hn : 2 ≤ n) (he : e ∈ orbit n d) :
    e < 2 ^ n - 1 := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  have hm := mersenne_one_lt hn
  exact Nat.mod_lt _ (by omega)

theorem two_coprime_mersenne {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  apply Nat.coprime_of_mul_modEq_one (2 ^ (n - 1))
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact power_period n

theorem orbit_member_coprime {n d e : ℕ} (hn : 0 < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    Nat.gcd e (2 ^ n - 1) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  have hprod : Nat.Coprime (2 ^ k * d) (2 ^ n - 1) :=
    Nat.coprime_mul_iff_left.mpr ⟨(two_coprime_mersenne hn).pow_left k, hd⟩
  exact (Nat.mod_modEq (2 ^ k * d) (2 ^ n - 1)).gcd_eq.trans hprod

theorem mersenne_inverse_image_orbit {n d : ℕ} (hn : 2 ≤ n) (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).image (mersenneInverse n) = orbit n (mersenneInverse n d) := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact mersenne_inverse_mem_of_mem hn hd hx
  · intro he
    have hi := mersenne_inverse_coprime hd
    have hback := mersenne_inverse_mem_of_mem hn hi he
    rw [mersenne_inverse_involution hdlt hd] at hback
    have hecop := orbit_member_coprime (by omega : 0 < n) hi he
    exact Finset.mem_image.mpr ⟨mersenneInverse n e, hback,
      mersenne_inverse_involution (mersenne_orbit_member_lt hn he) hecop⟩

end

section

open OMA.S_oeis_a401119
open Classical

theorem mem_inverseGoldOrbitFamily {n : ℕ} {u : Finset ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    u ∈ inverseGoldOrbitFamily n ↔
      ∃ k ∈ goldIndices n, orbit n (mersenneInverse n (2 ^ k + 1)) = u := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    obtain ⟨_, hlt, hcop⟩ := gold_index_unit_bounds hn hodd hk
    exact ⟨k, hk, (mersenne_inverse_image_orbit (by omega) hlt hcop).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨_, hlt, hcop⟩ := gold_index_unit_bounds hn hodd hk
    exact Finset.mem_image.mpr ⟨orbit n (2 ^ k + 1),
      Finset.mem_image.mpr ⟨k, hk, rfl⟩, mersenne_inverse_image_orbit (by omega) hlt hcop⟩

theorem gold_inverse_gold_disjoint {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    Disjoint (goldOrbitFamily n) (inverseGoldOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hgold hinv
  rcases Finset.mem_image.mp hgold with ⟨l, hl, rfl⟩
  rcases (mem_inverseGoldOrbitFamily hn hodd).mp hinv with ⟨k, hk, he⟩
  obtain ⟨_, hllt, _⟩ := gold_index_unit_bounds hn hodd hl
  obtain ⟨_, _, hkcop⟩ := gold_index_unit_bounds hn hodd hk
  have hself : 2 ^ l + 1 ∈ orbit n (2 ^ l + 1) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hllt]
  rw [← he] at hself
  obtain ⟨hkn, hkg⟩ := mem_goldIndices.mp hk
  obtain ⟨hln, hlg⟩ := mem_goldIndices.mp hl
  have hke : 2 ∣ k := hkg ▸ Nat.gcd_dvd_right n k
  have hle : 2 ∣ l := hlg ▸ Nat.gcd_dvd_right n l
  exact gold_not_mem_inverse_gold_orbit (by omega) (even_iff_two_dvd.mp heven)
    (gold_index_pos (by omega) hk) hkn hke (gold_index_pos (by omega) hl) hln hle
    (mersenne_inverse_spec hkcop) hself

end

section

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119

theorem two_powers_lt_modulus_of_lt {n i j : ℕ} (hn : 3 ≤ n)
    (hij : i < j) (hjn : j < n) :
    2 ^ i + 2 ^ j < 2 ^ n - 1 := by
  have hi2 : i ≤ n - 2 := by omega
  have hj1 : j ≤ n - 1 := by omega
  have hlo : 2 ^ i ≤ 2 ^ (n - 2) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi2
  have hhi : 2 ^ j ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj1
  have hstep : 2 ^ (n - 1) = 2 ^ (n - 2) * 2 := by
    have hs : n - 2 + 1 = n - 1 := by omega
    rw [← hs, pow_succ]
  have hfull : 2 ^ n = 2 ^ (n - 2) * 4 := by
    calc
      2 ^ n = 2 ^ ((n - 2) + 2) :=
        congrArg (fun t : ℕ => (2 : ℕ) ^ t) (by omega)
      _ = 2 ^ (n - 2) * 4 := by norm_num [pow_add]
  have htwo : 2 ≤ 2 ^ (n - 2) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show 1 ≤ n - 2 by omega))
  rw [hstep] at hhi
  omega

theorem gold_exponent_lt_modulus {n k : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) :
    2 ^ k + 1 < 2 ^ n - 1 := by
  simpa only [pow_zero, Nat.add_comm] using
    (two_powers_lt_modulus_of_lt hn hk0 hkn)

theorem gold_shifted_indices_ne {n k j : ℕ} (hn : 0 < n)
    (hk0 : 0 < k) (hkn : k < n) (hjn : j < n) :
    (j + k) % n ≠ j := by
  intro h
  have hmod : Nat.ModEq n (j + k) (j + 0) := by
    change (j + k) % n = (j + 0) % n
    simpa only [Nat.add_zero, Nat.mod_eq_of_lt hjn] using h
  have hkmod : Nat.ModEq n k 0 := Nat.ModEq.add_left_cancel' j hmod
  have hkzero : k = 0 := hkmod.eq_of_lt_of_lt hkn hn
  omega

theorem two_powers_lt_modulus {n i j : ℕ} (hn : 3 ≤ n)
    (hin : i < n) (hjn : j < n) (hne : i ≠ j) :
    2 ^ i + 2 ^ j < 2 ^ n - 1 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact two_powers_lt_modulus_of_lt hn h hjn
  · rw [add_comm]
    exact two_powers_lt_modulus_of_lt hn h hin

theorem gold_rotation_residue {n k j : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) (hjn : j < n) :
    (2 ^ j * (2 ^ k + 1)) % (2 ^ n - 1) =
      2 ^ ((j + k) % n) + 2 ^ j := by
  have hnpos : 0 < n := by omega
  have hr : (j + k) % n < n := Nat.mod_lt _ hnpos
  have hne : (j + k) % n ≠ j :=
    gold_shifted_indices_ne hnpos hk0 hkn hjn
  have hsum : 2 ^ ((j + k) % n) + 2 ^ j < 2 ^ n - 1 :=
    two_powers_lt_modulus hn hr hjn hne
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (j + k)) (2 ^ ((j + k) % n)) := by
    change 2 ^ (j + k) % (2 ^ n - 1) = 2 ^ ((j + k) % n) % (2 ^ n - 1)
    simpa only [Nat.mul_one] using power_index_remainder n 1 (j + k)
  calc
    (2 ^ j * (2 ^ k + 1)) % (2 ^ n - 1) =
        (2 ^ (j + k) + 2 ^ j) % (2 ^ n - 1) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add]
    _ = (2 ^ ((j + k) % n) + 2 ^ j) % (2 ^ n - 1) :=
      hpow.add_right (2 ^ j)
    _ = 2 ^ ((j + k) % n) + 2 ^ j := Nat.mod_eq_of_lt hsum

theorem gold_rotation_cases {n k l j : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) (hl0 : 0 < l)
    (hjn : j < n)
    (heq : (2 ^ j * (2 ^ k + 1)) % (2 ^ n - 1) = 2 ^ l + 1) :
    l = k ∨ l = n - k := by
  rw [gold_rotation_residue hn hk0 hkn hjn] at heq
  have hzero : (j + k) % n = 0 ∨ j = 0 := by
    by_cases hr0 : (j + k) % n = 0
    · exact Or.inl hr0
    · right
      by_contra hj0
      have hpmod : ∀ t : ℕ, t ≠ 0 → (2 ^ t) % 2 = 0 := by
        intro t ht
        exact Nat.mod_eq_zero_of_dvd (dvd_pow (dvd_refl 2) ht)
      have hr2 := hpmod ((j + k) % n) hr0
      have hj2 := hpmod j hj0
      have hl2 := hpmod l (by omega)
      have hpar := congrArg (fun t : ℕ => t % 2) heq
      change (2 ^ ((j + k) % n) + 2 ^ j) % 2 = (2 ^ l + 1) % 2 at hpar
      rw [Nat.add_mod (2 ^ ((j + k) % n)) (2 ^ j) 2,
        Nat.add_mod (2 ^ l) 1 2, hr2, hj2, hl2] at hpar
      omega
  rcases hzero with hr0 | hj0
  · have hp : (2 : ℕ) ^ j = 2 ^ l := by
      rw [hr0, pow_zero] at heq
      omega
    have hjl : j = l := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hp
    have hdiv : n ∣ j + k := Nat.dvd_of_mod_eq_zero hr0
    have hge : n ≤ j + k := Nat.le_of_dvd (by omega : 0 < j + k) hdiv
    have hmod : Nat.ModEq n (j + k) n := by
      change (j + k) % n = n % n
      simpa only [Nat.mod_self] using hr0
    have hle : j + k ≤ n := hmod.le_of_lt_add (by omega)
    right
    omega
  · subst j
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hkn, pow_zero] at heq
    have hp : (2 : ℕ) ^ k = 2 ^ l := Nat.add_right_cancel heq
    left
    exact (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hp).symm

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

end

section

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119

theorem gold_orbit_eq_iff {n k l : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) (hl0 : 0 < l) (hln : l < n) :
    orbit n (2 ^ k + 1) = orbit n (2 ^ l + 1) ↔
      l = k ∨ l = n - k := by
  constructor
  · intro h
    have hbound : 2 ^ l + 1 < 2 ^ n - 1 :=
      gold_exponent_lt_modulus hn hl0 hln
    have hmem : 2 ^ l + 1 ∈ orbit n (2 ^ l + 1) := by
      apply Finset.mem_image.mpr
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hbound]
    rw [← h] at hmem
    obtain ⟨j, hj, hval⟩ := Finset.mem_image.mp hmem
    exact gold_rotation_cases hn hk0 hkn hl0 (Finset.mem_range.mp hj) hval
  · rintro (hl | hl)
    · subst l
      rfl
    · have hmem : 2 ^ l + 1 ∈ orbit n (2 ^ k + 1) := by
        apply Finset.mem_image.mpr
        refine ⟨l, Finset.mem_range.mpr hln, ?_⟩
        have hsum : l + k = n := by omega
        rw [gold_rotation_residue hn hk0 hkn hln, hsum, Nat.mod_self, pow_zero, Nat.add_comm]
      exact (orbit_eq_of_mem (by omega : 0 < n) hmem).symm

end

section

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open scoped BigOperators

theorem gold_index_ne_reflect {n k : ℕ} (hn : 6 ≤ n) (hk : k ∈ goldIndices n) :
    k ≠ n - k := by
  intro heq
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  have hdvd : k ∣ n := ⟨2, by omega⟩
  have hgk : Nat.gcd n k = k := Nat.gcd_eq_right hdvd
  omega

theorem gold_index_reflect {n k : ℕ} (hn : 3 ≤ n) (hk : k ∈ goldIndices n) :
    n - k ∈ goldIndices n := by
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  have hkpos := gold_index_pos hn hk
  exact mem_goldIndices.mpr
    ⟨by omega, (Nat.gcd_self_sub_right (by omega : k ≤ n)).trans hg⟩

theorem gold_index_orbit_fiber {n r : ℕ} (hn : 6 ≤ n) (hr : r ∈ goldIndices n)
    (hidentify : ∀ {k l : ℕ}, 0 < k → k < n → 0 < l → l < n →
      (orbit n (2 ^ k + 1) = orbit n (2 ^ l + 1) ↔ l = k ∨ l = n - k)) :
    (goldIndices n).filter (fun k => orbit n (2 ^ k + 1) = orbit n (2 ^ r + 1)) =
      {r, n - r} := by
  have hthree : 3 ≤ n := by omega
  have hrpos := gold_index_pos hthree hr
  have hrlt := (mem_goldIndices.mp hr).1
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, he⟩
    exact (hidentify hrpos hrlt (gold_index_pos hthree hk)
      (mem_goldIndices.mp hk).1).mp he.symm
  · rintro (rfl | rfl)
    · exact ⟨hr, rfl⟩
    · have hs := gold_index_reflect hthree hr
      exact ⟨hs, ((hidentify hrpos hrlt (gold_index_pos hthree hs)
        (mem_goldIndices.mp hs).1).mpr (Or.inr rfl)).symm⟩

theorem gold_indices_card {n : ℕ} (hn : Even n) :
    (goldIndices n).card = Nat.totient (n / 2) := by
  exact (Nat.totient_div_of_dvd (even_iff_two_dvd.mp hn)).symm

theorem gold_orbit_family_card_of_identification {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hidentify : ∀ {k l : ℕ}, 0 < k → k < n → 0 < l → l < n →
      (orbit n (2 ^ k + 1) = orbit n (2 ^ l + 1) ↔ l = k ∨ l = n - k)) :
    (goldOrbitFamily n).card = Nat.totient (n / 2) / 2 := by
  classical
  have htwice : (goldIndices n).card = 2 * (goldOrbitFamily n).card := by
    calc
      (goldIndices n).card =
          ∑ u ∈ goldOrbitFamily n,
            ((goldIndices n).filter (fun k => orbit n (2 ^ k + 1) = u)).card :=
        Finset.card_eq_sum_card_image (fun k => orbit n (2 ^ k + 1)) (goldIndices n)
      _ = ∑ _u ∈ goldOrbitFamily n, 2 := by
        apply Finset.sum_congr rfl
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
        rw [gold_index_orbit_fiber hn hr hidentify]
        simp [gold_index_ne_reflect hn hr]
      _ = 2 * (goldOrbitFamily n).card := by simp [Nat.mul_comm]
  rw [← gold_indices_card heven, htwice]
  symm
  exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)

theorem gold_orbit_family_card {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    (goldOrbitFamily n).card = Nat.totient (n / 2) / 2 := by
  apply gold_orbit_family_card_of_identification hn heven
  intro k l hk0 hkn hl0 hln
  exact gold_orbit_eq_iff (by omega) hk0 hkn hl0 hln

end

section

open OMA.S_oeis_a401119

theorem even_plus_exponent_coprime {n k : ℕ} (hn : 0 < n) (hne : Even n)
    (hke : Even k) (hodd : Odd (n / 2)) : Nat.gcd (2 ^ k + 1) (2 ^ n - 1) = 1 := by
  have hnrepr : 2 * (n / 2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hne)
  have hkrepr : 2 * (k / 2) = k := Nat.mul_div_cancel' (even_iff_two_dvd.mp hke)
  have hexp : k * (n / 2) = n * (k / 2) := by
    calc
      k * (n / 2) = (2 * (k / 2)) * (n / 2) := by rw [hkrepr]
      _ = (2 * (n / 2)) * (k / 2) := by ring
      _ = n * (k / 2) := by rw [hnrepr]
  have hpow : Nat.ModEq (2 ^ n - 1) ((2 ^ k) ^ (n / 2)) 1 := by
    rw [← pow_mul, hexp, pow_mul]
    simpa only [one_pow] using (power_period n).pow (k / 2)
  apply Nat.gcd_eq_one_iff.mpr
  intro c hcplus hcmod
  have hodddiv : 2 ^ k + 1 ∣ (2 ^ k) ^ (n / 2) + 1 := by
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (2 ^ k) 1
  have hminus : c ∣ (2 ^ k) ^ (n / 2) - 1 := hcmod.trans hpow.symm.dvd'
  have htwo := Nat.dvd_sub (hcplus.trans hodddiv) hminus
  have hp : 0 < (2 ^ k) ^ (n / 2) := pow_pos (pow_pos (by decide : 0 < 2) k) _
  rw [show (2 ^ k) ^ (n / 2) + 1 - ((2 ^ k) ^ (n / 2) - 1) = 2 by omega] at htwo
  have hone := Nat.dvd_gcd htwo hcmod
  rw [(two_coprime_mersenne hn).gcd_eq_one] at hone
  exact Nat.dvd_one.mp hone

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical

theorem kasami_exponent_add (k : ℕ) :
    kasamiExponent k + 2 ^ k = 2 ^ (2 * k) + 1 := by
  have hle : 2 ^ k ≤ 2 ^ (2 * k) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 2 * k)
  unfold kasamiExponent
  omega

end

section

open OMA.S_oeis_a401119

theorem kasami_cube_factor (k : ℕ) :
    (2 ^ k + 1) * kasamiExponent k = (2 ^ k) ^ 3 + 1 := by
  have ha := kasami_exponent_add k
  rw [show 2 * k = k + k by omega, pow_add] at ha
  have hb : (2 ^ k + 1) * (kasamiExponent k + 2 ^ k) =
      (2 ^ k + 1) * (2 ^ k * 2 ^ k + 1) := congrArg (fun z => (2 ^ k + 1) * z) ha
  nlinarith

theorem kasami_exponent_gcd_of_even {n k : ℕ} (hn : 0 < n) (hne : Even n)
    (hke : Even k) (hodd : Odd (n / 2)) : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1 := by
  have h3ke : Even (3 * k) :=
    even_iff_two_dvd.mpr (dvd_mul_of_dvd_right (even_iff_two_dvd.mp hke) 3)
  have hunit := even_plus_exponent_coprime hn hne h3ke hodd
  have hdiv : kasamiExponent k ∣ 2 ^ (3 * k) + 1 := by
    rw [show 3 * k = k * 3 by omega, pow_mul, ← kasami_cube_factor]
    exact dvd_mul_left _ _
  apply Nat.gcd_eq_one_iff.mpr
  intro c hc hcm
  exact Nat.gcd_eq_one_iff.mp hunit c (hc.trans hdiv) hcm

theorem kasami_exponent_gcd {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (hodd : Odd (n / 2)) : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1 := by
  have hne : 2 ∣ n := hg ▸ Nat.gcd_dvd_left n k
  have hke : 2 ∣ k := hg ▸ Nat.gcd_dvd_right n k
  exact kasami_exponent_gcd_of_even (by omega) (even_iff_two_dvd.mpr hne)
    (even_iff_two_dvd.mpr hke) hodd

end

section



theorem four_power_period (m : ℕ) : Nat.ModEq (4 ^ m - 1) (4 ^ m) 1 := by
  have hp : 0 < (4 : ℕ) ^ m := by positivity
  exact Nat.modEq_sub (by omega)

theorem four_power_mod_index (m i : ℕ) : Nat.ModEq (4 ^ m - 1) (4 ^ i) (4 ^ (i % m)) := by
  have hp : Nat.ModEq (4 ^ m - 1) (4 ^ (m * (i / m))) 1 := by
    simpa only [pow_mul, one_pow] using (four_power_period m).pow (i / m)
  have hs : (4 : ℕ) ^ i = 4 ^ (i % m) * 4 ^ (m * (i / m)) := by
    rw [← pow_add, Nat.mod_add_div]
  rw [hs]
  simpa only [mul_one] using hp.mul_left (4 ^ (i % m))

theorem four_power_cast_mod_index (m i : ℕ) :
    (4 : ZMod (4 ^ m - 1)) ^ (i % m) = (4 : ZMod (4 ^ m - 1)) ^ i := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (four_power_mod_index m i).symm

def fourDigitHistogram : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::l, i => (if i=a then 1 else 0) + fourDigitHistogram l i

theorem four_index_cast_mod (m i : ℕ) : ((i % m : ℕ) : ZMod m) = (i : ZMod m) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)

theorem four_index_unit_small_ne_zero {m a d : ℕ} (ha : Nat.Coprime a m)
    (hd : 0 < d) (hdm : d < m) : (d : ZMod m) * (a : ZMod m) ≠ 0 := by
  intro h
  have hi := ZMod.coe_mul_inv_eq_one a ha
  have hz : (d : ZMod m) = 0 := by
    calc
      (d : ZMod m) = (d : ZMod m) * ((a : ZMod m) * (a : ZMod m)⁻¹) := by rw [hi, mul_one]
      _ = 0 := by rw [← mul_assoc, h, zero_mul]
  exact (Nat.not_le_of_lt hdm) (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff _ _).mp hz))

def fourDigitValue : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 4 * fourDigitValue n (fun i => f (i+1))

def fourDigitMass : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + fourDigitMass n (fun i => f (i+1))

theorem four_digit_bound (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 4) :
    fourDigitValue n f < 4^n ∧
    (fourDigitValue n f + 1 = 4^n → fourDigitMass n f = 3*n) := by
  induction n generalizing f with
  | zero => exact ⟨by change 0 < 1; decide, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨hb,hm⟩ := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    have h0 := hf 0 (by omega)
    rw [fourDigitValue, fourDigitMass, pow_succ]
    constructor
    · omega
    · intro he
      have hd : fourDigitValue n (fun i => f (i+1)) + 1 = 4^n := by omega
      have hsum := hm hd
      omega

theorem four_digit_add (n : ℕ) (f g : ℕ → ℕ) :
    fourDigitValue n (fun i => f i + g i) = fourDigitValue n f + fourDigitValue n g ∧
    fourDigitMass n (fun i => f i + g i) = fourDigitMass n f + fourDigitMass n g := by
  induction n generalizing f g with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hv,hm⟩ := ih (fun i => f (i+1)) (fun i => g (i+1))
    simp only [fourDigitValue, fourDigitMass]
    constructor
    · rw [hv]
      omega
    · rw [hm]
      omega

theorem four_digit_zero (n : ℕ) :
    fourDigitValue n (fun _ => 0) = 0 ∧ fourDigitMass n (fun _ => 0) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp only [fourDigitValue, fourDigitMass, ih.1, ih.2, Nat.mul_zero, Nat.zero_add, and_self]

theorem four_digit_unit {n a : ℕ} (ha : a < n) :
    fourDigitValue n (fun i => if i=a then 1 else 0) = 4^a ∧
    fourDigitMass n (fun i => if i=a then 1 else 0) = 1 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    cases a with
    | zero =>
      simp only [fourDigitValue, fourDigitMass, if_true, Nat.succ_ne_zero, if_false,
        (four_digit_zero n).1, (four_digit_zero n).2, Nat.mul_zero, Nat.add_zero, pow_zero, and_self]
    | succ a =>
      obtain ⟨hv,hm⟩ := ih (by omega : a < n)
      simp only [fourDigitValue, fourDigitMass, Nat.zero_ne_add_one, if_false,
        Nat.add_right_cancel_iff, Nat.zero_add, hv, hm, pow_succ]
      exact ⟨Nat.mul_comm _ _, trivial⟩

theorem four_digit_histogram_value {n : ℕ} (l : List ℕ) (hb : ∀ a ∈ l, a < n) :
    fourDigitValue n (fourDigitHistogram l) = (l.map (fun a => 4^a)).sum ∧
    fourDigitMass n (fourDigitHistogram l) = l.length := by
  induction l with
  | nil => exact four_digit_zero n
  | cons a l ih =>
    obtain ⟨hi,hm⟩ := ih (fun b h => hb b (List.mem_cons_of_mem a h))
    obtain ⟨hu,hw⟩ := four_digit_unit (hb a List.mem_cons_self)
    obtain ⟨hc,hs⟩ := four_digit_add n (fun i => if i=a then 1 else 0) (fourDigitHistogram l)
    constructor
    · calc
        _ = fourDigitValue n (fun i => if i=a then 1 else 0) + fourDigitValue n (fourDigitHistogram l) := hc
        _ = 4^a + (l.map (fun j => 4^j)).sum := congrArg₂ Nat.add hu hi
        _ = _ := rfl
    · calc
        _ = fourDigitMass n (fun i => if i=a then 1 else 0) + fourDigitMass n (fourDigitHistogram l) := hs
        _ = 1 + l.length := congrArg₂ Nat.add hw hm
        _ = _ := Nat.add_comm _ _

theorem four_digit_unique (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < 4)
    (hg : ∀ i < n, g i < 4) (he : fourDigitValue n f = fourDigitValue n g) :
    ∀ i < n, f i=g i := by
  induction n generalizing f g with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [fourDigitValue, fourDigitValue] at he
    have hf0 := hf 0 (by omega)
    have hg0 := hg 0 (by omega)
    have h0 : f 0 = g 0 := by omega
    have ht : fourDigitValue n (fun i => f (i+1)) = fourDigitValue n (fun i => g (i+1)) := by omega
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      exact ih (fun j => f (j+1)) (fun j => g (j+1)) (fun j hj => hf (j+1) (by omega))
        (fun j hj => hg (j+1) (by omega)) ht i (by omega)

theorem four_power_multiset_rigidity {m : ℕ} (xs ys : List ℕ)
    (hx : ∀ i ∈ xs, i < m) (hy : ∀ i ∈ ys, i < m)
    (hxc : ∀ i < m, fourDigitHistogram xs i < 4) (hyc : ∀ i < m, fourDigitHistogram ys i < 4)
    (hxl : xs.length < 3*m) (hyl : ys.length < 3*m)
    (he : Nat.ModEq (4^m-1) (xs.map (fun i => 4^i)).sum (ys.map (fun i => 4^i)).sum) :
    ∀ i < m, fourDigitHistogram xs i = fourDigitHistogram ys i := by
  obtain ⟨hxv,hxm⟩ := four_digit_histogram_value xs hx
  obtain ⟨hyv,hym⟩ := four_digit_histogram_value ys hy
  obtain ⟨hxb,hxe⟩ := four_digit_bound m _ hxc
  obtain ⟨hyb,hye⟩ := four_digit_bound m _ hyc
  have hxn : fourDigitValue m (fourDigitHistogram xs) + 1 ≠ 4^m := by
    intro h
    have hh := hxe h
    omega
  have hyn : fourDigitValue m (fourDigitHistogram ys) + 1 ≠ 4^m := by
    intro h
    have hh := hye h
    omega
  have hh := he.eq_of_lt_of_lt (by omega) (by omega)
  exact four_digit_unique m _ _ hxc hyc (hxv.trans (hh.trans hyv.symm))

theorem kasami_gold_hist_lt_four {a b c d : ℕ} (hab : a ≠ b) (i : ℕ) :
    fourDigitHistogram [a, b, c, d] i < 4 := by
  simp only [fourDigitHistogram]
  split_ifs <;> omega

theorem kasami_gold_digit_contradiction {m a b s : ℕ} (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha : a < m) (hcop : Nat.Coprime a m) (hb0 : 0 < b) (hb : b < m) (hs : s < m)
    (he : Nat.ModEq (4 ^ m - 1)
      (([0, (2 * a) % m, b, (2 * a + b) % m].map (fun i : ℕ => 4 ^ i)).sum)
      (([a, (a + b) % m, s, s].map (fun i : ℕ => 4 ^ i)).sum)) : False := by
  let p := (2 * a) % m
  let c := (a + b) % m
  let r := (2 * a + b) % m
  have hm0 : 0 < m := by omega
  have hp : p < m := Nat.mod_lt _ hm0
  have hc : c < m := Nat.mod_lt _ hm0
  have hr : r < m := Nat.mod_lt _ hm0
  have hpcast : (p : ZMod m) = 2 * (a : ZMod m) := by
    dsimp only [p]
    rw [four_index_cast_mod, Nat.cast_mul, Nat.cast_ofNat]
  have hccast : (c : ZMod m) = (a : ZMod m) + (b : ZMod m) := by
    dsimp only [c]
    rw [four_index_cast_mod, Nat.cast_add]
  have hrcast : (r : ZMod m) = 2 * (a : ZMod m) + (b : ZMod m) := by
    dsimp only [r]
    rw [four_index_cast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hA : (a : ZMod m) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_lt ha) (Nat.le_of_dvd ha0 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hB : (b : ZMod m) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_lt hb) (Nat.le_of_dvd hb0 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have htwo : 2 * (a : ZMod m) ≠ 0 :=
    four_index_unit_small_ne_zero (d := 2) hcop (by decide) (Nat.lt_of_lt_of_le (by decide : 2 < 5) hm)
  have hthree : 3 * (a : ZMod m) ≠ 0 :=
    four_index_unit_small_ne_zero (d := 3) hcop (by decide) (Nat.lt_of_lt_of_le (by decide : 3 < 5) hm)
  have hp0 : p ≠ 0 := by
    intro h
    apply htwo
    rw [← hpcast, h, Nat.cast_zero]
  have hac : a ≠ c := by
    intro h
    apply hB
    have hh : (a : ZMod m) = (c : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
    rw [hccast] at hh
    linear_combination -hh
  have hrp : r ≠ p := by
    intro h
    apply hB
    have hh : (r : ZMod m) = (p : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
    rw [hrcast, hpcast] at hh
    linear_combination hh
  have hrb : r ≠ b := by
    intro h
    apply htwo
    have hh : (r : ZMod m) = (b : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
    rw [hrcast] at hh
    linear_combination hh
  have hx : ∀ i ∈ [0, p, b, r], i < m := by
    intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have hy : ∀ i ∈ [a, c, s, s], i < m := by
    intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have hh := four_power_multiset_rigidity [0, p, b, r] [a, c, s, s] hx hy
    (fun i _ => kasami_gold_hist_lt_four (Ne.symm hp0) i)
    (fun i _ => kasami_gold_hist_lt_four hac i)
    (by change 4 < 3 * m; omega) (by change 4 < 3 * m; omega) he
  by_cases hc0 : c = 0
  · have hneg : (a : ZMod m) + (b : ZMod m) = 0 := by rw [← hccast, hc0, Nat.cast_zero]
    have hpb : p ≠ b := by
      intro h
      apply hthree
      have h' : (p : ZMod m) = (b : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
      rw [hpcast] at h'
      linear_combination h' + hneg
    have hr0 : r ≠ 0 := by
      intro h
      apply hA
      have h' : 2 * (a : ZMod m) + (b : ZMod m) = 0 := by rw [← hrcast, h, Nat.cast_zero]
      linear_combination h' - hneg
    have hfreq := hh s hs
    simp only [fourDigitHistogram] at hfreq
    split_ifs at hfreq <;> omega
  · have hz := hh 0 hm0
    simp only [fourDigitHistogram] at hz
    have hs0 : s = 0 := by
      by_contra! hn
      split_ifs at hz <;> omega
    have hr0 : r = 0 := by
      by_contra! hn
      split_ifs at hz <;> omega
    have hpa : p ≠ a := by
      intro h
      apply hA
      have h' : (p : ZMod m) = (a : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
      rw [hpcast] at h'
      linear_combination h'
    have hpc : p ≠ c := by
      intro h
      apply hthree
      have h' : (p : ZMod m) = (c : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
      rw [hpcast, hccast] at h'
      have hrz : 2 * (a : ZMod m) + (b : ZMod m) = 0 := by rw [← hrcast, hr0, Nat.cast_zero]
      linear_combination h' + hrz
    have hfreq := hh p hp
    simp only [fourDigitHistogram] at hfreq
    split_ifs at hfreq <;> omega

theorem kasami_gold_product_not_four_power {m a b : ℕ} (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha : a < m) (hcop : Nat.Coprime a m) (hb0 : 0 < b) (hb : b < m) (t : ℕ) :
    ¬ Nat.ModEq (4 ^ m - 1) ((4 ^ (2 * a) - 4 ^ a + 1) * (4 ^ b + 1)) (2 ^ t) := by
  intro h
  let d : ℕ := 4 ^ (2 * a) - 4 ^ a + 1
  have hle : 4 ^ a ≤ 4 ^ (2 * a) := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
  have hd : d + 4 ^ a = 4 ^ (2 * a) + 1 := by dsimp only [d]; omega
  have hfour (i : ℕ) : Nat.ModEq 3 (4 ^ i) 1 := by
    simpa only [one_pow] using (show Nat.ModEq 3 4 1 by decide).pow i
  have hd3 : Nat.ModEq 3 d 1 := by
    apply (hfour a).add_right_cancel
    rw [hd]
    exact (hfour (2 * a)).add_right 1
  have hg3 : Nat.ModEq 3 (4 ^ b + 1) 2 := (hfour b).add_right 1
  have hprod : Nat.ModEq 3 (d * (4 ^ b + 1)) 2 := by
    simpa only [one_mul] using hd3.mul hg3
  have ht3 : Nat.ModEq 3 (2 ^ t) 2 := (h.of_dvd (hfour m).symm.dvd').symm.trans hprod
  have htodd : t % 2 ≠ 0 := by
    intro ht
    have hte : 2 ^ t = 4 ^ (t / 2) := by
      calc
        2 ^ t = 2 ^ (2 * (t / 2)) := congrArg (fun i : ℕ => 2 ^ i) (by omega)
        _ = 4 ^ (t / 2) := by norm_num [pow_mul]
    rw [hte] at ht3
    exact (by decide : ¬ Nat.ModEq 3 1 2) ((hfour (t / 2)).symm.trans ht3)
  have hto : 2 ^ t = 2 * 4 ^ (t / 2) := by
    calc
      2 ^ t = 2 ^ (2 * (t / 2) + 1) := congrArg (fun i : ℕ => 2 ^ i) (by omega)
      _ = 2 * 4 ^ (t / 2) := by simp [pow_succ, pow_mul, Nat.mul_comm]
  let R := ZMod (4 ^ m - 1)
  let A : R := 4 ^ a
  let B : R := 4 ^ b
  have hpow : (4 : R) ^ (2 * a) = A ^ 2 := by rw [show 2 * a = a * 2 by omega, pow_mul]
  have hdz : (d : R) + A = A ^ 2 + 1 := by
    have hh := congrArg (fun i : ℕ => (i : R)) hd
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow] using hh
  have hpz : (d : R) * (B + 1) = 2 * (4 : R) ^ (t / 2) := by
    change Nat.ModEq (4 ^ m - 1) (d * (4 ^ b + 1)) (2 ^ t) at h
    rw [hto] at h
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hh
  apply kasami_gold_digit_contradiction hm ha0 ha hcop hb0 hb (Nat.mod_lt (t / 2) (by omega))
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, pow_zero, four_power_cast_mod_index, add_zero]
  rw [pow_add (4 : R) (2 * a) b, pow_add (4 : R) a b, hpow]
  change 1 + (A ^ 2 + (B + A ^ 2 * B)) = A + (A * B + ((4 : R) ^ (t / 2) + (4 : R) ^ (t / 2)))
  linear_combination hpz - (B + 1) * hdz

end

section

open OMA.S_oeis_a401119

theorem kasami_gold_product_not_power {n k l : ℕ} (hn : 10 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (t : ℕ) :
    ¬ Nat.ModEq (2 ^ n - 1) (kasamiExponent k * (2 ^ l + 1)) (2 ^ t) := by
  obtain ⟨hkn, hkg⟩ := mem_goldIndices.mp hk
  obtain ⟨hln, hlg⟩ := mem_goldIndices.mp hl
  have hn2 : 2 ∣ n := hkg ▸ Nat.gcd_dvd_left n k
  have hk2 : 2 ∣ k := hkg ▸ Nat.gcd_dvd_right n k
  have hl2 : 2 ∣ l := hlg ▸ Nat.gcd_dvd_right n l
  have hnr : 2 * (n / 2) = n := Nat.mul_div_cancel' hn2
  have hkr : 2 * (k / 2) = k := Nat.mul_div_cancel' hk2
  have hlr : 2 * (l / 2) = l := Nat.mul_div_cancel' hl2
  have hkp := gold_index_pos (by omega : 3 ≤ n) hk
  have hlp := gold_index_pos (by omega : 3 ≤ n) hl
  have hc : Nat.Coprime (k / 2) (n / 2) := by
    have hg := Nat.coprime_div_gcd_div_gcd (m := n) (n := k) (by rw [hkg]; decide)
    simpa only [hkg] using hg.symm
  have hf (i : ℕ) : (2 : ℕ) ^ (2 * i) = 4 ^ i := by norm_num [pow_mul]
  have hpn : (2 : ℕ) ^ n = 4 ^ (n / 2) :=
    (congrArg (fun i : ℕ => 2 ^ i) hnr.symm).trans (hf _)
  have hpk : (2 : ℕ) ^ k = 4 ^ (k / 2) :=
    (congrArg (fun i : ℕ => 2 ^ i) hkr.symm).trans (hf _)
  have hpl : (2 : ℕ) ^ l = 4 ^ (l / 2) :=
    (congrArg (fun i : ℕ => 2 ^ i) hlr.symm).trans (hf _)
  have hp2 : (2 : ℕ) ^ (2 * k) = 4 ^ (2 * (k / 2)) :=
    (hf k).trans (congrArg (fun i : ℕ => 4 ^ i) hkr.symm)
  unfold kasamiExponent
  rw [hpn, hpl, hpk, hp2]
  exact kasami_gold_product_not_four_power (by omega) (by omega) (by omega) hc
    (by omega) (by omega) t

theorem product_modEq_power_of_orbit_eq_inverse {n d e : ℕ} (hn : 0 < n)
    (he : Nat.gcd e (2 ^ n - 1) = 1) (h : orbit n d = orbit n (mersenneInverse n e)) :
    ∃ t : ℕ, Nat.ModEq (2 ^ n - 1) (d * e) (2 ^ t) := by
  have hself : d % (2 ^ n - 1) ∈ orbit n d := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
    simp only [pow_zero, one_mul]
  rw [h] at hself
  rcases Finset.mem_image.mp hself with ⟨t, _ht, hshift⟩
  have hmod : Nat.ModEq (2 ^ n - 1) (2 ^ t * mersenneInverse n e) d := hshift
  have hm := hmod.symm.mul_right e
  rw [show 2 ^ t * mersenneInverse n e * e = 2 ^ t * (e * mersenneInverse n e) by ring] at hm
  exact ⟨t, hm.trans (by simpa only [mul_one] using (mersenne_inverse_spec he).mul_left (2 ^ t))⟩

theorem gold_kasami_inverse_pair_ne {n k l : ℕ} (hn : 10 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (hodd : Odd (n / 2)) :
    orbit n (2 ^ l + 1) ≠ orbit n (mersenneInverse n (kasamiExponent k)) := by
  intro h
  have hkcop := kasami_exponent_gcd (by omega) (mem_goldIndices.mp hk).2 hodd
  rcases product_modEq_power_of_orbit_eq_inverse (by omega) hkcop h with ⟨t, ht⟩
  exact kasami_gold_product_not_power hn hk hl t (by simpa only [Nat.mul_comm (2 ^ l + 1)] using ht)

end

section

open OMA.S_oeis_a401119
open Classical

theorem mersenne_inverse_mod_base (n d : ℕ) :
    mersenneInverse n (d % (2 ^ n - 1)) = mersenneInverse n d := by
  have he : ((d % (2 ^ n - 1) : ℕ) : ZMod (2 ^ n - 1)) = (d : ZMod (2 ^ n - 1)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)
  exact congrArg (fun z : ZMod (2 ^ n - 1) => (z⁻¹).val) he

theorem mersenne_inverse_image_orbit_unit {n d : ℕ} (hn : 2 ≤ n) (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).image (mersenneInverse n) = orbit n (mersenneInverse n d) := by
  have hm := mersenne_one_lt hn
  have hc := (Nat.mod_modEq d (2 ^ n - 1)).gcd_eq.trans hd
  have hh := mersenne_inverse_image_orbit hn (Nat.mod_lt d (by omega : 0 < 2 ^ n - 1)) hc
  simpa only [orbit_mod_base, mersenne_inverse_mod_base] using hh

theorem mem_inverseKasamiOrbitFamily {n : ℕ} {u : Finset ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    u ∈ inverseKasamiOrbitFamily n ↔
      ∃ k ∈ goldIndices n, orbit n (mersenneInverse n (kasamiExponent k)) = u := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have hcop := kasami_exponent_gcd (by omega : 2 ≤ n) (mem_goldIndices.mp hk).2 hodd
    exact ⟨k, hk, (mersenne_inverse_image_orbit_unit (by omega) hcop).symm⟩
  · rintro ⟨k, hk, rfl⟩
    have hcop := kasami_exponent_gcd (by omega : 2 ≤ n) (mem_goldIndices.mp hk).2 hodd
    exact Finset.mem_image.mpr ⟨orbit n (kasamiExponent k),
      Finset.mem_image.mpr ⟨k, hk, rfl⟩, mersenne_inverse_image_orbit_unit (by omega) hcop⟩

theorem gold_inverse_kasami_family_disjoint {n : ℕ} (hn : 10 ≤ n) (hodd : Odd (n / 2)) :
    Disjoint (goldOrbitFamily n) (inverseKasamiOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hg hi
  rcases Finset.mem_image.mp hg with ⟨l, hl, rfl⟩
  rcases (mem_inverseKasamiOrbitFamily (by omega) hodd).mp hi with ⟨k, hk, he⟩
  exact gold_kasami_inverse_pair_ne hn hk hl hodd he.symm

end

section

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open scoped BigOperators
open OMA.S_oeis_a401119
open scoped BigOperators

def binaryWeight (d : ℕ) : ℕ := d.bitIndices.length

theorem binary_weight_odd (d : ℕ) : binaryWeight (2 * d + 1) = binaryWeight d + 1 := by
  simp only [binaryWeight, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]

theorem binary_weight_shift (k d : ℕ) : binaryWeight (2 ^ k * d) = binaryWeight d := by
  simp only [binaryWeight, Nat.bitIndices_two_pow_mul, List.length_map]

theorem binary_weight_shift_add_one {k : ℕ} (hk : 0 < k) (d : ℕ) :
    binaryWeight (2 ^ k * d + 1) = binaryWeight d + 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h : 2 ^ (j + 1) * d + 1 = 2 * (2 ^ j * d) + 1 := by rw [pow_succ]; ring
  rw [h, binary_weight_odd, binary_weight_shift]

theorem binary_weight_gold {k : ℕ} (hk : 0 < k) :
    binaryWeight (2 ^ k + 1) = 2 := by
  have h := binary_weight_shift_add_one hk 1
  simpa only [Nat.mul_one, binaryWeight, Nat.bitIndices_one, List.length_singleton] using h

end

section

open OMA.S_oeis_a401119

theorem kasami_reflect_mod {n k : ℕ} (hk : k ≤ n) :
    Nat.ModEq (2 ^ n - 1) (2 ^ (2 * k) * kasamiExponent (n - k)) (kasamiExponent k) := by
  have hlin : Nat.ModEq (2 ^ n - 1)
      (2 ^ (2 * k) * 2 ^ (n - k)) (2 ^ k) := by
    rw [← pow_add, show 2 * k + (n - k) = n + k by omega, pow_add]
    simpa only [one_mul] using (power_period n).mul_right (2 ^ k)
  have hsq : Nat.ModEq (2 ^ n - 1) (2 ^ (2 * k) * 2 ^ (2 * (n - k))) 1 := by
    rw [← pow_add, show 2 * k + 2 * (n - k) = n * 2 by omega, pow_mul]
    simpa only [one_pow] using (power_period n).pow 2
  have hsum : Nat.ModEq (2 ^ n - 1)
      (2 ^ (2 * k) * kasamiExponent (n - k) + 2 ^ (2 * k) * 2 ^ (n - k))
      (kasamiExponent k + 2 ^ k) := by
    rw [← Nat.mul_add, kasami_exponent_add, kasami_exponent_add, Nat.mul_add, Nat.mul_one]
    simpa only [Nat.add_comm 1 (2 ^ (2 * k))] using hsq.add_right (2 ^ (2 * k))
  exact hlin.add_right_cancel hsum

theorem kasami_orbit_reflect {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    orbit n (kasamiExponent (n - k)) = orbit n (kasamiExponent k) := by
  have hm : kasamiExponent k % (2 ^ n - 1) ∈ orbit n (kasamiExponent (n - k)) := by
    apply Finset.mem_image.mpr
    refine ⟨(2 * k) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    exact (power_index_remainder n (kasamiExponent (n - k)) (2 * k)).symm.trans
      (kasami_reflect_mod hk)
  simpa only [orbit_mod_base] using (orbit_eq_of_mem hn hm).symm

theorem kasami_small_representative {n k : ℕ} (hn : 6 ≤ n) (hk : k ∈ goldIndices n) :
    ∃ j ∈ goldIndices n, 0 < j ∧ 2 * j < n ∧ (j = k ∨ j = n - k) ∧
      orbit n (kasamiExponent j) = orbit n (kasamiExponent k) := by
  obtain ⟨hkn, _⟩ := mem_goldIndices.mp hk
  have hp := gold_index_pos (by omega : 3 ≤ n) hk
  have hne := gold_index_ne_reflect hn hk
  by_cases hsmall : k < n - k
  · exact ⟨k, hk, hp, by omega, Or.inl rfl, rfl⟩
  · exact ⟨n - k, gold_index_reflect (by omega) hk, by omega, by omega, Or.inr rfl,
      kasami_orbit_reflect (by omega) (by omega)⟩

end

section

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open scoped BigOperators
open OMA.S_oeis_a401119
open scoped BigOperators

theorem binary_weight_mersenne (k : ℕ) : binaryWeight (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [binaryWeight]
  | succ k ih =>
    have hp : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
    rw [h, binary_weight_odd, ih]

theorem binary_weight_kasami {k : ℕ} (hk : 0 < k) :
    binaryWeight (2 ^ (2 * k) - 2 ^ k + 1) = k + 1 := by
  have h : 2 ^ k * (2 ^ k - 1) = 2 ^ (2 * k) - 2 ^ k := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, show 2 * k = k + k by omega, pow_add]
  rw [← h, binary_weight_shift_add_one hk, binary_weight_mersenne]

theorem binary_weight_double (d : ℕ) : binaryWeight (2 * d) = binaryWeight d := by
  simp only [binaryWeight, Nat.bitIndices_two_mul, List.length_map]

theorem binary_weight_high_bit {k x : ℕ} (hx : x < 2 ^ k) :
    binaryWeight (2 ^ k + x) = binaryWeight x + 1 := by
  have hnot : k ∉ x.bitIndices.toFinset := by
    intro h
    exact (Nat.not_le_of_lt hx) (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp h))
  have hsum : (∑ i ∈ insert k x.bitIndices.toFinset, 2 ^ i) = 2 ^ k + x := by
    rw [Finset.sum_insert hnot, Finset.sum_toFinset_bitIndices_two_pow]
  have hbits : (2 ^ k + x).bitIndices.toFinset = insert k x.bitIndices.toFinset := by
    rw [← hsum, Finset.toFinset_bitIndices_sum_two_pow]
  have hc := congrArg Finset.card hbits
  rw [Finset.card_insert_of_notMem hnot,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup] at hc
  exact hc

theorem binary_weight_double_mod {n d : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1) :
    binaryWeight ((2 * d) % (2 ^ n - 1)) = binaryWeight d := by
  have hq : 2 ^ n = 2 * 2 ^ (n - 1) := by
    calc
      2 ^ n = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ = 2 * 2 ^ (n - 1) := by rw [pow_succ, Nat.mul_comm]
  by_cases hlo : d < 2 ^ (n - 1)
  · rw [Nat.mod_eq_of_lt (by omega : 2 * d < 2 ^ n - 1), binary_weight_double]
  · let x := d - 2 ^ (n - 1)
    have hdx : 2 ^ (n - 1) + x = d := by dsimp [x]; omega
    have hx : x < 2 ^ (n - 1) := by omega
    have hmul : 2 * d = (2 ^ n - 1) + (2 * x + 1) := by omega
    have hrem : 2 * x + 1 < 2 ^ n - 1 := by omega
    rw [hmul, Nat.add_mod_left, Nat.mod_eq_of_lt hrem, binary_weight_odd,
      ← hdx, binary_weight_high_bit hx]

theorem binary_weight_power_shift_mod {n d : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1) (t : ℕ) :
    binaryWeight ((2 ^ t * d) % (2 ^ n - 1)) = binaryWeight d := by
  induction t with
  | zero => simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hd]
  | succ t ih =>
    have hm : 0 < 2 ^ n - 1 := by omega
    have hshift : (2 * ((2 ^ t * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
        (2 ^ (t + 1) * d) % (2 ^ n - 1) := by
      simpa only [pow_one, Nat.add_comm 1 t] using shift_comp n d 1 t
    rw [← hshift, binary_weight_double_mod hn (Nat.mod_lt _ hm), ih]

theorem binary_weight_of_orbit_mem {n d e : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1)
    (he : e ∈ orbit n d) : binaryWeight e = binaryWeight d := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  exact binary_weight_power_shift_mod hn hd t

end

section

open OMA.S_oeis_a401119

theorem kasami_small_lt_modulus {n k : ℕ} (hn : 2 ≤ n) (hk : 2 * k < n) :
    kasamiExponent k < 2 ^ n - 1 := by
  have hlt := power_lt_modulus hn hk
  have hp : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  have ha := kasami_exponent_add k
  omega

theorem kasami_weight_of_orbit_equality {n k d : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hkn : 2 * k < n) (hd : d < 2 ^ n - 1) (heq : orbit n (kasamiExponent k) = orbit n d) :
    k + 1 = binaryWeight d := by
  have hklt := kasami_small_lt_modulus hn hkn
  have hself : kasamiExponent k ∈ orbit n (kasamiExponent k) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hklt]
  rw [heq] at hself
  have hw := binary_weight_of_orbit_mem hn hd hself
  rw [show binaryWeight (kasamiExponent k) = k + 1 from binary_weight_kasami hk] at hw
  exact hw

theorem kasami_gold_orbit_disjoint {n : ℕ} (hn : 6 ≤ n) :
    Disjoint (kasamiOrbitFamily n) (goldOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hkas hgold
  rcases Finset.mem_image.mp hkas with ⟨k, hk, rfl⟩
  rcases Finset.mem_image.mp hgold with ⟨l, hl, he⟩
  obtain ⟨j, hj, hjp, hjn, _, hje⟩ := kasami_small_representative hn hk
  have hlt := (Finset.mem_Icc.mp (gold_exponent_mem_Icc (by omega : 3 ≤ n)
    (mem_goldIndices.mp hl).1)).2
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
  have hw := kasami_weight_of_orbit_equality (by omega) hjp hjn
    (by omega : 2 ^ l + 1 < 2 ^ n - 1) (hje.trans he.symm)
  rw [binary_weight_gold (gold_index_pos (by omega) hl)] at hw
  have hjg := (mem_goldIndices.mp hj).2
  have htwo : 2 ∣ j := hjg ▸ Nat.gcd_dvd_right n j
  omega

theorem mersenne_inverse_lt {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    mersenneInverse n d < 2 ^ n - 1 := by
  have hm := mersenne_one_lt hn
  let : NeZero (2 ^ n - 1) := ⟨by omega⟩
  exact ZMod.val_lt _

theorem mersenne_inverse_orbit_eq_iff {n d e : ℕ} (hn : 2 ≤ n)
    (hdlt : d < 2 ^ n - 1) (hd : Nat.gcd d (2 ^ n - 1) = 1)
    (helt : e < 2 ^ n - 1) (he : Nat.gcd e (2 ^ n - 1) = 1) :
    orbit n (mersenneInverse n d) = orbit n (mersenneInverse n e) ↔ orbit n d = orbit n e := by
  constructor
  · intro hi
    have hh := congrArg (fun u : Finset ℕ => u.image (mersenneInverse n)) hi
    change (orbit n (mersenneInverse n d)).image (mersenneInverse n) =
      (orbit n (mersenneInverse n e)).image (mersenneInverse n) at hh
    rw [mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn d) (mersenne_inverse_coprime hd),
      mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn e) (mersenne_inverse_coprime he),
      mersenne_inverse_involution hdlt hd, mersenne_inverse_involution helt he] at hh
    exact hh
  · intro h
    rw [← mersenne_inverse_image_orbit hn hdlt hd, ← mersenne_inverse_image_orbit hn helt he, h]

end

section

open OMA.S_oeis_a401119
open Classical

theorem mersenne_inverse_orbit_eq_iff_unit {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : Nat.gcd e (2 ^ n - 1) = 1) :
    orbit n (mersenneInverse n d) = orbit n (mersenneInverse n e) ↔ orbit n d = orbit n e := by
  have hm := mersenne_one_lt hn
  have hpos : 0 < 2 ^ n - 1 := by omega
  have hdmod := (Nat.mod_modEq d (2 ^ n - 1)).gcd_eq.trans hd
  have hemod := (Nat.mod_modEq e (2 ^ n - 1)).gcd_eq.trans he
  have hh := mersenne_inverse_orbit_eq_iff hn (Nat.mod_lt d hpos) hdmod (Nat.mod_lt e hpos) hemod
  simpa only [orbit_mod_base, mersenne_inverse_mod_base] using hh

theorem inverse_gold_inverse_kasami_disjoint {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    Disjoint (inverseGoldOrbitFamily n) (inverseKasamiOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hg hi
  rcases (mem_inverseGoldOrbitFamily hn hodd).mp hg with ⟨l, hl, he⟩
  rcases (mem_inverseKasamiOrbitFamily hn hodd).mp hi with ⟨k, hk, hf⟩
  have htwo : 2 ≤ n := by omega
  have hlc := gold_exponent_gcd (mem_goldIndices.mp hl).2 hodd
  have hkc := kasami_exponent_gcd htwo (mem_goldIndices.mp hk).2 hodd
  have hbase := (mersenne_inverse_orbit_eq_iff_unit htwo hlc hkc).mp (he.trans hf.symm)
  apply Finset.disjoint_left.mp (kasami_gold_orbit_disjoint hn)
    (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  exact Finset.mem_image.mpr ⟨l, hl, hbase⟩

end

section

open OMA.S_oeis_a401119

theorem kasami_gold_inverse_pair_ne {n k l : ℕ} (hn : 10 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (hodd : Odd (n / 2)) :
    orbit n (kasamiExponent k) ≠ orbit n (mersenneInverse n (2 ^ l + 1)) := by
  intro h
  have hlcop := gold_exponent_gcd (mem_goldIndices.mp hl).2 hodd
  rcases product_modEq_power_of_orbit_eq_inverse (by omega) hlcop h with ⟨t, ht⟩
  exact kasami_gold_product_not_power hn hk hl t ht

theorem kasami_inverse_gold_orbit_disjoint {n : ℕ} (hn : 10 ≤ n) (hodd : Odd (n / 2)) :
    Disjoint (kasamiOrbitFamily n) (inverseGoldOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hkas hgold
  rcases Finset.mem_image.mp hkas with ⟨k, hk, rfl⟩
  rcases (mem_inverseGoldOrbitFamily (by omega) hodd).mp hgold with ⟨l, hl, he⟩
  exact kasami_gold_inverse_pair_ne hn hk hl hodd he.symm

end

section

open OMA.S_oeis_a401119
open Classical

theorem gold_pair_kasami_pair_disjoint {n : ℕ} (hn : 14 ≤ n) (hodd : Odd (n / 2)) :
    Disjoint (goldOrbitFamily n ∪ inverseGoldOrbitFamily n)
      (kasamiOrbitFamily n ∪ inverseKasamiOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hg hk
  rcases Finset.mem_union.mp hg with hg | hg <;> rcases Finset.mem_union.mp hk with hk | hk
  · exact Finset.disjoint_left.mp (kasami_gold_orbit_disjoint (by omega : 6 ≤ n)) hk hg
  · exact Finset.disjoint_left.mp (gold_inverse_kasami_family_disjoint (by omega) hodd) hg hk
  · exact Finset.disjoint_left.mp (kasami_inverse_gold_orbit_disjoint (by omega) hodd) hk hg
  · exact Finset.disjoint_left.mp (inverse_gold_inverse_kasami_disjoint (by omega) hodd) hg hk

theorem inverse_gold_family_card {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    (inverseGoldOrbitFamily n).card = Nat.totient (n / 2) / 2 := by
  calc
    (inverseGoldOrbitFamily n).card = (goldOrbitFamily n).card := by
      apply Finset.card_image_of_injOn
      intro u hu v hv heq
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
      obtain ⟨_, hklt, hkcop⟩ := gold_index_unit_bounds hn hodd hk
      obtain ⟨_, hllt, hlcop⟩ := gold_index_unit_bounds hn hodd hl
      change (orbit n (2 ^ k + 1)).image (mersenneInverse n) =
        (orbit n (2 ^ l + 1)).image (mersenneInverse n) at heq
      rw [mersenne_inverse_image_orbit (by omega) hklt hkcop,
        mersenne_inverse_image_orbit (by omega) hllt hlcop] at heq
      exact (mersenne_inverse_orbit_eq_iff (by omega) hklt hkcop hllt hlcop).mp heq
    _ = Nat.totient (n / 2) / 2 := gold_orbit_family_card hn heven

end

section

open OMA.S_oeis_a401119

theorem index_image_card_eq_of_kernel {B C : Type*} [DecidableEq B] [DecidableEq C]
    (s : Finset ℕ) (f : ℕ → B) (g : ℕ → C)
    (hker : ∀ i ∈ s, ∀ j ∈ s, f i = f j ↔ g i = g j) :
    (s.image f).card = (s.image g).card := by
  classical
  let rep (u : B) (hu : u ∈ s.image f) : ℕ := (Finset.mem_image.mp hu).choose
  have hrep (u : B) (hu : u ∈ s.image f) : rep u hu ∈ s ∧ f (rep u hu) = u :=
    (Finset.mem_image.mp hu).choose_spec
  apply Finset.card_bij (fun u hu => g (rep u hu))
  · intro u hu
    exact Finset.mem_image.mpr ⟨rep u hu, (hrep u hu).1, rfl⟩
  · intro u hu v hv h
    exact (hrep u hu).2.symm.trans (((hker _ (hrep u hu).1 _ (hrep v hv).1).mpr h).trans
      (hrep v hv).2)
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have hu : f k ∈ s.image f := Finset.mem_image.mpr ⟨k, hk, rfl⟩
    exact ⟨f k, hu, (hker _ (hrep _ hu).1 _ hk).mp (hrep _ hu).2⟩

theorem kasami_orbit_eq_iff {n k l : ℕ} (hn : 6 ≤ n) (hk : k ∈ goldIndices n)
    (hl : l ∈ goldIndices n) : orbit n (kasamiExponent k) = orbit n (kasamiExponent l) ↔
      l = k ∨ l = n - k := by
  constructor
  · intro he
    obtain ⟨i, _hi, hip, hin, hir, hie⟩ := kasami_small_representative hn hk
    obtain ⟨j, _hj, hjp, hjn, hjr, hje⟩ := kasami_small_representative hn hl
    have hsmall := hie.trans (he.trans hje.symm)
    have hw := kasami_weight_of_orbit_equality (by omega) hip hin
      (kasami_small_lt_modulus (by omega) hjn) hsmall
    rw [show binaryWeight (kasamiExponent j) = j + 1 from binary_weight_kasami hjp] at hw
    have hkn := (mem_goldIndices.mp hk).1
    have hln := (mem_goldIndices.mp hl).1
    omega
  · rintro (rfl | rfl)
    · rfl
    · exact (kasami_orbit_reflect (by omega) (Nat.le_of_lt (mem_goldIndices.mp hk).1)).symm

theorem kasami_orbit_family_card {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    (kasamiOrbitFamily n).card = Nat.totient (n / 2) / 2 := by
  calc
    (kasamiOrbitFamily n).card = (goldOrbitFamily n).card := by
      apply index_image_card_eq_of_kernel (goldIndices n)
        (fun k => orbit n (kasamiExponent k)) (fun k => orbit n (2 ^ k + 1))
      intro k hk l hl
      exact (kasami_orbit_eq_iff hn hk hl).trans (gold_orbit_eq_iff (by omega)
        (gold_index_pos (by omega) hk) (mem_goldIndices.mp hk).1
        (gold_index_pos (by omega) hl) (mem_goldIndices.mp hl).1).symm
    _ = Nat.totient (n / 2) / 2 := gold_orbit_family_card hn heven

end

section

open OMA.S_oeis_a401119
open Classical

theorem inverse_kasami_family_card {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    (inverseKasamiOrbitFamily n).card = Nat.totient (n / 2) / 2 := by
  calc
    (inverseKasamiOrbitFamily n).card = (kasamiOrbitFamily n).card := by
      apply Finset.card_image_of_injOn
      intro u hu v hv heq
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
      have htwo : 2 ≤ n := by omega
      have hkc := kasami_exponent_gcd htwo (mem_goldIndices.mp hk).2 hodd
      have hlc := kasami_exponent_gcd htwo (mem_goldIndices.mp hl).2 hodd
      change (orbit n (kasamiExponent k)).image (mersenneInverse n) =
        (orbit n (kasamiExponent l)).image (mersenneInverse n) at heq
      rw [mersenne_inverse_image_orbit_unit htwo hkc, mersenne_inverse_image_orbit_unit htwo hlc] at heq
      exact (mersenne_inverse_orbit_eq_iff_unit htwo hkc hlc).mp heq
    _ = Nat.totient (n / 2) / 2 := kasami_orbit_family_card hn heven

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical

theorem gold_small_exponent_lt_inverse {n k : ℕ} (hn : 6 ≤ n) (hk : k ≤ n / 2) :
    2 ^ k + 1 < 2 ^ (n - 1) - 1 := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : k + 2 ≤ n - 1)
  rw [pow_add] at hpow
  change 2 ^ k * 4 ≤ 2 ^ (n - 1) at hpow
  have hp : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  omega

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical

theorem inverse_orbit_member_lower {n e : ℕ} (hn : 2 ≤ n)
    (he : e ∈ orbit n (2 ^ n - 2)) :
    2 ^ (n - 1) - 1 ≤ e := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  have hkn : k < n := Finset.mem_range.mp hk
  have hplt : 2 ^ k < 2 ^ n - 1 := power_lt_modulus hn hkn
  have hppos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  have hqpos : 0 < 2 ^ n := pow_pos (by decide : 0 < 2) n
  have hdecomp : 2 ^ k * (2 ^ n - 2) =
      (2 ^ k - 1) * (2 ^ n - 1) + (2 ^ n - 1 - 2 ^ k) := by
    have hp : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    have hq : 2 ^ n - 2 + 1 = 2 ^ n - 1 := by omega
    have ht : 2 ^ n - 1 - 2 ^ k + 2 ^ k = 2 ^ n - 1 := by omega
    nlinarith
  have hmod : (2 ^ k * (2 ^ n - 2)) % (2 ^ n - 1) =
      2 ^ n - 1 - 2 ^ k := by
    rw [hdecomp]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
      Nat.zero_mod, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have hple : 2 ^ k ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hdouble : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  omega

end

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical
open OMA.S_oeis_a401119
open Classical

theorem gold_orbit_ne_inverse {n k : ℕ} (hn : 6 ≤ n) (hkpos : 0 < k) (hkn : k < n) :
    orbit n (2 ^ k + 1) ≠ orbit n (2 ^ n - 2) := by
  intro heq
  have hthree : 3 ≤ n := by omega
  have hsmall (j : ℕ) (hj : j ≤ n / 2)
      (he : orbit n (2 ^ j + 1) = orbit n (2 ^ n - 2)) : False := by
    have hjn : j < n := by omega
    have hjbound := (Finset.mem_Icc.mp (gold_exponent_mem_Icc hthree hjn)).2
    have hq : 8 ≤ 2 ^ n := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hthree)
    have hself : 2 ^ j + 1 ∈ orbit n (2 ^ j + 1) := by
      apply Finset.mem_image.mpr
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [pow_zero, one_mul,
        Nat.mod_eq_of_lt (by omega : 2 ^ j + 1 < 2 ^ n - 1)]
    rw [he] at hself
    exact (Nat.not_le_of_lt (gold_small_exponent_lt_inverse hn hj))
      (inverse_orbit_member_lower (by omega : 2 ≤ n) hself)
  by_cases hsmallk : k ≤ n / 2
  · exact hsmall k hsmallk heq
  · have hs : orbit n (2 ^ k + 1) = orbit n (2 ^ (n - k) + 1) :=
      (gold_orbit_eq_iff hthree hkpos hkn (by omega) (by omega)).mpr (Or.inr rfl)
    exact hsmall (n - k) (by omega) (hs.symm.trans heq)

theorem inverse_orbit_not_mem_gold_family {n : ℕ} (hn : 6 ≤ n) :
    orbit n (2 ^ n - 2) ∉ goldOrbitFamily n := by
  intro h
  rcases Finset.mem_image.mp h with ⟨k, hk, he⟩
  exact gold_orbit_ne_inverse hn (gold_index_pos (by omega) hk) (mem_goldIndices.mp hk).1 he

end

section

open OMA.S_oeis_a401119

theorem inverse_exponent_gcd {n : ℕ} (hn : 2 ≤ n) :
    Nat.gcd (2 ^ n - 2) (2 ^ n - 1) = 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hsucc : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
  change Nat.Coprime (2 ^ n - 2) (2 ^ n - 1)
  rw [hsucc, Nat.coprime_self_add_right]
  exact Nat.coprime_one_right _

theorem mersenne_inverse_of_inverse_exponent {n : ℕ} (hn : 2 ≤ n) :
    mersenneInverse n (2 ^ n - 2) = 2 ^ n - 2 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  apply mersenne_inverse_eq_of_modEq (by omega)
  have hprod : (2 ^ n - 2) * (2 ^ n - 2) = (2 ^ n - 3) * (2 ^ n - 1) + 1 := by
    have ha : 2 ^ n - 3 + 1 = 2 ^ n - 2 := by omega
    have hb : 2 ^ n - 3 + 2 = 2 ^ n - 1 := by omega
    rw [← ha, ← hb]
    ring
  rw [hprod]
  simp only [Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
    Nat.zero_mod, zero_add, Nat.mod_mod]

end

section

open OMA.S_oeis_a401119
open Classical

theorem inverse_orbit_not_mem_inverse_gold_family {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    orbit n (2 ^ n - 2) ∉ inverseGoldOrbitFamily n := by
  intro h
  rcases (mem_inverseGoldOrbitFamily hn hodd).mp h with ⟨k, hk, he⟩
  obtain ⟨_, hlt, hcop⟩ := gold_index_unit_bounds hn hodd hk
  have htwo : 2 ≤ n := by omega
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) htwo
  have hh := he.trans (congrArg (orbit n) (mersenne_inverse_of_inverse_exponent htwo).symm)
  have heq := (mersenne_inverse_orbit_eq_iff htwo hlt hcop (by omega)
    (inverse_exponent_gcd htwo)).mp hh
  exact gold_orbit_ne_inverse hn (gold_index_pos (by omega) hk) (mem_goldIndices.mp hk).1 heq

end

section

open OMA.S_oeis_a401119

theorem binary_weight_inverse_exponent {n : ℕ} (hn : 0 < n) :
    binaryWeight (2 ^ n - 2) = n - 1 := by
  have hp : 0 < 2 ^ (n - 1) := pow_pos (by decide : 0 < 2) _
  have hq : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [show 2 ^ n - 2 = 2 * (2 ^ (n - 1) - 1) by omega,
    binary_weight_double, binary_weight_mersenne]

theorem inverse_orbit_not_mem_kasami_family {n : ℕ} (hn : 6 ≤ n) :
    orbit n (2 ^ n - 2) ∉ kasamiOrbitFamily n := by
  intro h
  rcases Finset.mem_image.mp h with ⟨k, hk, he⟩
  obtain ⟨j, _hj, hjp, hjn, _, hje⟩ := kasami_small_representative hn hk
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
  have hw := kasami_weight_of_orbit_equality (by omega) hjp hjn
    (by omega : 2 ^ n - 2 < 2 ^ n - 1) (hje.trans he)
  rw [binary_weight_inverse_exponent (by omega)] at hw
  omega

end

section

open OMA.S_oeis_a401119
open Classical

theorem inverse_orbit_not_mem_inverse_kasami_family {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    orbit n (2 ^ n - 2) ∉ inverseKasamiOrbitFamily n := by
  intro h
  rcases (mem_inverseKasamiOrbitFamily hn hodd).mp h with ⟨k, hk, he⟩
  have htwo : 2 ≤ n := by omega
  have hcop := kasami_exponent_gcd htwo (mem_goldIndices.mp hk).2 hodd
  have hh := he.trans (congrArg (orbit n) (mersenne_inverse_of_inverse_exponent htwo).symm)
  have hbase := (mersenne_inverse_orbit_eq_iff_unit htwo hcop (inverse_exponent_gcd htwo)).mp hh
  exact inverse_orbit_not_mem_kasami_family hn (Finset.mem_image.mpr ⟨k, hk, hbase⟩)

end

section

open OMA.S_oeis_a401119

theorem kasami_exponent_base_four (a : ℕ) :
    kasamiExponent (2 * a) = 4 ^ (2 * a) - 4 ^ a + 1 := by
  unfold kasamiExponent
  rw [pow_mul (2 : ℕ) 2 (2 * a), pow_mul (2 : ℕ) 2 a]
  norm_num

end

section



def kasamiNegativeDigits {m : ℕ} (a b h : ZMod m) : List (ZMod m) :=
  [a, a + 2 * b, b, 2 * a + b, h]

def kasamiPositiveDigits {m : ℕ} (a b : ZMod m) : List (ZMod m) :=
  [0, 2 * a, 2 * b, 2 * a + 2 * b, a + b]

theorem kasami_double_relation_impossible {m : ℕ} (a b : ZMod m)
    (ha : ∀ j : ℕ, 0 < j → j ≤ 5 → (j : ZMod m) * a ≠ 0)
    (hbad : 2 * a + b = 0)
    (hmem : 2 * a = a ∨ 2 * a = b ∨ 2 * a = 2 * a + b ∨
      2 * a = a + 2 * b ∨ 2 * a = a + b) : False := by
  rcases hmem with h | h | h | h | h
  · apply ha 1 (by decide) (by decide)
    linear_combination h
  · apply ha 4 (by decide) (by decide)
    linear_combination h + hbad
  · apply ha 2 (by decide) (by decide)
    linear_combination h + hbad
  · apply ha 5 (by decide) (by decide)
    linear_combination h + 2 * hbad
  · apply ha 3 (by decide) (by decide)
    linear_combination h + hbad

theorem kasami_digit_support_impossible {m : ℕ} (a b h : ZMod m)
    (ha : ∀ j : ℕ, 0 < j → j ≤ 5 → (j : ZMod m) * a ≠ 0)
    (hb : ∀ j : ℕ, 0 < j → j ≤ 5 → (j : ZMod m) * b ≠ 0)
    (hs : ∀ i ∈ kasamiPositiveDigits a b, i ∈ kasamiNegativeDigits a b h) : False := by
  have ha0 : a ≠ 0 := by simpa only [Nat.cast_one, one_mul] using ha 1 (by decide) (by decide)
  have hb0 : b ≠ 0 := by simpa only [Nat.cast_one, one_mul] using hb 1 (by decide) (by decide)
  have hh : a + b = h := by
    have hmem := hs (a + b) (by simp [kasamiPositiveDigits])
    simp only [kasamiNegativeDigits, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with he | he | he | he | he
    · exact (hb0 (by linear_combination he)).elim
    · exact (hb0 (by linear_combination -he)).elim
    · exact (ha0 (by linear_combination he)).elim
    · exact (ha0 (by linear_combination -he)).elim
    · exact he
  have hzero := hs 0 (by simp [kasamiPositiveDigits])
  simp only [kasamiNegativeDigits, List.mem_cons, List.not_mem_nil, or_false, ← hh] at hzero
  have hsum : a + b ≠ 0 := by
    intro hz
    have ht := hs (2 * a) (by simp [kasamiPositiveDigits])
    simp only [kasamiNegativeDigits, List.mem_cons, List.not_mem_nil, or_false, ← hh] at ht
    rcases ht with he | he | he | he | he
    · exact ha0 (by linear_combination he)
    · apply ha 3 (by decide) (by decide)
      linear_combination he + 2 * hz
    · apply ha 3 (by decide) (by decide)
      linear_combination he + hz
    · exact hb0 (by linear_combination -he)
    · apply ha 2 (by decide) (by decide)
      linear_combination he + hz
  rcases hzero with h0 | h0 | h0 | h0 | h0
  · exact ha0 h0.symm
  · apply kasami_double_relation_impossible b a hb (by linear_combination -h0)
    have ht := hs (2 * b) (by simp [kasamiPositiveDigits])
    simp only [kasamiNegativeDigits, List.mem_cons, List.not_mem_nil, or_false, ← hh] at ht
    rcases ht with he | he | he | he | he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl (by linear_combination he)))
    · exact Or.inl he
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination he))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination he))))
  · exact hb0 h0.symm
  · apply kasami_double_relation_impossible a b ha h0.symm
    have ht := hs (2 * a) (by simp [kasamiPositiveDigits])
    simp only [kasamiNegativeDigits, List.mem_cons, List.not_mem_nil, or_false, ← hh] at ht
    tauto
  · exact hsum h0.symm

theorem kasami_five_histogram_lt {x y z w : ℕ} (hxy : x ≠ y) (hzw : z ≠ w) (h i : ℕ) :
    fourDigitHistogram [x, y, z, w, h] i < 4 := by
  simp only [fourDigitHistogram]
  split_ifs <;> omega

theorem kasami_histogram_pos_iff (xs : List ℕ) (i : ℕ) :
    0 < fourDigitHistogram xs i ↔ i ∈ xs := by
  induction xs with
  | nil => simp [fourDigitHistogram]
  | cons a xs ih =>
    by_cases h : i = a
    · subst a
      simp [fourDigitHistogram]
    · simp [fourDigitHistogram, h, ih]

theorem kasami_digit_modsum_impossible {m : ℕ} [NeZero m] (hm : 7 ≤ m) (a b h : ZMod m)
    (ha : ∀ j : ℕ, 0 < j → j ≤ 5 → (j : ZMod m) * a ≠ 0)
    (hb : ∀ j : ℕ, 0 < j → j ≤ 5 → (j : ZMod m) * b ≠ 0)
    (he : Nat.ModEq (4 ^ m - 1)
      (((kasamiPositiveDigits a b).map ZMod.val).map (fun i => 4 ^ i)).sum
      (((kasamiNegativeDigits a b h).map ZMod.val).map (fun i => 4 ^ i)).sum) : False := by
  let xs := (kasamiPositiveDigits a b).map ZMod.val
  let ys := (kasamiNegativeDigits a b h).map ZMod.val
  have hbnd (l : List (ZMod m)) : ∀ i ∈ l.map ZMod.val, i < m := by
    intro i hi
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hi
    exact z.val_lt
  have h2a : (2 : ZMod m) * a ≠ 0 := ha 2 (by decide) (by decide)
  have h2b : (2 : ZMod m) * b ≠ 0 := hb 2 (by decide) (by decide)
  have hp : ∀ i < m, fourDigitHistogram xs i < 4 := by
    intro i _
    apply kasami_five_histogram_lt
    · intro hh
      exact h2a ((ZMod.val_injective m hh).symm)
    · intro hh
      have hx : 2 * b = 2 * a + 2 * b := ZMod.val_injective m hh
      exact h2a (by linear_combination -hx)
  have hq : ∀ i < m, fourDigitHistogram ys i < 4 := by
    intro i _
    apply kasami_five_histogram_lt
    · intro hh
      have hx : a = a + 2 * b := ZMod.val_injective m hh
      exact h2b (by linear_combination -hx)
    · intro hh
      have hx : b = 2 * a + b := ZMod.val_injective m hh
      exact h2a (by linear_combination -hx)
  have hlen : 5 < 3 * m := by omega
  have eqh := four_power_multiset_rigidity xs ys (hbnd _) (hbnd _) hp hq hlen hlen he
  apply kasami_digit_support_impossible a b h ha hb
  intro i hi
  have hip : 0 < fourDigitHistogram xs i.val :=
    (kasami_histogram_pos_iff xs i.val).mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)
  rw [eqh i.val i.val_lt] at hip
  obtain ⟨j, hj, heq⟩ := List.mem_map.mp ((kasami_histogram_pos_iff ys i.val).mp hip)
  exact (ZMod.val_injective m heq) ▸ hj

theorem kasami_product_not_four_power {m a b : ℕ} (hm : 7 ≤ m)
    (ha : Nat.Coprime a m) (hb : Nat.Coprime b m) (h : ℕ) :
    ¬ Nat.ModEq (4 ^ m - 1)
      ((4 ^ (2 * a) - 4 ^ a + 1) * (4 ^ (2 * b) - 4 ^ b + 1)) (4 ^ h) := by
  let : NeZero m := ⟨by omega⟩
  intro he
  have hA (j : ℕ) (hj : 0 < j) (hle : j ≤ 5) : (j : ZMod m) * (a : ZMod m) ≠ 0 :=
    four_index_unit_small_ne_zero ha hj (by omega)
  have hB (j : ℕ) (hj : 0 < j) (hle : j ≤ 5) : (j : ZMod m) * (b : ZMod m) ≠ 0 :=
    four_index_unit_small_ne_zero hb hj (by omega)
  apply kasami_digit_modsum_impossible hm (a : ZMod m) (b : ZMod m) (h : ZMod m) hA hB
  have hpos : kasamiPositiveDigits (a : ZMod m) (b : ZMod m) =
      ([0, 2 * a, 2 * b, 2 * a + 2 * b, a + b] : List ℕ).map
        (fun i => (i : ZMod m)) := by
    simp [kasamiPositiveDigits]
  have hneg : kasamiNegativeDigits (a : ZMod m) (b : ZMod m) (h : ZMod m) =
      ([a, a + 2 * b, b, 2 * a + b, h] : List ℕ).map
        (fun i => (i : ZMod m)) := by
    simp [kasamiNegativeDigits]
  rw [hpos, hneg]
  let v (j : ℕ) : ℕ := 4 ^ (j : ZMod m).val
  change Nat.ModEq (4 ^ m - 1)
    (v 0 + (v (2*a) + (v (2*b) + (v (2*a+2*b) + (v (a+b) + 0)))))
    (v a + (v (a+2*b) + (v b + (v (2*a+b) + (v h + 0)))))
  have hv (j : ℕ) : (v j : ZMod (4^m-1)) = 4^j := by
    simp only [v, ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat, four_power_cast_mod_index]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hle (t : ℕ) : (4 : ℕ)^t ≤ 4^(2*t) :=
    Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (hle a), Nat.cast_sub (hle b),
    Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hcast
  simp only [Nat.cast_add, add_zero, hv, pow_zero, pow_add]
  linear_combination hcast

theorem kasami_product_not_two_power {m a b : ℕ} (hm : 7 ≤ m)
    (ha : Nat.Coprime a m) (hb : Nat.Coprime b m) (t : ℕ) :
    ¬ Nat.ModEq (4 ^ m - 1)
      ((4 ^ (2 * a) - 4 ^ a + 1) * (4 ^ (2 * b) - 4 ^ b + 1)) (2 ^ t) := by
  intro he
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨j, hj⟩ := ht
    have hpow : (2 : ℕ)^t = 4^j := by
      calc
        (2 : ℕ)^t = (2^2)^j := by rw [show t = 2 * j by omega, pow_mul]
        _ = 4^j := rfl
    exact kasami_product_not_four_power hm ha hb j (hpow ▸ he)
  · obtain ⟨j, hj⟩ := ht
    have hle (r : ℕ) : (4 : ℕ)^r ≤ 4^(2*r) :=
      Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
    have h4 : (4 : ZMod 3) = 1 := by decide
    have hpos : 0 < (4 : ℕ)^m := pow_pos (by decide) _
    have hdiv : 3 ∣ 4^m - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp only [Nat.cast_sub (by omega : 1 ≤ 4^m), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, h4, one_pow, sub_self]
    have h3 := (ZMod.natCast_eq_natCast_iff _ _ 3).mpr (he.of_dvd hdiv)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (hle a), Nat.cast_sub (hle b),
      Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h3
    have ht' : t = 2*j+1 := by omega
    rw [ht', pow_succ (2 : ZMod 3) (2*j), pow_mul (2 : ZMod 3) 2 j,
      show (2 : ZMod 3)^2 = 1 by decide, h4] at h3
    norm_num at h3
    exact (by decide : (1 : ZMod 3) ≠ 2) h3

end

section

open OMA.S_oeis_a401119

theorem kasami_standard_product_not_power {n k l : ℕ} (hn : 14 ≤ n)
    (hk : Nat.gcd n k = 2) (hl : Nat.gcd n l = 2) (t : ℕ) :
    ¬ Nat.ModEq (2 ^ n - 1) (kasamiExponent k * kasamiExponent l) (2 ^ t) := by
  have hn2 : 2 ∣ n := hk ▸ Nat.gcd_dvd_left n k
  have hk2 : 2 ∣ k := hk ▸ Nat.gcd_dvd_right n k
  have hl2 : 2 ∣ l := hl ▸ Nat.gcd_dvd_right n l
  obtain ⟨m, rfl⟩ := hn2
  obtain ⟨a, rfl⟩ := hk2
  obtain ⟨b, rfl⟩ := hl2
  have hca : Nat.Coprime a m := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    rw [Nat.gcd_mul_left] at hk
    omega
  have hcb : Nat.Coprime b m := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    rw [Nat.gcd_mul_left] at hl
    omega
  rw [kasami_exponent_base_four, kasami_exponent_base_four,
    show (2 : ℕ) ^ (2 * m) = 4 ^ m from pow_mul 2 2 m]
  exact kasami_product_not_two_power (by omega) hca hcb t

theorem kasami_inverse_kasami_pair_ne {n k l : ℕ} (hn : 14 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (hodd : Odd (n / 2)) :
    orbit n (kasamiExponent k) ≠ orbit n (mersenneInverse n (kasamiExponent l)) := by
  intro he
  have hc := kasami_exponent_gcd (by omega) (mem_goldIndices.mp hl).2 hodd
  obtain ⟨t, ht⟩ := product_modEq_power_of_orbit_eq_inverse (by omega) hc he
  exact kasami_standard_product_not_power hn (mem_goldIndices.mp hk).2 (mem_goldIndices.mp hl).2 t ht

end

section

open OMA.S_oeis_a401119
open Classical

theorem kasami_inverse_kasami_disjoint {n : ℕ} (hn : 14 ≤ n) (hodd : Odd (n / 2)) :
    Disjoint (kasamiOrbitFamily n) (inverseKasamiOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hkas hi
  rcases Finset.mem_image.mp hkas with ⟨k, hk, rfl⟩
  rcases (mem_inverseKasamiOrbitFamily (by omega) hodd).mp hi with ⟨l, hl, he⟩
  exact kasami_inverse_kasami_pair_ne hn hk hl hodd he.symm

theorem explicit_orbit_family_card {n : ℕ} (hn : 14 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    (explicitOrbitFamily n).card = 2 * Nat.totient (n / 2) + 1 := by
  have hsix : 6 ≤ n := by omega
  have hnot : orbit n (2 ^ n - 2) ∉
      ((goldOrbitFamily n ∪ inverseGoldOrbitFamily n) ∪ (kasamiOrbitFamily n ∪ inverseKasamiOrbitFamily n)) := by
    intro h
    rcases Finset.mem_union.mp h with hg | hk
    · rcases Finset.mem_union.mp hg with hg | hi
      · exact inverse_orbit_not_mem_gold_family hsix hg
      · exact inverse_orbit_not_mem_inverse_gold_family hsix hodd hi
    · rcases Finset.mem_union.mp hk with hk | hi
      · exact inverse_orbit_not_mem_kasami_family hsix hk
      · exact inverse_orbit_not_mem_inverse_kasami_family hsix hodd hi
  rw [explicitOrbitFamily, Finset.card_insert_of_notMem hnot,
    Finset.card_union_of_disjoint (gold_pair_kasami_pair_disjoint hn hodd),
    Finset.card_union_of_disjoint (gold_inverse_gold_disjoint hsix heven hodd),
    Finset.card_union_of_disjoint (kasami_inverse_kasami_disjoint hn hodd),
    gold_orbit_family_card hsix heven, inverse_gold_family_card hsix heven hodd,
    kasami_orbit_family_card hsix heven, inverse_kasami_family_card hsix heven hodd]
  obtain ⟨w, hw⟩ := Nat.totient_even (by omega : 2 < n / 2)
  omega

end

end MathFleet.W104.ResidueCardinality

namespace MathFleet.W104.CanonicalResidues
open MathFleet.W23.A401119 OMA.S_oeis_a401119

theorem lower1 (n : ℕ) (hn : 12 ≤ n) (he : Even n) (hr : n % 4 = 2) :
    2 * Nat.totient (n / 2) + 1 ≤ a n := by
  classical
  have hlarge : 14 ≤ n := by omega
  have hodd : Odd (n / 2) := Nat.odd_iff.mpr (by omega)
  have hs : explicitOrbitFamily n ⊆ canonicalOrbitFamily n :=
    explicit_orbit_family_subset hlarge he hodd
  change 2 * Nat.totient (n / 2) + 1 ≤ (canonicalOrbitFamily n).card
  have hc : (explicitOrbitFamily n).card = 2 * Nat.totient (n / 2) + 1 := by
    exact MathFleet.W104.ResidueCardinality.explicit_orbit_family_card hlarge he hodd
  rw [← hc]
  exact Finset.card_le_card hs

theorem lower2 (n : ℕ) (hn : 12 ≤ n) (_he : Even n) (hr : n % 8 = 4) :
    3 ≤ a n := by
  classical
  have h4 : 4 * (n / 4) = n := by omega
  have ho : Odd (n / 4) := Nat.odd_iff.mpr (by omega)
  have hbl := bracken_named_card_subset (k := n / 4) (by omega) ho
  rw [h4] at hbl
  have hc := Finset.card_le_card hbl.2
  rw [hbl.1] at hc
  exact hc

theorem lower3 (n : ℕ) (hn : 12 ≤ n) (he : Even n) (hr : n % 8 = 0) :
    1 ≤ a n := by
  classical
  have h := Finset.card_le_card (ordinary_inverse_named_subset (by omega : 2 ≤ n) he)
  change 1 ≤ (canonicalOrbitFamily n).card
  simpa [ordinaryInverseOrbitFamily] using h

def Upper1 : Prop := ∀ n : ℕ, 12 ≤ n → Even n →
  n % 4 = 2 → a n ≤ 2 * Nat.totient (n / 2) + 1
def Upper2 : Prop := ∀ n : ℕ, 12 ≤ n → Even n → n % 8 = 4 → a n ≤ 3
def Upper3 : Prop := ∀ n : ℕ, 12 ≤ n → Even n → n % 8 = 0 → a n ≤ 1

theorem h1_of_upper (h : Upper1) : OMA.R_oeis_a401119_R1.H1 := by
  intro n hn he hr
  exact le_antisymm (h n hn he hr) (lower1 n hn he hr)

theorem h2_of_upper (h : Upper2) : OMA.R_oeis_a401119_R1.H2 := by
  intro n hn he hr
  exact le_antisymm (h n hn he hr) (lower2 n hn he hr)

theorem h3_of_upper (h : Upper3) : OMA.R_oeis_a401119_R1.H3 := by
  intro n hn he hr
  exact le_antisymm (h n hn he hr) (lower3 n hn he hr)

end MathFleet.W104.CanonicalResidues
