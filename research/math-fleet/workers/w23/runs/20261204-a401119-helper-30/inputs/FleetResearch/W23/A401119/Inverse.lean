import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Inverse, Gold, and Kasami arithmetic and digit separation. -/

namespace MathFleet.W23.A401119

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

/- Gold-family differential uniformity for the exact oeis-a401119 target
attributed to @max-otc. Only the case gcd(n,k)=2 is proved here. -/

variable {K : Type*} [Field K] [CharP K 2]

def goldLinear (k : ℕ) (x : K) : K :=
  x ^ (2 ^ k) + x

theorem gold_derivative (k : ℕ) (x : K) :
    (x + 1) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) =
      x ^ (2 ^ k) + x + 1 := by
  rw [pow_succ, pow_succ, add_pow_char_pow, one_pow]
  calc
    (x ^ (2 ^ k) + 1) * (x + 1) + x ^ (2 ^ k) * x =
        (x ^ (2 ^ k) * x + x ^ (2 ^ k) * x) + (x ^ (2 ^ k) + x + 1) := by ring
    _ = x ^ (2 ^ k) + x + 1 := by
      rw [CharTwo.add_self_eq_zero, zero_add]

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

open OMA.S_oeis_a401119
open Classical

/- Arithmetic admissibility of the Gold family for the canonical target
oeis-a401119, attributed there to @max-otc. -/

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

theorem gold_five_orbit_ne_inverse {n : ℕ} (hn : 4 ≤ n) :
    orbit n 5 ≠ orbit n (2 ^ n - 2) := by
  have hq : 16 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hsmall : 5 ∈ orbit n 5 := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt (by omega : 5 < 2 ^ n - 1)]
  intro h
  rw [h] at hsmall
  have hlo := inverse_orbit_member_lower (by omega : 2 ≤ n) hsmall
  have hhalf : 8 ≤ 2 ^ (n - 1) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ n - 1))
  omega

theorem gold_five_admissible {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 2) :
    5 ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4) := by
  have htwo : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  have hg : Nat.gcd n 2 = 2 := Nat.gcd_eq_right_iff_dvd.mpr htwo
  have hodd : Odd (n / 2) := by
    rw [Nat.odd_iff]
    omega
  simpa using gold_exponent_admissible (n := n) (k := 2)
    (by omega) (by omega) hg hodd

theorem two_le_a_of_mod_four {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 2) :
    2 ≤ a n := by
  have heven : Even n := Nat.even_iff.mpr (by omega)
  have hgold : orbit n 5 ∈
      ((Finset.Icc 1 (2 ^ n - 2)).filter
        (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) :=
    Finset.mem_image.mpr ⟨5, gold_five_admissible hn hmod, rfl⟩
  have hinverse : orbit n (2 ^ n - 2) ∈
      ((Finset.Icc 1 (2 ^ n - 2)).filter
        (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
    apply Finset.mem_image.mpr
    refine ⟨2 ^ n - 2, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · have hq : 16 ≤ 2 ^ n := by
        simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
      exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · exact inverse_exponent_gcd (by omega)
    · exact diffUnif_inverse (by omega) heven
  have hsub : ({orbit n 5, orbit n (2 ^ n - 2)} : Finset (Finset ℕ)) ⊆
      ((Finset.Icc 1 (2 ^ n - 2)).filter
        (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hgold
    · exact hinverse
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (gold_five_orbit_ne_inverse hn)] at hcard
  exact hcard

/- Algebraic Kasami reduction for the canonical oeis-a401119 target.
The target is attributed to @max-otc. The derivative identity and the exact
fiber at one are classical; see Doreen Hertel, A Note on the Kasami Power
Function, Cryptology ePrint 2005/436. This module proves a lower bound only. -/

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

theorem gold_family_subset_admissible {n : ℕ} (hn : 3 ≤ n) (hodd : Odd (n / 2)) :
    goldOrbitFamily n ⊆ ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  exact gold_orbit_mem hn hkn hg hodd

theorem gold_family_plus_inverse_le_a {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hodd : Odd (n / 2)) : Nat.totient (n / 2) / 2 + 1 ≤ a n := by
  let s := ((Finset.Icc 1 (2 ^ n - 2)).filter
    (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n)
  have htwo : 2 ≤ n := by omega
  have hinv : orbit n (2 ^ n - 2) ∈ s := by
    apply Finset.mem_image.mpr
    refine ⟨2 ^ n - 2, Finset.mem_filter.mpr ⟨?_, inverse_exponent_gcd htwo,
      diffUnif_inverse htwo heven⟩, rfl⟩
    have hq : 4 ≤ 2 ^ n := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) htwo)
    exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsub : insert (orbit n (2 ^ n - 2)) (goldOrbitFamily n) ⊆ s :=
    Finset.insert_subset_iff.mpr ⟨hinv, gold_family_subset_admissible (by omega) hodd⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (inverse_orbit_not_mem_gold_family hn),
    gold_orbit_family_card hn heven] at hc
  exact hc

theorem gold_family_lower_bound_of_mod_four {n : ℕ} (hn : 6 ≤ n) (hmod : n % 4 = 2) :
    Nat.totient (n / 2) / 2 + 1 ≤ a n := by
  apply gold_family_plus_inverse_le_a hn
  · exact Nat.even_iff.mpr (by omega)
  · rw [Nat.odd_iff]
    omega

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

def kasamiPositiveDigits {m : ℕ} (a b : ZMod m) : List (ZMod m) :=
  [0, 2 * a, 2 * b, 2 * a + 2 * b, a + b]

def kasamiNegativeDigits {m : ℕ} (a b h : ZMod m) : List (ZMod m) :=
  [a, a + 2 * b, b, 2 * a + b, h]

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

end MathFleet.W23.A401119
