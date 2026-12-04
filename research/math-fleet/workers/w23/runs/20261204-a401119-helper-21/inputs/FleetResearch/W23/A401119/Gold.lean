import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.Inverse
import Mathlib

namespace MathFleet.W23.A401119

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

end

section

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

variable {K : Type*} [Field K] [CharP K 2]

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

end

section

theorem kasami_cube_factor (k : ℕ) :
    (2 ^ k + 1) * kasamiExponent k = (2 ^ k) ^ 3 + 1 := by
  have ha := kasami_exponent_add k
  rw [show 2 * k = k + k by omega, pow_add] at ha
  have hb : (2 ^ k + 1) * (kasamiExponent k + 2 ^ k) =
      (2 ^ k + 1) * (2 ^ k * 2 ^ k + 1) := congrArg (fun z => (2 ^ k + 1) * z) ha
  nlinarith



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

open OMA.S_oeis_a401119

theorem gold_large_common_divisor_obstruction {n k t : ℕ} (hn : n ≠ 0) (ht : 3 ≤ t)
    (htn : t ∣ n) (htk : t ∣ k) : 2^t ≤ diffUnif n (2^k+1) := by
  have hq : 8 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  obtain ⟨j, rfl⟩ := htk
  have h : Nat.ModEq (2^t-1) (2^(t*j)) 1 := by
    rw [pow_mul]
    simpa only [one_pow] using (power_period t).pow j
  have hp := h.add_right 1
  change (2^(t*j)+1)%(2^t-1) = 2%(2^t-1) at hp
  rw [Nat.mod_eq_of_lt (by omega : 2 < 2^t-1)] at hp
  exact frobenius_subfield_obstruction (j:=1) (by omega) hn htn (Nat.succ_ne_zero _) hp

theorem gold_unit_index_even {n k : ℕ} (he : Even n)
    (hc : Nat.gcd (2^k+1) (2^n-1) = 1) : Even k := by
  rcases Nat.even_or_odd k with h | h
  · exact h
  · have hplus : 3 ∣ 2^k+1 := by
      simpa only [one_pow] using h.nat_add_dvd_pow_add_pow 2 1
    have hthree := Nat.dvd_gcd hplus (three_dvd_mersenne_of_even he)
    rw [hc] at hthree
    norm_num at hthree

theorem gold_unit_du_four_gcd {n k : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hc : Nat.gcd (2^k+1) (2^n-1) = 1) (hd : diffUnif n (2^k+1) = 4) :
    Nat.gcd n k = 2 := by
  have ht : 2 ∣ Nat.gcd n k := Nat.dvd_gcd (even_iff_two_dvd.mp he)
    (even_iff_two_dvd.mp (gold_unit_index_even he hc))
  have hpos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (by omega)
  by_contra hne
  have hg : 3 ≤ Nat.gcd n k := by omega
  have h := gold_large_common_divisor_obstruction (by omega : n ≠ 0) hg
    (Nat.gcd_dvd_left n k) (Nat.gcd_dvd_right n k)
  have hb : 8 ≤ 2^(Nat.gcd n k) := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  omega

theorem gold_gcd_two_unit_odd_half {n k : ℕ} (he : Even n)
    (hc : Nat.gcd (2^k+1) (2^n-1) = 1) (hg : Nat.gcd n k = 2) : Odd (n/2) := by
  by_contra hno
  have hpar : n % 2 = 0 := Nat.even_iff.mp he
  have h4n : 4 ∣ n := by rw [Nat.odd_iff] at hno; omega
  have heK := Nat.even_iff.mp (gold_unit_index_even he hc)
  have h4k : ¬ 4 ∣ k := by
    intro hk
    have hh := Nat.dvd_gcd h4n hk
    rw [hg] at hh
    norm_num at hh
  have hodd : Odd (k/2) := Nat.odd_iff.mpr (by omega)
  have hplus : 5 ∣ 2^k+1 := by
    have hh := hodd.nat_add_dvd_pow_add_pow 4 1
    have hp : (4 : ℕ)^(k/2) = 2^k := by
      rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, show 2*(k/2) = k by omega]
    simpa only [one_pow, hp] using hh
  have h15 : 15 ∣ 2^n-1 := by
    have hh := Nat.pow_sub_one_mod_pow_sub_one 2 4 n
    have hmod := Nat.mod_eq_zero_of_dvd h4n
    norm_num [hmod] at hh
    exact Nat.dvd_of_mod_eq_zero hh
  have h5 : 5 ∣ 2^n-1 := dvd_trans (by decide : 5 ∣ 15) h15
  have hh := Nat.dvd_gcd hplus h5
  rw [hc] at hh
  norm_num at hh

theorem gold_unit_du_four_iff {n k : ℕ} (hn : 2 ≤ n) (he : Even n) :
    Nat.gcd (2^k+1) (2^n-1) = 1 ∧ diffUnif n (2^k+1) = 4 ↔
      Nat.gcd n k = 2 ∧ Odd (n/2) := by
  constructor
  · rintro ⟨hc, hd⟩
    have hg := gold_unit_du_four_gcd hn he hc hd
    exact ⟨hg, gold_gcd_two_unit_odd_half he hc hg⟩
  · rintro ⟨hg, ho⟩
    exact ⟨gold_exponent_gcd hg ho, diffUnif_gold_of_gcd_two hn hg⟩

end


section

open OMA.S_oeis_a401119

theorem shifted_gold_unit_du_four_iff {n i j : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hij : i ≤ j) :
    Nat.gcd (2^i+2^j) (2^n-1) = 1 ∧ diffUnif n (2^i+2^j) = 4 ↔
      Nat.gcd n (j-i) = 2 ∧ Odd (n/2) := by
  have hsplit : 2^i+2^j = 2^i*(2^(j-i)+1) := by
    rw [mul_add, mul_one, ← pow_add, show i + (j-i) = j by omega, add_comm]
  rw [hsplit, diffUnif_frobenius]
  have ht := (two_coprime_mersenne (by omega : 0 < n)).pow_left i
  have hu : Nat.gcd (2^i*(2^(j-i)+1)) (2^n-1) = 1 ↔
      Nat.gcd (2^(j-i)+1) (2^n-1) = 1 := by
    change Nat.Coprime (2^i*(2^(j-i)+1)) (2^n-1) ↔ Nat.Coprime (2^(j-i)+1) (2^n-1)
    rw [Nat.coprime_mul_iff_left, and_iff_right ht]
  rw [hu]
  exact gold_unit_du_four_iff hn he

theorem two_bits_expand {d : ℕ} (hd : binaryWeight d = 2) :
    ∃ i j : ℕ, i ≤ j ∧ d=2^i+2^j := by
  have hlen : d.bitIndices.length=2 := hd
  obtain ⟨i,j,hij⟩ := List.length_eq_two.mp hlen
  have hs := Nat.sum_map_two_pow_bitIndices d
  rw [hij] at hs
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
  rcases le_total i j with h | h
  · exact ⟨i,j,h,hs.symm⟩
  · exact ⟨j,i,h,hs.symm.trans (Nat.add_comm _ _)⟩

theorem quadratic_unit_four_forces_odd_half {n d : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hw : binaryWeight d = 2) (hc : Nat.gcd d (2^n-1) = 1) (hd : diffUnif n d = 4) :
    Odd (n/2) := by
  obtain ⟨i,j,hij,rfl⟩ := two_bits_expand hw
  exact ((shifted_gold_unit_du_four_iff hn he hij).mp ⟨hc,hd⟩).2

theorem no_quadratic_unit_four_of_four_dvd {n d : ℕ} (hn : 2 ≤ n) (hfour : 4 ∣ n)
    (hw : binaryWeight d = 2) (hc : Nat.gcd d (2^n-1) = 1) :
    diffUnif n d ≠ 4 := by
  intro hd
  have he : Even n := Nat.even_iff.mpr (by omega)
  have hh := Nat.odd_iff.mp (quadratic_unit_four_forces_odd_half hn he hw hc hd)
  omega

end

end MathFleet.W23.A401119
