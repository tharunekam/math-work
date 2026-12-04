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

open OMA.S_oeis_a401119

def kasamiOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldIndices n).image (fun k => orbit n (kasamiExponent k))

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
open Classical

theorem diffUnif_kasami_of_gcd_two {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n/2)) : diffUnif n (kasamiExponent k) = 4 :=
  diffUnif_kasami_of_pair_sums hn hg ho (kasami_pair_sum_rigidity hn hg ho)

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

end

end MathFleet.W23.A401119
