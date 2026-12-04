import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Inverse
import FleetResearch.W23.A401119.Orbit
import Mathlib

namespace MathFleet.W23.A401119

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
open Classical

noncomputable def inverseGoldOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldOrbitFamily n).image (fun u => u.image (mersenneInverse n))

theorem gold_index_unit_bounds {n k : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2))
    (hk : k ∈ goldIndices n) :
    0 < 2 ^ k + 1 ∧ 2 ^ k + 1 < 2 ^ n - 1 ∧ Nat.gcd (2 ^ k + 1) (2 ^ n - 1) = 1 := by
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  have him := Finset.mem_Icc.mp (gold_exponent_mem_Icc (by omega : 3 ≤ n) hkn)
  have hq : 4 ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
  exact ⟨by omega, by omega, gold_exponent_gcd hg hodd⟩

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

theorem gold_and_inverse_gold_lower_bound {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hodd : Odd (n / 2)) : Nat.totient (n / 2) + 1 ≤ a n := by
  let s := ((Finset.Icc 1 (2 ^ n - 2)).filter
    (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n)
  have htwo : 2 ≤ n := by omega
  have hinv : orbit n (2 ^ n - 2) ∈ s := by
    apply Finset.mem_image.mpr
    refine ⟨2 ^ n - 2, Finset.mem_filter.mpr ⟨?_, inverse_exponent_gcd htwo,
      diffUnif_inverse htwo heven⟩, rfl⟩
    have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) htwo
    exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsub : insert (orbit n (2 ^ n - 2)) (goldOrbitFamily n ∪ inverseGoldOrbitFamily n) ⊆ s := by
    apply Finset.insert_subset_iff.mpr
    refine ⟨hinv, ?_⟩
    intro u hu
    rcases Finset.mem_union.mp hu with hg | hi
    · exact gold_family_subset_admissible (by omega) hodd hg
    · exact inverse_gold_family_subset_admissible hn hodd hi
  have hnot : orbit n (2 ^ n - 2) ∉ goldOrbitFamily n ∪ inverseGoldOrbitFamily n := by
    intro h
    rcases Finset.mem_union.mp h with hg | hi
    · exact inverse_orbit_not_mem_gold_family hn hg
    · exact inverse_orbit_not_mem_inverse_gold_family hn hodd hi
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint
    (gold_inverse_gold_disjoint hn heven hodd), gold_orbit_family_card hn heven,
    inverse_gold_family_card hn heven hodd] at hc
  change Nat.totient (n / 2) + 1 ≤ s.card
  obtain ⟨w, hw⟩ := Nat.totient_even (by omega : 2 < n / 2)
  omega

theorem gold_and_inverse_gold_lower_bound_of_mod_four {n : ℕ} (hn : 6 ≤ n) (hmod : n % 4 = 2) :
    Nat.totient (n / 2) + 1 ≤ a n := by
  apply gold_and_inverse_gold_lower_bound hn
  · exact Nat.even_iff.mpr (by omega)
  · rw [Nat.odd_iff]
    omega

end MathFleet.W23.A401119
