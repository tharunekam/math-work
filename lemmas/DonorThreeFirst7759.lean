module
public import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4
public import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# The first three-donor budget in the exact R4 parent

Session sess-20261211-2243-7759. The original T-preserving R4 reduction and
Graham window are due to @lettucrisp, retaining @saientropy, @adammcarter,
and @Dugongue's preceding arguments. The q = 3, j = 1 exclusion already
appears in the canonical R3.H2.R3 reduction. We reuse that module's public
`orderOf_two_zmod_three` and `prod_mersenne_leaves_le`; this module supplies
the exact T-preserving R4 interface to the existing exclusion. The full
parent telescope and admissible exponent
set are retained in `registered_slice`; no bound on support or on the binary
exponent is added. The donor foundations of sessions 5f75 and a0bd remain
unchanged and separately attributed.

At q = 3 the half-order is one and its three-adic valuation is one. Thus the
remaining donor multiplier in the parent's window is one. Its filtered
Mersenne product is strictly below 3/2, while the actual binary threshold
forces the left side to be at least 3/2. This excludes this whole parameter
slice, but does not prove the full donor-finiteness statement or root theorem.

The exact original parent source has Git blob
f7e1afa1db209db34aa8dbc480226de513d3d223. The reused R3.H2.R3 source has
Git blob 2a6e3fc814a5bf8c595a8280f555a7fdfa230ced. No new arithmetic
discovery, full donor-finiteness theorem, or root solution is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DonorThreeFirst7759

/-- Multiplication by two modulo three has exactly order two. -/
theorem order_two_mod_three : orderOf (2 : ZMod 3) = 2 := by
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3.orderOf_two_zmod_three

/-- The exact half-order component in the original donor window contributes
one factor of three. -/
theorem three_donor_valuation :
    (2 ^ (orderOf (2 : ZMod 3) / 2) + 1).factorization 3 = 1 := by
  have at_three : (3 : Nat).factorization 3 = 1 := by
    simp [Nat.prime_three.factorization]
  simpa only [order_two_mod_three] using at_three

/-- The earlier public Mersenne-leaf ceiling also bounds the filtered R4
product. Even retaining its tail margin twice leaves the result below 3/2. -/
theorem three_window_product_lt (T : Finset Nat) :
    ((2048 : ℚ) / 2047) *
      (∏ m ∈ (({3, 7, 31, 127} : Finset Nat).filter
          (fun m => m ≠ 3 ∧ m ∉ T)),
        ((m : ℚ) + 1) / ((m : ℚ) - 1)) < (3 : ℚ) / 2 := by
  classical
  let leaves := ({3, 7, 31, 127} : Finset Nat).filter
    (fun m => m ≠ 3 ∧ m ∉ T)
  have members : ∀ l ∈ leaves, l.Prime ∧ l ≠ 3 ∧ ∃ e, l + 1 = 2 ^ e := by
    intro l hl
    obtain ⟨base, not_three, _⟩ := Finset.mem_filter.mp hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at base
    rcases base with rfl | rfl | rfl | rfl
    · exact False.elim (not_three rfl)
    · exact ⟨by norm_num, by decide, 3, by norm_num⟩
    · exact ⟨by norm_num, by decide, 5, by norm_num⟩
    · exact ⟨by norm_num, by decide, 7, by norm_num⟩
  have ceiling :
      (∏ m ∈ leaves, ((m : ℚ) + 1) / ((m : ℚ) - 1)) ≤
        (8388608 : ℚ) / 5803245 := by
    simpa only [if_pos rfl] using
      OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3.prod_mersenne_leaves_le
        (q := 3) (L₀ := leaves) members
  change ((2048 : ℚ) / 2047) *
    (∏ m ∈ leaves, ((m : ℚ) + 1) / ((m : ℚ) - 1)) < (3 : ℚ) / 2
  calc
    _ ≤ ((2048 : ℚ) / 2047) * (8388608 / 5803245) :=
      mul_le_mul_of_nonneg_left ceiling (by norm_num)
    _ < (3 : ℚ) / 2 := by norm_num

/-- The exact binary threshold is incompatible with the first three-donor
Graham window, for every stripped finite set. -/
theorem three_one_window_impossible (k₀ : Nat) (T : Finset Nat)
    (small : (2 : Nat) ^ (k₀ - 1) < 3)
    (window :
      (3 : ℚ) / (2 : ℚ) ^ (k₀ - 1) ≤
        ((2048 : ℚ) / 2047) *
          (∏ m ∈ (({3, 7, 31, 127} : Finset Nat).filter
              (fun m => m ≠ 3 ∧ m ∉ T)),
            ((m : ℚ) + 1) / ((m : ℚ) - 1))) : False := by
  have natural_cap : (2 : Nat) ^ (k₀ - 1) ≤ 2 := by omega
  have rational_cap : (2 : ℚ) ^ (k₀ - 1) ≤ 2 := by exact_mod_cast natural_cap
  have denominator_positive : (0 : ℚ) < (2 : ℚ) ^ (k₀ - 1) :=
    pow_pos (by norm_num) _
  have strict := lt_of_le_of_lt window (three_window_product_lt T)
  have cross := (div_lt_div_iff₀ denominator_positive
    (by norm_num : (0 : ℚ) < 2)).mp strict
  linarith

/-- The literal R4.H2 telescope and admissible exponent set specialized only
at q = 3 and j = 1. All original filters, closure premises, valuation lets,
and the full minimum expression are retained. Their window is impossible. -/
theorem registered_slice :
  ∀ k k₀ : ℕ, ∀ T : Finset ℕ, Nat.Prime 3 → 3 ≠ 2 → 2 ≤ k → 3 ^ k ≠ 9 →
    3 ^ k ∉ ({27, 81, 19321, 39601} : Finset ℕ) →
    T.Nonempty → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (ordCompl[2] (1 + 3 ^ k)).primeFactors.erase 3 ⊆ T →
    (∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase 3 ⊆ T) →
    2 ≤ k₀ → 1 ≤ 1 → 2 ^ (k₀ - 1) < 3 ^ 1 →
    3 ^ 1 * ((1 + 3 ^ k) * ∏ p ∈ T, (1 + p)) = 2 ^ k₀ * 3 ^ k * ∏ p ∈ T, p →
    Even (orderOf (2 : ZMod 3)) →
    let d := orderOf (2 : ZMod 3) / 2
    let v₀ := (2 ^ d + 1).factorization 3
    let D₀ := ordCompl[3] (2 ^ d + 1)
    v₀ ≤ 1 → Squarefree D₀ → (∀ r ∈ T, ¬ r ∣ D₀) →
    (3 : ℚ) ^ 1 / (2 : ℚ) ^ (k₀ - 1) ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ 3 ∧ m ∉ T),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
        min (((3 : ℚ) / ((3 : ℚ) - 1)) ^ (1 - v₀))
          (if 3 % 3 = 2 ∧ 5 ≤ 3 then (((2 * (3 : ℚ)) / (2 * (3 : ℚ) - 1)) ^ (1 - v₀))
           else if 3 % 3 = 1 ∧ 7 ≤ 3 ∧ 2 ≤ 1 - v₀ then
             ((3 : ℚ) / ((3 : ℚ) - 1)) * ((4 * (3 : ℚ)) / (4 * (3 : ℚ) - 1)) *
               ((((min (32 * 3 - 1) (2 * 3 ^ 2 - 1) : ℕ) : ℚ) + 1) /
                 (((min (32 * 3 - 1) (2 * 3 ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (1 - v₀ - 2)
           else ∏ t ∈ Finset.Icc 1 (1 - v₀), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    {a : ℕ | 5 ≤ a ∧ k₀ ≤ a ∧ 3 ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization 3 ≤ 1 ∧
      Squarefree (ordCompl[3] (2 ^ a + 1)) ∧ (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ T) ∧
        ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ 1 * ∏ p ∈ S', p}.Finite := by
  intro k k₀ T _prime_three _three_ne_two _k_lower _core_ne_nine _core_not_closed
    _T_nonempty _T_primes _first_closure _successor_closure _k₀_lower _j_lower
    small _outer_balance _order_even
  dsimp only
  intro _valuation_upper _D₀_squarefree _D₀_disjoint window
  have simplified_window :
      (3 : ℚ) / (2 : ℚ) ^ (k₀ - 1) ≤
        ((2048 : ℚ) / 2047) *
          (∏ m ∈ (({3, 7, 31, 127} : Finset Nat).filter
              (fun m => m ≠ 3 ∧ m ∉ T)),
            ((m : ℚ) + 1) / ((m : ℚ) - 1)) := by
    simpa [three_donor_valuation,
      show Finset.Icc (1 : Nat) 0 = ∅ from by decide] using window
  exact False.elim (three_one_window_impossible k₀ T
    (by simpa only [pow_one] using small) simplified_window)

end DonorThreeFirst7759
