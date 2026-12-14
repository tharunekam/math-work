import DonorThreeFirst7759
import DonorThreeSecondCoreQx4d

/-!
# The second three-donor slice of the exact R4.H2 obligation

Session sess-20261214-0559-qx4d. The R4 reduction is due to @lettucrisp,
retaining the preceding arguments of @saientropy, @adammcarter, and @Dugongue.
The order, valuation, and filtered Mersenne product facts are reused from
DonorThreeFirst7759 at commit 32355c44716fb294c5bd79569395b2b6380f1fbb,
source blob 87f9ef0bf61287c0bb95a1118f675448abff68b3.

At q = 3 and j = 2 the exact Graham window forces k₀ = 4. The original
excluded-core filters imply k ≥ 4, so the original outer balance contradicts
DonorThreeSecondCoreQx4d.balance_impossible. The public registered_slice
retains the entire canonical R4.H2 telescope and finite-set conclusion,
specialized only at q = 3 and j = 2. This closes that parameter slice only.

Canonical R4 source: lefttosolve2/open-math-agents at
c73ac2880df97f53198524ada47b44565d33a98e, Git blob
f7e1afa1db209db34aa8dbc480226de513d3d223.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DonorThreeSecondApplicationQx4d

/-- The exact q = 3, j = 2 window determines the stripped binary exponent. -/
theorem three_two_window_forces_four (k₀ : ℕ) (T : Finset ℕ)
    (small : (2 : ℕ) ^ (k₀ - 1) < 3 ^ 2)
    (window :
      (3 : ℚ) ^ 2 / (2 : ℚ) ^ (k₀ - 1) ≤
        ((2048 : ℚ) / 2047) *
          (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter
              (fun m => m ≠ 3 ∧ m ∉ T)),
            ((m : ℚ) + 1) / ((m : ℚ) - 1)) * ((3 : ℚ) / 2)) :
    k₀ = 4 := by
  have upper : k₀ ≤ 4 := by
    by_contra! hlarge
    have lower_power : (2 : ℕ) ^ 4 ≤ 2 ^ (k₀ - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at lower_power small
    omega
  have lower : 4 ≤ k₀ := by
    by_contra! hsmall
    have natural_cap : (2 : ℕ) ^ (k₀ - 1) ≤ 4 := calc
      _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4 := by decide
    have rational_cap : (2 : ℚ) ^ (k₀ - 1) ≤ 4 := by
      exact_mod_cast natural_cap
    have denominator_positive : (0 : ℚ) < (2 : ℚ) ^ (k₀ - 1) :=
      pow_pos (by norm_num) _
    have strict :
        (3 : ℚ) ^ 2 / (2 : ℚ) ^ (k₀ - 1) <
          ((3 : ℚ) / 2) * ((3 : ℚ) / 2) :=
      lt_of_le_of_lt window
        (mul_lt_mul_of_pos_right (DonorThreeFirst7759.three_window_product_lt T)
          (by norm_num))
    have cross := (div_lt_iff₀ denominator_positive).mp strict
    norm_num at cross
    linarith only [cross, rational_cap]
  omega

/-- The literal canonical R4.H2 telescope and admissible exponent set,
specialized only at q = 3 and j = 2. -/
theorem registered_slice :
  ∀ k k₀ : ℕ, ∀ T : Finset ℕ, Nat.Prime 3 → 3 ≠ 2 → 2 ≤ k → 3 ^ k ≠ 9 →
    3 ^ k ∉ ({27, 81, 19321, 39601} : Finset ℕ) →
    T.Nonempty → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (ordCompl[2] (1 + 3 ^ k)).primeFactors.erase 3 ⊆ T →
    (∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase 3 ⊆ T) →
    2 ≤ k₀ → 1 ≤ 2 → 2 ^ (k₀ - 1) < 3 ^ 2 →
    3 ^ 2 * ((1 + 3 ^ k) * ∏ p ∈ T, (1 + p)) = 2 ^ k₀ * 3 ^ k * ∏ p ∈ T, p →
    Even (orderOf (2 : ZMod 3)) →
    let d := orderOf (2 : ZMod 3) / 2
    let v₀ := (2 ^ d + 1).factorization 3
    let D₀ := ordCompl[3] (2 ^ d + 1)
    v₀ ≤ 2 → Squarefree D₀ → (∀ r ∈ T, ¬ r ∣ D₀) →
    (3 : ℚ) ^ 2 / (2 : ℚ) ^ (k₀ - 1) ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ 3 ∧ m ∉ T),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
        min (((3 : ℚ) / ((3 : ℚ) - 1)) ^ (2 - v₀))
          (if 3 % 3 = 2 ∧ 5 ≤ 3 then (((2 * (3 : ℚ)) / (2 * (3 : ℚ) - 1)) ^ (2 - v₀))
           else if 3 % 3 = 1 ∧ 7 ≤ 3 ∧ 2 ≤ 2 - v₀ then
             ((3 : ℚ) / ((3 : ℚ) - 1)) * ((4 * (3 : ℚ)) / (4 * (3 : ℚ) - 1)) *
               ((((min (32 * 3 - 1) (2 * 3 ^ 2 - 1) : ℕ) : ℚ) + 1) /
                 (((min (32 * 3 - 1) (2 * 3 ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (2 - v₀ - 2)
           else ∏ t ∈ Finset.Icc 1 (2 - v₀), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    {a : ℕ | 5 ≤ a ∧ k₀ ≤ a ∧ 3 ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization 3 ≤ 2 ∧
      Squarefree (ordCompl[3] (2 ^ a + 1)) ∧ (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ T) ∧
        ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ 2 * ∏ p ∈ S', p}.Finite := by
  intro k k₀ T _prime_three _three_ne_two k_lower core_ne_nine core_not_closed
    _T_nonempty T_primes _first_closure _successor_closure _k₀_lower _j_lower
    small outer_balance _order_even
  dsimp only
  intro _valuation_upper _D₀_squarefree _D₀_disjoint window
  have simplified_window :
      (3 : ℚ) ^ 2 / (2 : ℚ) ^ (k₀ - 1) ≤
        ((2048 : ℚ) / 2047) *
          (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter
              (fun m => m ≠ 3 ∧ m ∉ T)),
            ((m : ℚ) + 1) / ((m : ℚ) - 1)) * ((3 : ℚ) / 2) := by
    convert window using 1 <;>
      norm_num [DonorThreeFirst7759.three_donor_valuation]
  have k₀_eq : k₀ = 4 := three_two_window_forces_four k₀ T small simplified_window
  have k_ge_four : 4 ≤ k := by
    by_contra! hsmall
    have cases : k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl
    · norm_num at core_ne_nine
    · norm_num at core_not_closed
  exact False.elim (DonorThreeSecondCoreQx4d.balance_impossible k T k_ge_four T_primes
    (by simpa only [k₀_eq] using outer_balance))

end DonorThreeSecondApplicationQx4d
