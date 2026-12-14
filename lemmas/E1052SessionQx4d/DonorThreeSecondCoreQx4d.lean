import Mathlib

/-!
# The second three-donor outer balance is impossible

Session sess-20261214-0559-qx4d.

This is the elementary outer-balance obstruction for the q = 3, j = 2
slice of OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4.H2. The separate
application derives k₀ = 4 from the original Graham window and retains
the entire original telescope.

The canonical T-preserving R4 reduction is due to @lettucrisp, retaining
the work of @saientropy, @adammcarter and @Dugongue. The binary-divisibility
and odd-cancellation argument below follows R4's proof of the stripped
support cardinality bound. The previous exact three-donor window
transport is due to session sess-20261211-2243-7759.

No bound on the support is assumed: its cardinality bound is derived from
the displayed outer balance. No general donor-finiteness or root theorem
is asserted by this module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DonorThreeSecondCoreQx4d

private theorem support_card_le_three (k : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (balance : (3 : ℕ) ^ 2 * ((1 + 3 ^ k) * ∏ p ∈ T, (1 + p)) =
      2 ^ 4 * 3 ^ k * ∏ p ∈ T, p) :
    T.card ≤ 3 := by
  have core_even : 2 ∣ 1 + 3 ^ k := by
    obtain ⟨m, hm⟩ := (by decide : Odd (3 : ℕ)).pow (n := k)
    exact ⟨m + 1, by omega⟩
  have support_even : 2 ^ T.card ∣ ∏ p ∈ T, (1 + p) := by
    have product_dvd :
        (∏ _p ∈ T, (2 : ℕ)) ∣ ∏ p ∈ T, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
        obtain ⟨m, hm⟩ := (hT p hp).1.odd_of_ne_two (hT p hp).2.1
        exact ⟨m + 1, by omega⟩
    simpa using product_dvd
  have combined_even :
      2 ^ (T.card + 1) ∣ (1 + 3 ^ k) * ∏ p ∈ T, (1 + p) := by
    simpa [pow_succ, Nat.mul_comm] using
      Nat.mul_dvd_mul core_even support_even
  have binary_divisor :
      2 ^ (T.card + 1) ∣ 2 ^ 4 * (3 ^ k * ∏ p ∈ T, p) := by
    have left_divisor :
        2 ^ (T.card + 1) ∣
          (3 : ℕ) ^ 2 * ((1 + 3 ^ k) * ∏ p ∈ T, (1 + p)) :=
      dvd_mul_of_dvd_right combined_even _
    rw [balance] at left_divisor
    simpa only [Nat.mul_assoc] using left_divisor
  have odd_factor : Odd (3 ^ k * ∏ p ∈ T, p) :=
    (by decide : Odd (3 : ℕ)).pow.mul
      (Finset.prod_induction _ (fun x => Odd x)
        (fun _ _ hx hy => hx.mul hy) odd_one
        fun p hp => (hT p hp).1.odd_of_ne_two (hT p hp).2.1)
  have coprime_factor :
      Nat.Coprime (2 ^ (T.card + 1)) (3 ^ k * ∏ p ∈ T, p) :=
    (Nat.coprime_two_left.mpr odd_factor).pow_left _
  have power_divisor : 2 ^ (T.card + 1) ∣ 2 ^ 4 :=
    coprime_factor.dvd_of_dvd_mul_right binary_divisor
  have card_plus_one : T.card + 1 ≤ 4 :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp power_divisor
  omega

private theorem five_le_of_support (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (p : ℕ) (hpT : p ∈ T) :
    5 ≤ p := by
  obtain ⟨hp, hp2, hp3⟩ := hT p hpT
  have hp4 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have lower := hp.two_le
  omega

private theorem euler_product_le (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (card_bound : T.card ≤ 3) :
    (∏ p ∈ T, (1 + 1 / (p : ℚ))) ≤ (216 : ℚ) / 125 := by
  have term_bound :
      ∀ p ∈ T, (1 + 1 / (p : ℚ)) ≤ (6 : ℚ) / 5 := by
    intro p hp
    have lower : (5 : ℚ) ≤ (p : ℚ) := by
      exact_mod_cast five_le_of_support T hT p hp
    have positive : (0 : ℚ) < (p : ℚ) := by linarith
    have reciprocal : (1 : ℚ) / (p : ℚ) ≤ 1 / 5 :=
      (div_le_div_iff₀ positive (by norm_num : (0 : ℚ) < 5)).mpr (by linarith)
    linarith
  calc
    (∏ p ∈ T, (1 + 1 / (p : ℚ))) ≤ ∏ _p ∈ T, ((6 : ℚ) / 5) :=
      Finset.prod_le_prod (fun p _hp => by positivity) term_bound
    _ = ((6 : ℚ) / 5) ^ T.card := Finset.prod_const _
    _ ≤ ((6 : ℚ) / 5) ^ 3 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 6 / 5) card_bound
    _ = (216 : ℚ) / 125 := by norm_num

/-- The exact original outer balance at q = 3, j = 2 and k₀ = 4 is
impossible once k ≥ 4. The cardinality bound is proved from the balance. -/
theorem balance_impossible (k : ℕ) (T : Finset ℕ) (hk : 4 ≤ k)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (balance : (3 : ℕ) ^ 2 * ((1 + 3 ^ k) * ∏ p ∈ T, (1 + p)) =
      2 ^ 4 * 3 ^ k * ∏ p ∈ T, p) :
    False := by
  have card_bound := support_card_le_three k T hT balance
  have euler_bound := euler_product_le T hT card_bound
  have product_positive : (0 : ℚ) < ∏ p ∈ T, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hT p hp).1.pos
  have euler_identity :
      (∏ p ∈ T, (1 + 1 / (p : ℚ))) * (∏ p ∈ T, (p : ℚ)) =
        ∏ p ∈ T, (1 + (p : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have nonzero : (p : ℚ) ≠ 0 := by
      exact_mod_cast (hT p hp).1.ne_zero
    field_simp [nonzero] <;> ring
  have successor_bound :
      (∏ p ∈ T, (1 + (p : ℚ))) ≤
        ((216 : ℚ) / 125) * ∏ p ∈ T, (p : ℚ) := by
    rw [← euler_identity]
    exact mul_le_mul_of_nonneg_right euler_bound product_positive.le
  have cast_balance :
      (9 : ℚ) * ((1 + (3 : ℚ) ^ k) * ∏ p ∈ T, (1 + (p : ℚ))) =
        16 * (3 : ℚ) ^ k * ∏ p ∈ T, (p : ℚ) := by
    have casted := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at casted
    norm_num at casted
    exact casted
  have scaled_bound :
      (9 : ℚ) * (1 + (3 : ℚ) ^ k) * (∏ p ∈ T, (1 + (p : ℚ))) ≤
        (9 : ℚ) * (1 + (3 : ℚ) ^ k) *
          (((216 : ℚ) / 125) * ∏ p ∈ T, (p : ℚ)) :=
    mul_le_mul_of_nonneg_left successor_bound (by positivity)
  have cleared_bound : (56 : ℚ) * (3 : ℚ) ^ k ≤ 1944 := by
    by_contra contrary
    have gap_positive : (0 : ℚ) < 56 * (3 : ℚ) ^ k - 1944 := by
      linarith
    have positive_product :=
      mul_pos gap_positive product_positive
    nlinarith [cast_balance, scaled_bound, positive_product]
  have natural_lower : (81 : ℕ) ≤ 3 ^ k := by
    calc
      81 = 3 ^ 4 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have rational_lower : (81 : ℚ) ≤ (3 : ℚ) ^ k := by
    exact_mod_cast natural_lower
  linarith

end DonorThreeSecondCoreQx4d
