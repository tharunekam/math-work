import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

/-!
A finite-product estimate for reserving one successor factor of three.
This is the algebraic component of the exponent-seven certificate tail.
-/

open scoped BigOperators

namespace SevenReservedTail

theorem prod_le_pow_card {α : Type*} (S : Finset α) (f : α → ℚ) (b : ℚ)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x) (hbound : ∀ x ∈ S, f x ≤ b) :
    ∏ x ∈ S, f x ≤ b ^ S.card := by
  calc
    ∏ x ∈ S, f x ≤ ∏ _x ∈ S, b := Finset.prod_le_prod hnonneg hbound
    _ = b ^ S.card := Finset.prod_const _

/-- Either one capacity slot is absent, or one selected factor has the sharper bound. -/
theorem prod_le_reserved_pow {α : Type*} (S : Finset α) (f : α → ℚ)
    {b d : ℚ} {c : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x) (hbound : ∀ x ∈ S, f x ≤ b)
    (hcase : S.card + 1 ≤ c ∨ ∃ r ∈ S, S.card ≤ c ∧ f r ≤ d) :
    ∏ x ∈ S, f x ≤ b ^ (c - 1) * d := by
  classical
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  rcases hcase with hsmall | ⟨r, hr, hcard, hspecial⟩
  · have hcard : S.card ≤ c - 1 := by omega
    calc
      ∏ x ∈ S, f x ≤ b ^ S.card := prod_le_pow_card S f b hnonneg hbound
      _ ≤ b ^ (c - 1) := pow_le_pow_right₀ hb hcard
      _ = b ^ (c - 1) * 1 := (mul_one _).symm
      _ ≤ b ^ (c - 1) * d := mul_le_mul_of_nonneg_left hd (pow_nonneg hb0 _)
  · have hcard' : (S.erase r).card ≤ c - 1 := by
      rw [Finset.card_erase_of_mem hr]
      exact Nat.sub_le_sub_right hcard 1
    have hrest : ∏ x ∈ S.erase r, f x ≤ b ^ (c - 1) :=
      (prod_le_pow_card (S.erase r) f b
        (fun x hx => hnonneg x (Finset.mem_of_mem_erase hx))
        (fun x hx => hbound x (Finset.mem_of_mem_erase hx))).trans
          (pow_le_pow_right₀ hb hcard')
    rw [← Finset.prod_erase_mul S f hr]
    exact mul_le_mul hrest hspecial (hnonneg r hr) (pow_nonneg hb0 _)

end SevenReservedTail

