import FormalConjecturesUtil
import Mathlib.Tactic.LinearCombination

/-! The algebraic part of checking a lifted Ruzsa set.
Integer pair sums determine a field sum and a field product. This determines the
two field labels even for a doubled mark. -/

namespace W96FieldPairs

variable {K : Type*} [Field K]

/-- Sum and product determine the unordered pair over a field. -/
theorem pair_of_sum_product {a b c d : K} (s : a + b = c + d) (p : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have roots : (a - c) * (a - d) = 0 := by linear_combination a * s - p
  rcases mul_eq_zero.mp roots with h | h
  · have h₁ := sub_eq_zero.mp h
    exact Or.inl ⟨h₁, by linear_combination s - h₁⟩
  · have h₁ := sub_eq_zero.mp h
    exact Or.inr ⟨h₁, by linear_combination s - h₁⟩

/-- Either square root of the discriminant gives the complete unordered pair of
doubled roots. This polynomial form also applies in characteristic two. -/
theorem roots_from_discriminant {x y r : K}
    (square : r ^ 2 = (x + y) ^ 2 - 4 * (x * y)) :
    (2 * x = (x + y) + r ∧ 2 * y = (x + y) - r) ∨
    (2 * x = (x + y) - r ∧ 2 * y = (x + y) + r) := by
  have h : (r - (x - y)) * (r + (x - y)) = 0 := by linear_combination square
  rcases mul_eq_zero.mp h with h | h
  · have hr := sub_eq_zero.mp h
    rw [hr]
    left
    constructor <;> ring
  · have hr : r = -(x - y) := by linear_combination h
    rw [hr]
    right
    constructor <;> ring

/-- A set with one integer lift per field label is Sidon when the sum and product
of the two labels can both be recovered from the integer sum. -/
theorem sidon_of_sum_product_decoders (S : Set ℕ) (label sumCode productCode : ℕ → K)
    (injective : Set.InjOn label S)
    (sums : ∀ x ∈ S, ∀ y ∈ S, sumCode (x + y) = label x + label y)
    (products : ∀ x ∈ S, ∀ y ∈ S, productCode (x + y) = label x * label y) :
    IsSidon S := by
  intro a ha b hb c hc d hd he
  have s := (sums a ha c hc).symm.trans ((congrArg sumCode he).trans (sums b hb d hd))
  have p := (products a ha c hc).symm.trans ((congrArg productCode he).trans (products b hb d hd))
  rcases pair_of_sum_product s p with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨injective ha hb h₁, injective hc hd h₂⟩
  · exact Or.inr ⟨injective ha hd h₁, injective hc hb h₂⟩

end W96FieldPairs
