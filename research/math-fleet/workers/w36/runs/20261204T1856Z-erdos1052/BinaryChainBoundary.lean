import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A boundary certificate for the relaxation to arbitrary distinct odd components.
The chain contains both 3 and 9 once its length is at least three, so it is not
a valid family of pairwise coprime prime-power components. These theorems do not
give counterexamples to finiteness of unitary perfect numbers.
-/

open scoped BigOperators

namespace MathFleet.W36.BinaryChainBoundary

/-- The finite set `{3, 5, 9, ..., 2^a + 1}`, empty when `a = 0`. -/
def chain (a : ℕ) : Finset ℕ :=
  (Finset.range a).image (fun j => 2 ^ (j + 1) + 1)

theorem component_injective : Function.Injective (fun j : ℕ => 2 ^ (j + 1) + 1) := by
  intro i j hij
  have hp : 2 ^ (i + 1) = 2 ^ (j + 1) := Nat.add_right_cancel hij
  have he := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hp
  omega

theorem chain_card (a : ℕ) : (chain a).card = a := by
  rw [chain, Finset.card_image_of_injective _ component_injective, Finset.card_range]

theorem chain_odd (a : ℕ) : ∀ q ∈ chain a, Odd q := by
  intro q hq
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
  refine ⟨2 ^ j, ?_⟩
  simp only [pow_succ]
  omega

theorem chain_three_le (a : ℕ) : ∀ q ∈ chain a, 3 ≤ q := by
  intro q hq
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
  have hp : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
  simp only [pow_succ]
  omega

theorem chain_positive (a : ℕ) : ∀ q ∈ chain a, 0 < q := by
  intro q hq
  exact lt_of_lt_of_le (by decide : 0 < 3) (chain_three_le a q hq)

/-- The multiplicative telescoping identity before rewriting the indexed products
as products over a finite set. It also holds for the empty chain. -/
theorem range_binary_balance (a : ℕ) :
    (2 ^ a + 1) * (∏ j ∈ Finset.range a, (2 ^ (j + 1) + 1 + 1)) =
      2 ^ (a + 1) * (∏ j ∈ Finset.range a, (2 ^ (j + 1) + 1)) := by
  induction a with
  | zero => norm_num
  | succ a ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc
        (2 ^ (a + 1) + 1) *
            ((∏ j ∈ Finset.range a, (2 ^ (j + 1) + 1 + 1)) *
              (2 ^ (a + 1) + 1 + 1)) =
            2 * (2 ^ (a + 1) + 1) *
              ((2 ^ a + 1) * (∏ j ∈ Finset.range a, (2 ^ (j + 1) + 1 + 1))) := by
          simp only [pow_succ]
          ring
        _ = 2 * (2 ^ (a + 1) + 1) *
              (2 ^ (a + 1) * (∏ j ∈ Finset.range a, (2 ^ (j + 1) + 1))) := by
          rw [ih]
        _ = 2 ^ ((a + 1) + 1) *
              ((∏ j ∈ Finset.range a, (2 ^ (j + 1) + 1)) *
                (2 ^ (a + 1) + 1)) := by
          simp only [pow_succ]
          ring

/-- Arbitrary distinct odd components can satisfy the full binary balance at every exponent. -/
theorem chain_binary_balance (a : ℕ) :
    (2 ^ a + 1) * (∏ q ∈ chain a, (q + 1)) =
      2 ^ (a + 1) * (∏ q ∈ chain a, q) := by
  simp only [chain, Finset.prod_image component_injective.injOn]
  exact range_binary_balance a

theorem three_mem_chain {a : ℕ} (ha : 0 < a) : 3 ∈ chain a := by
  apply Finset.mem_image.mpr
  exact ⟨0, Finset.mem_range.mpr ha, by norm_num⟩

theorem nine_mem_chain {a : ℕ} (ha : 3 ≤ a) : 9 ∈ chain a := by
  apply Finset.mem_image.mpr
  exact ⟨2, Finset.mem_range.mpr (by omega), by norm_num⟩

/-- The first invalid component overlap is explicit: both 3 and 9 occur. -/
theorem chain_coprimality_obstruction {a : ℕ} (ha : 3 ≤ a) :
    3 ∈ chain a ∧ 9 ∈ chain a ∧ ¬ Nat.Coprime 3 9 := by
  exact ⟨three_mem_chain (by omega), nine_mem_chain ha, by decide⟩

theorem chain_not_pairwise_coprime {a : ℕ} (ha : 3 ≤ a) :
    ¬ (↑(chain a) : Set ℕ).Pairwise Nat.Coprime := by
  intro h
  have hc := h (three_mem_chain (by omega)) (nine_mem_chain ha) (by decide : 3 ≠ 9)
  exact (by decide : ¬ Nat.Coprime 3 9) hc

/-- No uniform binary-exponent bound follows from oddness, positivity and this
balance alone. Prime-power compatibility is essential to the original problem. -/
theorem no_uniform_binary_bound :
    ¬ ∃ A : ℕ, ∀ (a : ℕ) (s : Finset ℕ),
      0 < a → (∀ q ∈ s, Odd q) → (∀ q ∈ s, 0 < q) →
      (2 ^ a + 1) * (∏ q ∈ s, (q + 1)) = 2 ^ (a + 1) * (∏ q ∈ s, q) →
      a ≤ A := by
  rintro ⟨A, hA⟩
  have h := hA (A + 1) (chain (A + 1)) (by omega) (chain_odd (A + 1))
    (chain_positive (A + 1)) (chain_binary_balance (A + 1))
  omega

end MathFleet.W36.BinaryChainBoundary

#print axioms MathFleet.W36.BinaryChainBoundary.component_injective
#print axioms MathFleet.W36.BinaryChainBoundary.chain_card
#print axioms MathFleet.W36.BinaryChainBoundary.chain_odd
#print axioms MathFleet.W36.BinaryChainBoundary.chain_three_le
#print axioms MathFleet.W36.BinaryChainBoundary.chain_positive
#print axioms MathFleet.W36.BinaryChainBoundary.range_binary_balance
#print axioms MathFleet.W36.BinaryChainBoundary.chain_binary_balance
#print axioms MathFleet.W36.BinaryChainBoundary.three_mem_chain
#print axioms MathFleet.W36.BinaryChainBoundary.nine_mem_chain
#print axioms MathFleet.W36.BinaryChainBoundary.chain_coprimality_obstruction
#print axioms MathFleet.W36.BinaryChainBoundary.chain_not_pairwise_coprime
#print axioms MathFleet.W36.BinaryChainBoundary.no_uniform_binary_bound
