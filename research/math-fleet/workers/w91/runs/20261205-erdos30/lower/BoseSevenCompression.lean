import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The seven marks resulting from preserving the order of all Bose ruler
differences and changing the individual gaps. -/

namespace W38.BoseSevenCompression

def parent : Fin 7 → ℕ := ![1, 6, 18, 20, 21, 27, 31]
def initial : Fin 7 → ℕ := ![0, 7, 17, 28, 42, 43, 46]
def compressed : Fin 7 → ℕ := ![0, 4, 9, 15, 22, 23, 25]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem initial_is_parent_lift :
    StrictMono initial ∧ StrictMono compressed ∧
    (∀ i : Fin 7, ∃ j : Fin 7, initial i = (11 * parent j % 48 + 48 - 11) % 48) ∧
    (∀ j : Fin 7, ∃ i : Fin 7, initial i = (11 * parent j % 48 + 48 - 11) % 48) := by decide

theorem compressed_sum_unique :
    ∀ i j k l : Fin 7, i ≤ j → k ≤ l →
      compressed i + compressed j = compressed k + compressed l → i = k ∧ j = l := by decide

theorem order_preserved :
    ∀ i j k l : Fin 7, i < j → k < l →
      (initial j - initial i < initial l - initial k ↔
        compressed j - compressed i < compressed l - compressed k) := by decide

/-- Every full-cardinality interval crop of every unit dilation has span at least 28. -/
theorem full_parent_crops :
    ∀ u : Fin 48, Nat.Coprime u.val 48 → ∀ i : Fin 7, ∃ j : Fin 7,
      28 ≤ (u.val * parent j % 48 + 48 - u.val * parent i % 48) % 48 := by decide

theorem crop_and_compressed_spans :
    (∃ u : Fin 48, Nat.Coprime u.val 48 ∧ ∃ i : Fin 7, ∀ j : Fin 7,
      (u.val * parent j % 48 + 48 - u.val * parent i % 48) % 48 ≤ 28) ∧
      compressed 6 - compressed 0 = 25 := by decide

/-- Six of the successive length comparisons already force the optimal span
25 in this ordering, even for arbitrary real marks with unit separations
between consecutive lengths. -/
theorem minimum_span_in_order (x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ)
    (h₁ : 1 ≤ x₅-x₄) (h₂ : 1 ≤ (x₆-x₅)-(x₅-x₄))
    (h₄ : 1 ≤ (x₁-x₀)-(x₆-x₄)) (h₅ : 1 ≤ (x₂-x₁)-(x₁-x₀))
    (h₁₀ : 1 ≤ (x₆-x₃)-(x₂-x₀)) (h₁₁ : 1 ≤ (x₃-x₁)-(x₆-x₃)) :
    25 ≤ x₆-x₀ := by linarith only [h₁, h₂, h₄, h₅, h₁₀, h₁₁]

end W38.BoseSevenCompression
