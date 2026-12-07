import Mathlib

/-!
# Extracting an ordinary progression from an averaged cyclic cover

The cyclic inverse sums over all translates of a progression. Consequently
the integer pieces cover the host interval with multiplicity L rather than
partitioning it once. Exact first moments suffice to recover the zero total
discrepancy. The final positive-cell selection adapts the partition argument
in @M2gabyte's reduction for the real-valued order-two inverse (PR #35860).
-/

namespace E138Regularity.Cubic

open Finset
open scoped BigOperators

/-- A translate of every index appears exactly once in every column. -/
theorem translated_mass {G : Type*} [AddGroup G] [Fintype G] (f : G → ℝ)
    (L : ℕ) (offset : ℕ → G) :
    (∑ a : G, ∑ j ∈ range L, f (a + offset j)) = (L:ℝ) * ∑ a : G, f a := by
  classical
  have h (v : G) : (∑ a, f (a+v)) = ∑ a, f a := Equiv.sum_comp (Equiv.addRight v) f
  rw [sum_comm]
  simp only [h, sum_const, card_range, nsmul_eq_mul]

/-- High absolute discrepancy forces a long cell of increased density even
when every point occurs in the cover the same number of times. Lengths and
counts are allowed to vanish on unused slots in a chosen indexing family. -/
theorem long_cell_from_cover {ι : Type*} [Fintype ι] [Nonempty ι]
    (len hits : ι → ℕ) (total δ gain cut : ℝ) (hδ : 0 ≤ δ) (hg : 0 ≤ gain)
    (hc : 0 < cut) (sub : ∀ i, hits i ≤ len i)
    (sizes : ∑ i, (len i : ℝ) = total) (counts : ∑ i, (hits i : ℝ) = δ * total)
    (budget : 2 * (gain * total + (Fintype.card ι : ℝ)*cut) ≤
      ∑ i, |(hits i : ℝ) - δ*(len i : ℝ)|) :
    ∃ i, cut ≤ (len i : ℝ) ∧ (δ + gain)*(len i : ℝ) ≤ (hits i : ℝ) := by
  classical
  let D (i : ι) := (hits i : ℝ) - δ*(len i : ℝ)
  let T (i : ι) := gain*(len i : ℝ) + cut
  have zero : ∑ i, D i = 0 := by
    simp only [D, sum_sub_distrib, ← mul_sum, counts, sizes, sub_self]
  have cost : ∑ i, T i = gain*total + (Fintype.card ι : ℝ)*cut := by
    simp only [T, sum_add_distrib, ← mul_sum, sizes, sum_const, card_univ, nsmul_eq_mul]
  have bound : (∑ i, 2*T i) ≤ ∑ i, (|D i|+D i) := by
    rw [← mul_sum, cost, sum_add_distrib, zero, add_zero]
    exact budget
  obtain ⟨i,_,pick⟩ := exists_le_of_sum_le (univ_nonempty : (univ : Finset ι).Nonempty) bound
  have len0 : (0:ℝ) ≤ len i := Nat.cast_nonneg _
  have tpos : 0 < T i := add_pos_of_nonneg_of_pos (mul_nonneg hg len0) hc
  have win : T i ≤ D i := by
    by_cases h : 0 ≤ D i
    · rw [abs_of_nonneg h] at pick
      linarith
    · rw [abs_of_neg (lt_of_not_ge h)] at pick
      linarith
  have hitbound : (hits i : ℝ) ≤ len i := by exact_mod_cast sub i
  dsimp only [T,D] at win
  refine ⟨i,?_,?_⟩
  · linarith [mul_nonneg hδ len0, mul_nonneg hg len0]
  · rw [add_mul]
    linarith

end E138Regularity.Cubic
