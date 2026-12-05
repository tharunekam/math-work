import FormalConjectures.Other.Rule30
import DiscrepancyCore

/-! Signed pattern balance for the registered single-seed orbit. -/

namespace Rule30Frequency

theorem actual_prefix_eq_sum (f : ℕ → ℤ) (n : ℕ) :
    signedPrefix f n = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp [signedPrefix]
  | succ n ih => simp [signedPrefix, Finset.sum_range_succ, ih]

def columnBias (n : ℕ) (i : ℤ) : ℤ :=
  ∑ t ∈ Finset.range n, sign (Rule30.state t i)

def patternBias (n : ℕ) (i : ℤ) : ℤ :=
  ∑ t ∈ Finset.range n,
    signed00 (Rule30.state t (i - 1)) (Rule30.state t i) (Rule30.state t (i + 1))

theorem actual_column_balance (n : ℕ) (i : ℤ) :
    columnBias n i + columnBias n (i - 1) =
      2 * patternBias n i + sign (Rule30.state 0 i) - sign (Rule30.state n i) := by
  simpa only [actual_prefix_eq_sum, columnBias, patternBias] using
    prefix_balance Rule30.state (fun _ _ => rfl) n i

theorem center_strip_transport (n width : ℕ) :
    alternating (fun i => 2 * patternBias n i + sign (Rule30.state 0 i) -
      sign (Rule30.state n i)) (2 * width) 0 =
      columnBias n 0 - columnBias n (0 - ((2 * width : ℕ) : ℤ)) :=
  alternating_pair (columnBias n) _ (actual_column_balance n) width 0

end Rule30Frequency

#print axioms Rule30Frequency.actual_prefix_eq_sum
#print axioms Rule30Frequency.actual_column_balance
#print axioms Rule30Frequency.center_strip_transport
