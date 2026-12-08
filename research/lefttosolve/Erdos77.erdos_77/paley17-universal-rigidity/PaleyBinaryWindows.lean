prelude
import Init.Omega

namespace Erdos77PaleyBinary

/-- A positive Boolean product on seven coordinates occurs at exactly the
weights between the number of forced ones and that number plus the free sites. -/
theorem window_cut (ones zeros free : Nat) (total : ones + zeros + free = 7)
    (noFour : ¬ (ones ≤ 4 ∧ 4 ≤ ones + free)) : 4 ≤ zeros ∨ 5 ≤ ones := by
  omega

/-- Different binary window types on neighboring seven-sets cannot fit into
their six-site intersection. -/
theorem overlap_impossible (commonZeros commonOnes : Nat)
    (capacity : commonZeros + commonOnes ≤ 6)
    (zeros : 4 ≤ commonZeros + 1) (ones : 5 ≤ commonOnes + 1) : False := by
  omega

/-- The sevenfold incidence counts convert uniform window bounds to the two
global upper bounds used in the projection-rank elimination. -/
theorem exception_double_count (exceptions : Nat) :
    (7 * exceptions ≤ 17 * 3 → exceptions ≤ 7) ∧
    (7 * exceptions ≤ 17 * 2 → exceptions ≤ 4) := by
  omega

/-- At an even spectral center, a single extra rank-one direction of
valuation twice the ramification index costs one unit of width as soon as
the requested precision exceeds that threshold. -/
theorem dyadic_width (e h s : Nat) :
    (8 + s + (if 2*e < h then 1 else 0) ≤ 11) ↔
    (h ≤ 2*e ∧ s ≤ 3) ∨ (2*e < h ∧ s ≤ 2) := by
  by_cases cut : 2*e < h
  · simp only [if_pos cut]
    omega
  · simp only [if_neg cut]
    omega

/-- The two monomial families detect the valuation of the twelfth
determinantal ideal once the four least coordinate valuations are known. -/
theorem even_determinant_threshold (h e a b c d : Nat) :
    (h ≤ a+b+c+d ∧ h ≤ 2*e+a+b+c) ↔ h ≤ a+b+c+min d (2*e) := by
  by_cases hd : d ≤ 2*e
  · rw [Nat.min_eq_left hd]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

end Erdos77PaleyBinary

#print axioms Erdos77PaleyBinary.window_cut
#print axioms Erdos77PaleyBinary.overlap_impossible
#print axioms Erdos77PaleyBinary.exception_double_count
#print axioms Erdos77PaleyBinary.dyadic_width
#print axioms Erdos77PaleyBinary.even_determinant_threshold
