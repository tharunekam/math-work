import ActualRule30

/-! Transport of signed pair counts along the Rule 30 cone. -/

namespace Rule30Frequency

theorem white_left_of_cone (t : ℕ) (i : ℤ) (hi : i < -(t : ℤ)) :
    Rule30.state t i = false := by
  induction t generalizing i with
  | zero =>
    simp only [Rule30.state_zero]
    have h : i ≠ 0 := by omega
    simp [h]
  | succ t ih =>
    change xor (Rule30.state t (i - 1)) (Rule30.state t i || Rule30.state t (i + 1)) = false
    rw [ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)] <;> rfl

theorem column_bias_white_boundary (n : ℕ) (i : ℤ) (hi : i ≤ -(n : ℤ)) :
    columnBias n i = -(n : ℤ) := by
  unfold columnBias
  calc
    _ = ∑ _t ∈ Finset.range n, (-1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [white_left_of_cone t i (by omega)] <;> rfl
    _ = _ := by simp

theorem center_bias_from_cone (n width : ℕ) (hwidth : n ≤ 2 * width) :
    alternating (fun i => 2 * patternBias n i + sign (Rule30.state 0 i) -
      sign (Rule30.state n i)) (2 * width) 0 = columnBias n 0 + (n : ℤ) := by
  rw [center_strip_transport, column_bias_white_boundary n _ (by omega)] <;> omega

end Rule30Frequency

#print axioms Rule30Frequency.white_left_of_cone
#print axioms Rule30Frequency.column_bias_white_boundary
#print axioms Rule30Frequency.center_bias_from_cone
