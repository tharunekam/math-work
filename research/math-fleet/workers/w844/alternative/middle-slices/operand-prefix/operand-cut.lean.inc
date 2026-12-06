private noncomputable def operandCut (p B a b : ℕ) : ℕ :=
  if 173 ≤ p ∧ b ≤ 31111 ∧ B = W844.OperandRanks.cropped W844.OperandRanks.primeBits (p+1) then
    W844.OperandRanks.weight (p+1) a b
  else fastCut B a b

private theorem operandCut_eq (p B a b : ℕ) : operandCut p B a b = cutCountE B a b := by
  unfold operandCut
  split
  · rename_i h
    have within : b ≤ 31111 := h.2.1
    rw [W844.OperandRanks.weight_eq _ _ _ h.2.1, cutCountE_ok (by omega : b-a ≤ 524286)]
    rw [h.2.2]
    rfl
  · exact fastCut_eq B a b

