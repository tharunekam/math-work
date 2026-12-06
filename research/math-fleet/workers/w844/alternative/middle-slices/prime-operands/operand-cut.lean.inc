/-- Count the finite Möbius operand interval with the same certified planes used
for the segment mask. Empty operands contribute zero at every permitted width. -/
private noncomputable def fastCut (B a b : ℕ) : ℕ :=
  let n := b-a
  let z := (B >>> a) % 2^n
  if z = 0 ∧ n ≤ 524286 then 0 else planePop z n

private theorem fastCut_eq (B a b : ℕ) : fastCut B a b = cutCountE B a b := by
  unfold fastCut cutCountE
  split
  · rename_i h
    rw [h.1, H1P2E.ecnt_spec (N := b-a) (Nat.two_pow_pos (b-a)) h.2 le_rfl]
    simp [H2Pop.cntBits]
  · exact planePop_eq (Nat.mod_lt _ (Nat.two_pow_pos (b-a)))

