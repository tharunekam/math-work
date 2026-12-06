/-! Closed periodic masks for the residue-class population count in the first
two intervals of the fourth endpoint. The finite class-count theorem and the
segmented arithmetic are due to @tushargupta-hy. -/

private theorem shift_cancel (z r : ℕ) : (z <<< r) >>> r = z := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  simp [show r ≤ r+j by omega]

private def planeSum (z mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => planeSum z mask i + ((z >>> i) &&& mask)

private theorem planeSum_eq (z g depth : ℕ) : ∀ n,
    planeSum z (H2Seg.periodic g depth) n = H2Pop.classSum z g depth n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change planeSum z (H2Seg.periodic g depth) n + ((z >>> n) &&& H2Seg.periodic g depth) =
      H2Pop.classSum z g depth n + ((z &&& (H2Seg.periodic g depth <<< n)) >>> n)
    rw [ih, Nat.shiftRight_and_distrib, shift_cancel]

private theorem plane_rank (z n limit g depth modulus mask : ℕ)
    (hz : z < 2^n) (hl : n ≤ limit) (cap : limit ≤ 524286)
    (pattern : mask = H2Seg.periodic g depth) (level : H1P2E.Lv (limit,g,depth,modulus)) :
    planeSum z mask g % modulus = H1P2E.ecnt z n := by
  rw [pattern, planeSum_eq]
  exact (H1P2E.lvl (e := (limit,g,depth,modulus)) (N := n) level hz hl le_rfl).trans
    (H1P2E.ecnt_spec (N := n) hz (hl.trans cap) le_rfl).symm
