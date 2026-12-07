private def scalarClash (s : Nat × Nat) : Bool :=
  decide (Nat.land (Nat.land s.1 s.2) (low 218) ≠ 0)

private theorem scalarClash_eq (s : Nat × Nat) :
    scalarClash s = (diffuse 8 (Nat.land (Nat.land s.1 s.2) (low 218))).testBit 0 := by
  let m := Nat.land (Nat.land s.1 s.2) (low 218)
  change decide (m ≠ 0) = (diffuse 8 m).testBit 0
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have hn : m ≠ 0 := of_decide_eq_true h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hn
    change Bit m i at hi
    have bound : i < 218 := bit_low.mp (bit_and.mp hi).2
    apply (diffuse_bit 8 m 0).mpr
    exact ⟨i, lt_of_lt_of_le bound (by decide : 218 ≤ 2^8), by simpa only [Nat.zero_add] using hi⟩
  · intro h
    have hn : m ≠ 0 := by
      intro hz
      obtain ⟨i, _, hi⟩ := (diffuse_bit 8 m 0).mp h
      change m.testBit (0 + i) = true at hi
      simp [hz] at hi
    exact decide_eq_true hn

