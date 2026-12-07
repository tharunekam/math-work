private def clipped (s : Nat × Nat) : Nat × Nat :=
  (Nat.land s.1 (low 218), Nat.land s.2 (low 218))

private def scalarClash (s : Nat × Nat) : Bool :=
  (diffuse 8 (Nat.land (Nat.land s.1 s.2) (low 218))).testBit 0

private theorem scalarClash_sound {s : Nat × Nat} (h : scalarClash s = true) :
    ClosedState 218 s := by
  intro c _ fr fb
  change Bit (diffuse 8 (Nat.land (Nat.land s.1 s.2) (low 218))) 0 at h
  obtain ⟨x, _, hbit⟩ := (diffuse_bit 8 _ 0).mp h
  rw [Nat.zero_add] at hbit
  obtain ⟨hb, hx⟩ := bit_and.mp hbit
  obtain ⟨hr, hl⟩ := bit_and.mp hb
  have hxN := bit_low.mp hx
  have ht := fr x hxN (by simpa only [AtBit, Nat.mul_zero, Nat.zero_add] using hr)
  have hf := fb x hxN (by simpa only [AtBit, Nat.mul_zero, Nat.zero_add] using hl)
  rw [ht] at hf
  exact Bool.noConfusion hf

private theorem clipped_ok {c : Nat → Bool} {s : Nat × Nat}
    (fr : Fact 218 c true 0 s.1) (fb : Fact 218 c false 0 s.2) :
    StateOk 218 0 0 c (clipped s) := by
  have hM : tiles 0 (low 218) < 2 ^ (512 * 2 ^ 0) :=
    tiles_bound 0 (low_lt_512 (N := 218) (by decide))
  exact ⟨fact_and_left fr, fact_and_left fb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def cutRounds : Nat → (Nat × Nat) → Nat × Nat
  | 0, s => s
  | n + 1, s =>
    if scalarClash s then s
    else
      let t := step (low 218) s
      if t == s then s else cutRounds n t

private theorem cutRounds_ok {c : Nat → Bool} (hn : ¬ Goal 218 c) :
    ∀ (n : Nat) (s : Nat × Nat), StateOk 218 0 0 c s →
      StateOk 218 0 0 c (cutRounds n s)
  | 0, _, hs => hs
  | n + 1, s, hs => by
    simp only [cutRounds]
    split
    · exact hs
    · split
      · exact hs
      · exact cutRounds_ok hn n _ (step_sound (N := 218) (g := 0) (j := 0)
          (by decide) (by decide) hn hs)

private theorem liftCut {n : Nat} {s : Nat × Nat}
    (h : ClosedState 218 (cutRounds n (clipped s))) : ClosedState 218 s := by
  intro c hn fr fb
  have hs := cutRounds_ok hn n (clipped s) (clipped_ok fr fb)
  exact h c hn hs.1 hs.2.1

private def scalar : Nat → (Nat × Nat) → Bool
  | 0, s => scalarClash (cutRounds 7 (clipped s))
  | k + 1, s =>
    let t := cutRounds (if k = 5 then 4 else 2) (clipped s)
    if scalarClash t then true
    else
      let p := (pickMask 0 (low 218) t).log2
      let bit := Nat.shiftLeft 1 p
      scalar k (Nat.lor t.1 bit, t.2) && scalar k (t.1, Nat.lor t.2 bit)

private theorem scalar_sound : ∀ (k : Nat) (s : Nat × Nat),
    scalar k s = true → ClosedState 218 s
  | 0, _, h => liftCut (n := 7) (scalarClash_sound h)
  | k + 1, s, h => by
    let t := cutRounds (if k = 5 then 4 else 2) (clipped s)
    let p := (pickMask 0 (low 218) t).log2
    let bit := Nat.shiftLeft 1 p
    apply liftCut (n := if k = 5 then 4 else 2)
    change ClosedState 218 t
    by_cases hc : scalarClash t = true
    · exact scalarClash_sound hc
    · change (if scalarClash t = true then true else
        scalar k (Nat.lor t.1 bit, t.2) && scalar k (t.1, Nat.lor t.2 bit)) = true at h
      rw [if_neg hc] at h
      have pair := Bool.and_eq_true_iff.mp h
      exact br p (scalar_sound k _ pair.1) (scalar_sound k _ pair.2)

private def scalarCollect : Nat → Nat → (Nat × Nat) → Bool × Nat
  | 0, code, s => (scalar 6 s, code)
  | k + 1, code, s =>
    if code.testBit 0 then
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let left := scalarCollect k (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let right := scalarCollect k left.2 (s.1, Nat.lor s.2 bit)
      (left.1 && right.1, right.2)
    else (scalar 6 s, Nat.shiftRight code 1)

private theorem scalarCollect_sound (k code : Nat) (s : Nat × Nat)
    (h : (scalarCollect k code s).1 = true) : ClosedState 218 s := by
  induction k generalizing code s with
  | zero => exact scalar_sound 6 s h
  | succ k ih =>
    by_cases bit : code.testBit 0 = true
    · simp only [scalarCollect, if_pos bit] at h
      have pair := Bool.and_eq_true_iff.mp h
      exact br _ (ih _ _ pair.1) (ih _ _ pair.2)
    · simp only [scalarCollect, if_neg bit] at h
      exact scalar_sound 6 s h

