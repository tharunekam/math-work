import Rule30StripLanguage

/-! The full set of six-cell strip states stabilizes by the 63rd complete
period. A failed test at any depth can therefore be detected by this cutoff.
The bound uses only the 64 states and the nonempty two-input transition. -/

namespace W51.StripLanguage

open W51.MixedClock

private theorem support_nonempty (w : List Bool) (n : ℕ) : (support w n).Nonempty := by
  induction n with
  | zero => exact ⟨⟨false,false,false,false,false,false⟩, Finset.mem_univ _⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem (step (bit w n) false) hx)⟩

private theorem advance_equal (w : List Bool) (s : ℕ)
    (h : support w (w.length+s) = support w s) (k : ℕ) :
    support w (w.length+s+k) = support w (s+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change successors (bit w (w.length+s+k)) (support w (w.length+s+k)) =
      successors (bit w (s+k)) (support w (s+k))
    rw [ih]
    have same_bit : bit w (w.length+s+k) = bit w (s+k) := by
      unfold bit
      rw [Nat.add_assoc, Nat.add_mod w.length (s+k)]
      simp
    rw [same_bit]

/-- One further complete period makes no change at or after the 63rd block. -/
theorem support_stable (w : List Bool) (k : ℕ) :
    support w (w.length + w.length*63 + k) = support w (w.length*63 + k) := by
  apply advance_equal
  by_contra open_at_end
  have no_equal (b : ℕ) (hb : b ≤ 63) :
      support w (w.length+w.length*b) ≠ support w (w.length*b) := by
    intro earlier
    have distance : w.length*b + w.length*(63-b) = w.length*63 := by
      rw [← Nat.mul_add, show b+(63-b) = 63 by omega]
    have later := advance_equal w (w.length*b) earlier (w.length*(63-b))
    rw [Nat.add_assoc, distance] at later
    exact open_at_end later
  have falls (b : ℕ) (hb : b ≤ 63) :
      (support w (w.length*(b+1))).card < (support w (w.length*b)).card := by
    rw [Nat.mul_succ, Nat.add_comm (w.length*b) w.length]
    by_contra! rev
    exact no_equal b hb (Finset.eq_of_subset_of_card_le (support_nested w (w.length*b)) rev)
  have count (b : ℕ) (hb : b ≤ 64) : (support w (w.length*b)).card + b ≤ 64 := by
    induction b with
    | zero =>
      change (Finset.univ : Finset Window).card + 0 ≤ 64
      decide
    | succ b ih =>
      have prev := ih (by omega)
      have less := falls b (by omega)
      omega
  have relation := count 64 (by decide)
  have pos := Finset.card_pos.mpr (support_nonempty w (w.length*64))
  omega

private theorem support_after (w : List Bool) (b k : ℕ) (hb : 63 ≤ b) :
    support w (w.length*b+k) = support w (w.length*63+k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction d with
  | zero => rfl
  | succ d ih =>
    have now := support_stable w (w.length*d+k)
    have a : w.length*(63+(d+1))+k =
        w.length + w.length*63 + (w.length*d+k) := by
      rw [Nat.mul_add w.length 63 (d+1), Nat.mul_succ w.length d]; omega
    have b : w.length*(63+d)+k = w.length*63+(w.length*d+k) := by
      rw [Nat.mul_add]; omega
    rw [a, now, ←b]
    exact ih

/-- The Boolean test never changes after depth 63, for every input word. -/
theorem check_stable (w : List Bool) (b : ℕ) (hb : 63 ≤ b) : check w b = check w 63 := by
  unfold check
  simp only [support_after w b _ hb]

private theorem descendants (w : List Bool) (b d k : ℕ) :
    support w (w.length*(b+d)+k) ⊆ support w (w.length*b+k) := by
  induction d with
  | zero => exact fun _ h => h
  | succ d ih =>
    have t : w.length*(b+(d+1))+k = w.length+(w.length*(b+d)+k) := by
      rw [show b+(d+1)=(b+d)+1 by omega, Nat.mul_succ]; omega
    rw [t]
    exact fun _ h => ih (support_nested w _ h)

private theorem pass_earlier (w : List Bool) (b d : ℕ) (h : check w (b+d) = true) :
    check w b = true := by
  obtain ⟨j,white,x,y,hx,hy,different⟩ := of_decide_eq_true h
  apply decide_eq_true
  exact ⟨j,white,x,y,descendants w b d j hx,descendants w b d j hy,different⟩

/-- Failure at any depth is equivalent to failure of the single cutoff test. -/
theorem failure_iff_cutoff (w : List Bool) : (∃ b, check w b = false) ↔ check w 63 = false := by
  constructor
  · rintro ⟨b,bad⟩
    by_cases large : 63 ≤ b
    · rw [←check_stable w b large]
      exact bad
    · cases h : check w 63 with
      | false => rfl
      | true =>
        have eq : b + (63-b) = 63 := by omega
        have pass := pass_earlier w b (63-b) (by simpa only [eq] using h)
        rw [bad] at pass
        contradiction
  · intro bad
    exact ⟨63,bad⟩

end W51.StripLanguage
