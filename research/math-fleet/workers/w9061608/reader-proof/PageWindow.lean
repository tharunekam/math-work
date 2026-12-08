import Init

namespace PageWindow

/-- One bit of a page stream, with the first bit at position 4095. -/
def streamBit (page : Nat → Nat) (offset : Nat) : Bool :=
  (page (offset / 4096)).testBit (4095 - offset % 4096)

/-- The candidate reader, using the final page's width bound in the crossing case. -/
def window (page : Nat → Nat) (offset width : Nat) : Nat :=
  let pageIndex := offset / 4096
  let remaining := 4096 - offset % 4096
  if width ≤ remaining then
    (page pageIndex >>> (remaining - width)) % 2^width
  else
    let tailWidth := width - remaining
    ((page pageIndex % 2^remaining) <<< tailWidth) +
      (page (pageIndex + 1) >>> (4096 - tailWidth))

/-- The scalar, accumulator-passing reference decoder used before the change. -/
def takeBits (bit : Nat → Bool) : Nat → Nat → Nat → Nat × Nat
  | 0, offset, acc => (acc, offset)
  | n+1, offset, acc => takeBits bit n (offset+1) (2*acc + (if bit offset then 1 else 0))

private theorem append_testBit (acc : Nat) (b : Bool) (j : Nat) :
    (2 * acc + (if b then 1 else 0)).testBit j =
      (if j = 0 then b else acc.testBit (j-1)) := by
  have small : (if b then 1 else 0 : Nat) < 2^1 := by cases b <;> decide
  have step := Nat.testBit_two_pow_mul_add acc small j
  by_cases zero : j = 0
  · subst j
    cases b <;> simp
  · have beyond : ¬ j < 1 := by omega
    simpa [zero, beyond] using step

theorem takeBits_testBit (bit : Nat → Bool) (n offset acc j : Nat) :
    (takeBits bit n offset acc).1.testBit j =
      (if j < n then bit (offset + n - 1 - j) else acc.testBit (j-n)) := by
  induction n generalizing offset acc with
  | zero => simp [takeBits]
  | succ n ih =>
    rw [takeBits, ih]
    by_cases h : j < n
    · rw [if_pos h, if_pos (show j < n+1 by omega)] <;> congr 1 <;> omega
    · rw [if_neg h, append_testBit]
      by_cases e : j = n
      · subst j
        simp
      · rw [if_neg (show j-n ≠ 0 by omega), if_neg (show ¬ j < n+1 by omega)] <;>
          congr 1 <;> omega

theorem takeBits_end (bit : Nat → Bool) (n offset acc : Nat) :
    (takeBits bit n offset acc).2 = offset+n := by
  induction n generalizing offset acc with
  | zero => simp [takeBits]
  | succ n ih => rw [takeBits, ih]; omega

theorem window_testBit (page : Nat → Nat) (bounded : ∀ q, page q < 2^4096)
    (offset width j : Nat) (short : width ≤ 4096) :
    (window page offset width).testBit j =
      (if j < width then streamBit page (offset + width - 1 - j) else false) := by
  let remaining := 4096 - offset % 4096
  let atBit := offset + width - 1 - j
  have pos : 0 < remaining := by dsimp [remaining]; omega
  change (if width ≤ remaining then
      (page (offset / 4096) >>> (remaining-width)) % 2^width else
      ((page (offset / 4096) % 2^remaining) <<< (width-remaining)) +
        (page (offset / 4096 + 1) >>> (4096 - (width-remaining)))).testBit j =
      (if j < width then streamBit page atBit else false)
  by_cases same : width ≤ remaining
  · rw [if_pos same, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases inside : j < width
    · have q : atBit / 4096 = offset / 4096 := by dsimp only [atBit, remaining] at *; omega
      have i : 4095 - atBit % 4096 = remaining - width + j := by
        dsimp only [atBit, remaining] at *; omega
      simp [inside, streamBit, q, i]
    · simp [inside]
  · rw [if_neg same]
    let tailWidth := width-remaining
    have tail_le : tailWidth ≤ 4096 := by dsimp [tailWidth]; omega
    have low : page (offset / 4096 + 1) >>> (4096-tailWidth) < 2^tailWidth := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
        ← Nat.pow_add, show tailWidth + (4096-tailWidth) = 4096 by omega]
      exact bounded _
    rw [Nat.shiftLeft_eq, Nat.mul_comm (_ % _) _, Nat.testBit_two_pow_mul_add _ low j]
    by_cases lastPage : j < tailWidth
    · rw [if_pos lastPage, Nat.testBit_shiftRight, if_pos (show j < width by dsimp only [tailWidth] at *; omega)]
      have q : atBit / 4096 = offset / 4096 + 1 := by dsimp only [atBit, tailWidth, remaining] at *; omega
      have i : 4095 - atBit % 4096 = (4096-tailWidth)+j := by
        dsimp only [atBit, tailWidth, remaining] at *; omega
      simp only [streamBit, q, i]
    · rw [if_neg lastPage, Nat.testBit_mod_two_pow]
      by_cases inside : j < width
      · have inHead : j-tailWidth < remaining := by dsimp only [tailWidth] at *; omega
        have q : atBit / 4096 = offset / 4096 := by dsimp only [atBit, tailWidth, remaining] at *; omega
        have i : 4095 - atBit % 4096 = j-tailWidth := by dsimp only [atBit, tailWidth, remaining] at *; omega
        simp [inside, inHead, streamBit, q, i]
      · have beyond : ¬ j-tailWidth < remaining := by dsimp only [tailWidth] at *; omega
        simp [inside, beyond]

theorem takeBits_window (page : Nat → Nat) (bounded : ∀ q, page q < 2^4096)
    (offset width acc : Nat) (short : width ≤ 4096) :
    takeBits (streamBit page) width offset acc =
      (2^width * acc + window page offset width, offset+width) := by
  have small : window page offset width < 2^width := by
    apply Nat.lt_of_not_ge
    intro large
    obtain ⟨j, high, present⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow large
    rw [window_testBit page bounded offset width j short, if_neg (by omega)] at present
    contradiction
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq
    intro j
    rw [takeBits_testBit, Nat.testBit_two_pow_mul_add acc small]
    by_cases inside : j < width
    · simp [inside, window_testBit page bounded offset width j short]
    · simp [inside]
  · exact takeBits_end _ _ _ _

end PageWindow

#print axioms PageWindow.takeBits_window
