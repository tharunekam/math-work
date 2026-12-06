import SpanBounds

namespace FourTermInterval.MaskCapacity

/-- The count comparison only needs inclusion on the interval being counted. -/
theorem count_le_on {selected possible : Nat → Bool} (start length : Nat)
    (subset : ∀ point, start ≤ point → point < start+length →
      selected point = true → possible point = true) :
    count selected start length ≤ count possible start length := by
  induction length generalizing start with
  | zero => exact Nat.le_refl 0
  | succ length ih =>
    have tail := ih (start+1) (fun point lower upper =>
      subset point (by omega) (by omega))
    cases chosen : selected start with
    | true =>
      have allowed := subset start (by omega) (by omega) chosen
      simpa only [count, chosen, allowed, if_true, Nat.add_le_add_iff_left] using tail
    | false =>
      cases h : possible start <;> simp [count, chosen, h] <;> omega

/-- A deletion certificate strictly decreases the available mask and preserves an upper bound on its capacity. -/
def deletion (cap : Nat → Nat) (word point : Nat) : Bool :=
  let smaller := word ^^^ 2^point
  decide (smaller < word ∧ cap smaller ≤ cap word)

/-- Code zero uses the size of the available set. A positive code identifies a progression. -/
def valid (width : Nat) (cap reason : Nat → Nat) (word : Nat) : Bool :=
  let code := reason word
  if code = 0 then
    decide (count (fun point => word.testBit point) 0 width ≤ cap word)
  else
    let start := (code-1) % width
    let step := (code-1) / width + 1
    decide (0 < step ∧ start+3*step < width) &&
      deletion cap word start && deletion cap word (start+step) &&
      deletion cap word (start+2*step) && deletion cap word (start+3*step)

theorem sound {width : Nat} {cap reason : Nat → Nat}
    (checked : ∀ word, word < 2^width → valid width cap reason word = true)
    (word : Nat) (range : word < 2^width)
    (selection : Nat → Bool) (free : Free selection width)
    (supported : ∀ point < width, selection point = true → word.testBit point = true) :
    count selection 0 width ≤ cap word := by
  induction word using Nat.strongRecOn with
  | ind word ih =>
    have certificate := checked word range
    by_cases zero : reason word = 0
    · simp only [valid, if_pos zero, decide_eq_true_eq] at certificate
      have countBound := certificate
      have included := count_le_on (selected := selection) (possible := fun point => word.testBit point)
        0 width (fun point _ within => supported point (by omega))
      exact Nat.le_trans included countBound
    · let start := (reason word - 1) % width
      let step := (reason word - 1) / width + 1
      simp only [valid, if_neg zero] at certificate
      change (decide (0 < step ∧ start+3*step < width) &&
        deletion cap word start && deletion cap word (start+step) &&
        deletion cap word (start+2*step) && deletion cap word (start+3*step)) = true at certificate
      simp only [Bool.and_eq_true, decide_eq_true_eq] at certificate
      obtain ⟨⟨⟨⟨⟨positive, inside⟩, atZero⟩, atOne⟩, atTwo⟩, atThree⟩ := certificate
      have close (site : Nat) (absent : selection site = false)
          (validDrop : deletion cap word site = true) : count selection 0 width ≤ cap word := by
        have drop : word ^^^ 2^site < word ∧ cap (word ^^^ 2^site) ≤ cap word :=
          of_decide_eq_true validDrop
        have stillSupported : ∀ point < width, selection point = true →
            (word ^^^ 2^site).testBit point = true := by
          intro point within chosen
          have distinct : site ≠ point := by
            intro same
            subst point
            rw [absent] at chosen
            contradiction
          rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne distinct, supported point within chosen]
          decide
        exact Nat.le_trans (ih _ drop.1 (Nat.lt_trans drop.1 range) stillSupported) drop.2
      by_cases first : selection start = true
      · by_cases second : selection (start+step) = true
        · by_cases third : selection (start+2*step) = true
          · exact close _ (Bool.eq_false_iff.mpr (free start step positive inside first second third)) atThree
          · exact close _ (Bool.eq_false_iff.mpr third) atTwo
        · exact close _ (Bool.eq_false_iff.mpr second) atOne
      · exact close _ (Bool.eq_false_iff.mpr first) atZero

/-- A checked masked block also bounds every translated subinterval of a larger free set. -/
theorem translated {width board start word : Nat} {cap reason : Nat → Nat}
    (checked : ∀ candidate, candidate < 2^width → valid width cap reason candidate = true)
    (range : word < 2^width) {selection : Nat → Bool} (free : Free selection board)
    (inside : start+width ≤ board)
    (supported : ∀ point < width, selection (start+point) = true → word.testBit point = true) :
    count selection start width ≤ cap word := by
  have direct := sound checked word range (fun point => selection (start+point))
    (free_translate free inside) supported
  simpa only [count_translate, Nat.add_zero] using direct


theorem checked_block {predicate : Nat → Bool} {start length : Nat}
    (checked : (List.range' start length).all predicate = true) :
    ∀ word, start ≤ word → word < start+length → predicate word = true := by
  intro word lower upper
  exact List.all_eq_true.mp checked word (List.mem_range'_1.mpr ⟨lower, upper⟩)

theorem combine {predicate : Nat → Bool} {lower middle upper : Nat}
    (left : ∀ word, lower ≤ word → word < middle → predicate word = true)
    (right : ∀ word, middle ≤ word → word < upper → predicate word = true) :
    ∀ word, lower ≤ word → word < upper → predicate word = true := by
  intro word below above
  by_cases earlier : word < middle
  · exact left word below earlier
  · exact right word (by omega) above

end FourTermInterval.MaskCapacity
