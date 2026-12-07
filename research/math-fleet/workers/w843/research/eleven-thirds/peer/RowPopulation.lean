import Init

/-! A six-bit population lookup for the bounded graph's adjacency rows. -/

namespace W402.RowPopulation

def count (bits start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count bits start n + if bits.testBit (start+n) then 1 else 0

private theorem count_congr (x y a b n : Nat)
    (same : ∀ i < n, x.testBit (a+i) = y.testBit (b+i)) :
    count x a n = count y b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count x a n + _ = count y b n + _
    rw [ih (fun i hi => same i (by omega)), same n (by omega)]

private theorem append (x a n k : Nat) :
    count x a (n+k) = count x a n + count x (a+n) k := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    change count x a (n+k) + (if x.testBit (a+(n+k)) then 1 else 0) =
      count x a n + (count x (a+n) k + (if x.testBit (a+n+k) then 1 else 0))
    rw [ih]
    simp only [Nat.add_assoc]

private theorem vanish (x a n : Nat) (zero : ∀ i < n, x.testBit (a+i) = false) :
    count x a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count x a n + (if x.testBit (a+n) then 1 else 0) = 0
    rw [ih (fun i hi => zero i (by omega)), zero n (by omega)]
    rfl

def digit (x : Nat) : Nat := (0xd6cb23b238dab238da8da691b238da8da6918da691691448 >>> (3*(x%64))) &&& 7

private theorem small : ∀ d : Fin 64, digit d.val = count d.val 0 6 := by
  decide +kernel

private theorem at_offset (bits offset : Nat) :
    digit (bits >>> offset) = count bits offset 6 := by
  let d : Fin 64 := ⟨(bits >>> offset) % 64, Nat.mod_lt _ (by decide)⟩
  have pooled : digit (bits >>> offset) = digit d.val := by
    simp only [digit, d, Nat.mod_mod]
  rw [pooled, small d]
  apply count_congr
  intro i inside
  change ((bits >>> offset) % 2^6).testBit (0+i) = bits.testBit (offset+i)
  simp only [Nat.zero_add, Nat.testBit_mod_two_pow, decide_eq_true inside, Bool.true_and,
    Nat.testBit_shiftRight]

def fourDigits (bits : Nat) : Nat :=
  digit bits + digit (bits >>> 6) + digit (bits >>> 12) + digit (bits >>> 18)

private theorem four_eq (bits : Nat) : fourDigits bits = count bits 0 24 := by
  have first : digit bits = count bits 0 6 := by simpa only [Nat.shiftRight_zero] using at_offset bits 0
  unfold fourDigits
  rw [first, at_offset, at_offset, at_offset]
  have ab := append bits 0 6 6
  have abc := append bits 0 12 6
  have abcd := append bits 0 18 6
  change count bits 0 12 = count bits 0 6 + count bits 6 6 at ab
  change count bits 0 18 = count bits 0 12 + count bits 12 6 at abc
  change count bits 0 24 = count bits 0 18 + count bits 18 6 at abcd
  rw [abcd, abc, ab]

def bounded (bits width : Nat) : Nat :=
  if width ≤ 24 then fourDigits (bits % 2^width) else count bits 0 width

theorem bounded_eq (bits width : Nat) : bounded bits width = count bits 0 width := by
  by_cases fits : width ≤ 24
  · rw [bounded, if_pos fits, four_eq]
    let low := bits % 2^width
    have split := append low 0 width (24-width)
    have unused : count low width (24-width) = 0 := by
      apply vanish
      intro i _
      simp only [low, Nat.testBit_mod_two_pow, decide_eq_false (by omega : ¬ width+i<width), Bool.false_and]
    have retained : count low 0 width = count bits 0 width := by
      apply count_congr
      intro i below
      simp only [low, Nat.zero_add, Nat.testBit_mod_two_pow, decide_eq_true below, Bool.true_and]
    simp only [Nat.zero_add, show width+(24-width) = 24 by omega, unused, Nat.add_zero, retained] at split
    exact split
  · rw [bounded, if_neg fits]

end W402.RowPopulation

#print axioms W402.RowPopulation.bounded_eq
