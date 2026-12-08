import Init

namespace W402.LongestPath.Adaptive

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, bits => if bits = 0 then 0 else 1 + countBits fuel (bits &&& (bits-1))

private def ones : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, x => x%2 + ones w (x/2)

private theorem ones_zero (w : Nat) : ones w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [ones] using ih

private theorem ones_le (w x : Nat) : ones w x ≤ w := by
  induction w generalizing x with
  | zero => exact Nat.zero_le _
  | succ w ih =>
    rw [ones]
    have bound := ih (x/2)
    omega

private theorem half_and (x y : Nat) : (x &&& y)/2 = x/2 &&& (y/2) := by
  have h := Nat.shiftRight_and_distrib (a:=x) (b:=y) (i:=1)
  simpa only [Nat.shiftRight_eq_div_pow, Nat.pow_one] using h

private theorem ones_clear (w x : Nat) (pos : x ≠ 0) (bound : x < 2^w) :
    ones w (x &&& (x-1)) + 1 = ones w x := by
  induction w generalizing x with
  | zero => simp at bound; omega
  | succ w ih =>
    have half : x/2 < 2^w := by rw [Nat.pow_succ] at bound; omega
    have low : (x &&& (x-1)) % 2 = 0 := by
      apply Classical.byContradiction
      intro miss
      have odd : (x &&& (x-1)) % 2 = 1 := by omega
      have pair := Nat.and_mod_two_eq_one.mp odd
      omega
    rw [ones, ones, low, Nat.zero_add, half_and]
    by_cases odd : x%2 = 1
    · have halves : (x-1)/2 = x/2 := by omega
      rw [halves, Nat.and_self, odd]
      omega
    · have halves : (x-1)/2 = x/2-1 := by omega
      have done := ih (x/2) (by omega) half
      rw [halves]
      omega

private theorem countBits_eq (w fuel x : Nat) (cap : x < 2^w) (enough : ones w x ≤ fuel) :
    countBits fuel x = ones w x := by
  induction fuel generalizing x with
  | zero =>
    by_cases h : x=0
    · subst x; rw [ones_zero]; rfl
    · have := ones_clear w x h cap; omega
  | succ n ih =>
    by_cases h : x=0
    · subst x; simp [countBits, ones_zero]
    · have step := ones_clear w x h cap
      have bound : x &&& (x-1) < 2^w := Nat.lt_of_le_of_lt Nat.and_le_left cap
      rw [countBits, if_neg h, ih _ bound (by omega)]
      omega

private theorem ones_remove (w x j : Nat) (cap : x < 2^w) (hit : x.testBit j = true) :
    ones w (x-2^j) + 1 = ones w x := by
  induction w generalizing x j with
  | zero =>
    have zero : x=0 := by simpa using cap
    simp [zero] at hit
  | succ w ih =>
    have half : x/2 < 2^w := by rw [Nat.pow_succ] at cap; omega
    cases j with
    | zero =>
      have odd := Nat.mod_two_eq_one_iff_testBit_zero.mpr hit
      have rem : (x-1)%2 = 0 := by omega
      have div : (x-1)/2 = x/2 := by omega
      rw [Nat.pow_zero, ones, ones, rem, odd, div]
      omega
    | succ j =>
      rw [Nat.testBit_succ] at hit
      have used := ih (x/2) j half hit
      have le : 2^j ≤ x/2 := by
        apply Classical.byContradiction
        intro h
        have zero := Nat.testBit_lt_two_pow (i:=j) (x:=x/2) (by omega)
        rw [hit] at zero
        contradiction
      have rem : (x - 2^j*2) % 2 = x%2 := by omega
      have div : (x - 2^j*2) / 2 = x/2-2^j := by omega
      rw [Nat.pow_succ, ones, ones, rem, div]
      omega

/-- The fuel-limited implementation counts exactly after one domain value is removed. -/
theorem countBits_delete (w x j : Nat) (bound : x < 2^w) :
    countBits w (x - (if x.testBit j then 2^j else 0)) =
      countBits w x - (if x.testBit j then 1 else 0) := by
  cases h : x.testBit j with
  | false => simp
  | true =>
    simp only [if_true]
    have smaller : x-2^j < 2^w := Nat.lt_of_le_of_lt (Nat.sub_le ..) bound
    rw [countBits_eq w w _ smaller (ones_le ..), countBits_eq w w x bound (ones_le ..)]
    have step := ones_remove w x j bound h
    omega

example (mask j : Nat) (bound : mask < 2^21) :
    countBits 21 (mask - (if mask.testBit j then 2^j else 0)) =
      countBits 21 mask - (if mask.testBit j then 1 else 0) := countBits_delete 21 mask j bound

end W402.LongestPath.Adaptive

#print axioms W402.LongestPath.Adaptive.countBits_delete
