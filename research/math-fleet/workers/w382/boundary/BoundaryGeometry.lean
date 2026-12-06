import BoundarySites

namespace Erdos142Interval90.Boundary
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns

theorem mask_agree {f g : Nat → Bool} (a n : Nat)
    (same : ∀ i < n, f (a+i) = g (a+i)) : mask f a n = mask g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first : f a = g a := by simpa using same 0 (by omega)
    have rest := ih (a+1) (fun i hi => by
      simpa only [show a+1+i = a+(i+1) by omega] using same (i+1) (by omega))
    simp only [mask, first, rest]

/-- Replacing one zero digit by one adds its positional weight. -/
theorem mask_increment {f g : Nat → Bool} (a n j : Nat) (inside : j < n)
    (before : f (a+j) = false) (after : g (a+j) = true)
    (same : ∀ i < n, i ≠ j → f (a+i) = g (a+i)) :
    mask g a n = mask f a n + 2^j := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      have tail := mask_agree (f := f) (g := g) (a+1) n (fun i hi => by
        simpa only [show a+1+i = a+(i+1) by omega] using same (i+1) (by omega) (by omega))
      simp only [Nat.add_zero] at before after
      simp [mask, before, after, tail, Nat.add_comm]
    | succ j =>
      have head : f a = g a := by simpa using same 0 (by omega) (by omega)
      have offset : a+1+j = a+(j+1) := by omega
      have tail := ih (a+1) j (by omega) (by simpa only [offset] using before)
        (by simpa only [offset] using after) (fun i hi ne => by
          simpa only [show a+1+i = a+(i+1) by omega] using same (i+1) (by omega) (by omega))
      simp only [mask, head, tail, Nat.pow_succ]
      omega

def shifted (table width j : Nat) : Nat :=
  (table &&& ((2^(2^width)-1) ^^^ column width j)) <<< (2^j)

def Closed (table width : Nat) : Prop :=
  ∀ j < width, shifted table width j &&& table = shifted table width j

theorem increase {table n i j : Nat} (closed : Closed table n) (bit : j < n)
    (inside : i < 2^n) (zero : i.testBit j = false) (active : table.testBit i = true) :
    table.testBit (i+2^j) = true := by
  have one : (2^(2^n)-1).testBit i = true := by simp [Nat.testBit_two_pow_sub_one, inside]
  have target : (shifted table n j).testBit (i+2^j) = true := by
    simp [shifted, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor,
      Nat.le_add_left, one, column_get n j i bit inside, zero, active]
  have reached := congrArg (fun t : Nat => t.testBit (i+2^j)) (closed j bit)
  simpa only [Nat.testBit_and, target, Bool.true_and] using reached

private def splice (f g : Nat → Bool) (k i : Nat) := if i < k then g i else f i

theorem monotone {table n : Nat} (closed : Closed table n) (f g : Nat → Bool)
    (sub : ∀ i < n, f i = true → g i = true) (seed : table.testBit (mask f 0 n) = true) :
    table.testBit (mask g 0 n) = true := by
  have grow (k : Nat) (hk : k ≤ n) : table.testBit (mask (splice f g k) 0 n) = true := by
    induction k with
    | zero =>
      have initial : splice f g 0 = f := by
        funext i
        simp [splice]
      rw [initial]
      exact seed
    | succ k ih =>
      have prev := ih (by omega)
      have bit : k < n := by omega
      have eqOff (i : Nat) (ne : i ≠ k) : splice f g k i = splice f g (k+1) i := by
        by_cases h : i < k
        · simp [splice, h, show i < k+1 by omega]
        · simp [splice, h, show ¬ i < k+1 by omega]
      by_cases same : f k = g k
      · have eq := mask_agree (f := splice f g k) (g := splice f g (k+1)) 0 n (fun i _ => by
          by_cases e : i = k
          · subst i
            simpa [splice] using same
          · simpa only [Nat.zero_add] using eqOff i e)
        rw [← eq]
        exact prev
      · have off : f k = false := by
          cases hv : f k with
          | false => rfl
          | true => exact False.elim (same (hv.trans (sub k bit hv).symm))
        have on : g k = true := by
          cases hv : g k with
          | true => rfl
          | false => exact False.elim (same (off.trans hv.symm))
        have add := mask_increment (f := splice f g k) (g := splice f g (k+1)) 0 n k bit
          (by simp [splice, off]) (by simp [splice, on])
          (fun i _ ne => by simpa only [Nat.zero_add] using eqOff i ne)
        rw [add]
        exact increase closed bit (mask_bounded _ _ _) (by
          rw [mask_testBit _ _ _ _ bit]
          simp [splice, off]) prev
  have agree := mask_agree (f := splice f g n) (g := g) 0 n (fun i hi => by simp [splice, hi])
  rw [← agree]
  exact grow n (Nat.le_refl _)

theorem decode {word n : Nat} (h : word < 2^n) : mask word.testBit 0 n = word := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases bound : i < n
  · simpa only [Nat.zero_add] using mask_testBit word.testBit 0 n i bound
  · have power := Nat.pow_le_pow_right Nat.zero_lt_two (show n ≤ i by omega)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bounded _ _ _) power)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h power)).symm

theorem reaches_allowed {s : Nat → Bool} {table : Nat} (closed : Closed table 22)
    (free : Free s 90) (seed : table.testBit (mask s 45 22) = true) :
    table.testBit (allowed (mask s 0 45)) = true := by
  have moved : mask (fun i => s (45+i)) 0 22 = mask s 45 22 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases low : j < 22
    · simp only [mask_testBit _ _ _ _ low, Nat.zero_add]
    · have pow := Nat.pow_le_pow_right Nat.zero_lt_two (show 22 ≤ j by omega)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bounded _ _ _) pow)).trans
        (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bounded _ _ _) pow)).symm
  let w := allowed (mask s 0 45)
  have bounded : w < 2^22 := Nat.xor_lt_two_pow (by decide) (Nat.mod_lt _ (by decide))
  have growth := monotone closed (fun i => s (45+i)) w.testBit
    (fun _ hi selected => allowed_at free hi selected) (by rw [moved]; exact seed)
  simpa only [decode bounded] using growth

end Erdos142Interval90.Boundary
