import IntervalSearch

namespace FourTermInterval

/-- A shorter translated interval inherits progression-freeness from the full interval. -/
theorem free_translate {chosen : Nat → Bool} {n start width : Nat}
    (h : Free chosen n) (inside : start+width ≤ n) :
    Free (fun j => chosen (start+j)) width := by
  intro a d hd hend h0 h1 h2 h3
  apply h (start+a) d hd (by omega) h0
  · simpa only [Nat.add_assoc] using h1
  · simpa only [Nat.add_assoc] using h2
  · simpa only [Nat.add_assoc] using h3

theorem count_translate (chosen : Nat → Bool) (start i width : Nat) :
    count (fun j => chosen (start+j)) i width = count chosen (start+i) width := by
  induction width generalizing i with
  | zero => rfl
  | succ width ih =>
    simp only [count, ih, Nat.add_assoc]

/-- Counts of a partial selection give rigorous lower bounds on counts of every completion. -/
theorem count_monotone {p q : Nat → Bool} (sub : ∀ j, p j = true → q j = true)
    (i width : Nat) : count p i width ≤ count q i width := by
  induction width generalizing i with
  | zero => exact Nat.le_refl 0
  | succ width ih =>
    have prev := ih (i+1)
    cases h : p i with
    | true =>
      have hq := sub i h
      simpa only [count, h, hq, if_true, Nat.add_le_add_iff_left] using prev
    | false =>
      cases hq : q i <;> simp [count, h, hq] <;> omega

/-- A branch may discard a partial selection violating a verified smaller interval bound.
This also applies when deletion does not give a useful bound for the full interval. -/
theorem partial_window_bound {chosen : Nat → Bool} {n start width b : Nat}
    (h : Free chosen n) (inside : start+width ≤ n)
    (bound : ∀ s : Nat → Bool, Free s width → count s 0 width ≤ b)
    (prior : List Nat) (hp : ∀ j ∈ prior, chosen j = true) :
    count (fun j => prior.contains j) start width ≤ b := by
  have translated := bound (fun j => chosen (start+j)) (free_translate h inside)
  rw [count_translate, Nat.add_zero] at translated
  exact Nat.le_trans (count_monotone (fun j hj => hp j (List.contains_iff_mem.mp hj)) start width) translated

#print axioms partial_window_bound

end FourTermInterval
