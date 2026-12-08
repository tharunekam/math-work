import Std

namespace Erdos132.OrderedMiddleStar

/-- A strictly increasing list of natural ranks gains at least one per step. -/
theorem rank_gap (f : Nat → Nat) (N : Nat)
    (step : ∀ j, j < N → f j < f (j+1)) (i n : Nat)
    (inside : i+n ≤ N) : f i+n ≤ f (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : i+n ≤ N := by omega
    have h₂ : i+n < N := by omega
    have lo := ih h₁
    have hi := step (i+n) h₂
    simpa only [Nat.add_succ] using (show f i+(n+1) ≤ f ((i+n)+1) by omega)

/-- A sorted list of 2m+1 distinct ranks below 2m+2 takes a central rank
m or m+1, including when other such lists use the reverse orientation. -/
theorem middle_rank (f : Nat → Nat) (m : Nat)
    (step : ∀ j, j < 2*m → f j < f (j+1))
    (bound : f (2*m) < 2*m+2) : f m = m ∨ f m = m+1 := by
  have lo := rank_gap f (2*m) step 0 m (by omega)
  have hi := rank_gap f (2*m) step m m (by omega)
  have hm : m+m = 2*m := by omega
  simp only [Nat.zero_add] at lo
  rw [hm] at hi
  omega

def signed (a b : Nat) : List Nat :=
  [(a+b)%7,(a+7-b)%7,(b+7-a)%7,(14-a-b)%7]

set_option maxRecDepth 10000 in
theorem two_implies_zero : ∀ a b : Fin 7,
    (signed a.val b.val).eraseDups.length ≤ 2 → a.val = 0 ∨ b.val = 0 := by
  decide +kernel

end Erdos132.OrderedMiddleStar

#print axioms Erdos132.OrderedMiddleStar.middle_rank
#print axioms Erdos132.OrderedMiddleStar.two_implies_zero
