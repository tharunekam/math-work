import Parity

namespace Erdos142Interval90.Orientation

open FourTermInterval

/-- Reverse the coordinates inside the finite interval [0,w). -/
def reflect (w : Nat) (s : Nat → Bool) (i : Nat) := s (w-1-i)

theorem free_reflect {w : Nat} {s : Nat → Bool} (h : Free s w) : Free (reflect w s) w := by
  intro a d hd lim x0 x1 x2 x3
  unfold reflect at x0 x1 x2 x3
  let b := w-1-(a+3*d)
  apply h b d hd (by dsimp [b]; omega) x3
  · simpa only [show b+d=w-1-(a+2*d) by dsimp [b]; omega] using x2
  · simpa only [show b+2*d=w-1-(a+d) by dsimp [b]; omega] using x1
  · simpa only [show b+3*d=w-1-a by dsimp [b]; omega] using x0

private theorem count_last (s : Nat → Bool) (i n : Nat) :
    count s i (n+1) = count s i n + (if s (i+n) then 1 else 0) := by
  induction n generalizing i with
  | zero => simp [count]
  | succ n ih =>
    rw [count, ih (i+1)]
    simp only [count]
    rw [show i+1+n=i+(n+1) by omega]
    omega

theorem count_reflect (s : Nat → Bool) (w i n : Nat) (inside : i+n ≤ w) :
    count (reflect w s) i n = count s (w-(i+n)) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    let lo := w-(i+(n+1))
    have reflected : count (reflect w s) (i+1) n = count s lo n := by
      have h := ih (i+1) (by omega)
      simpa only [show i+1+n=i+(n+1) by omega, lo] using h
    change (if s (w-1-i) then 1 else 0) + count (reflect w s) (i+1) n = count s lo (n+1)
    rw [reflected, count_last, show lo+n = w-1-i by dsimp [lo]; omega]
    exact Nat.add_comm _ _

private theorem count_same {f g : Nat → Bool} (a n : Nat)
    (agree : ∀ i, a ≤ i → i < a+n → f i = g i) : count f a n = count g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [count, agree a (by omega) (by omega)]
    rw [ih (a+1) (fun j hj hk => agree j (by omega) (by omega))]

theorem reflected_even_count (s : Nat → Bool) (n : Nat) :
    count (part (reflect (2*n) s) 0) 0 n = count (part s 1) 0 n := by
  calc
    _ = count (reflect n (part s 1)) 0 n := by
      apply count_same
      intro i _ hi
      change s (2*n-1-(2*i+0)) = s (2*(n-1-i)+1)
      congr 1 <;> omega
    _ = _ := by simpa using count_reflect (part s 1) n 0 n (by omega)

/-- Uniform bounds with a dense even class suffice. Reflection exchanges parity
at even length, so one family of fixed-even certificates covers both cases. -/
theorem upper_90_of_dense_even
    (dense : ∀ s : Nat → Bool, Free s 90 → 21 ≤ count (part s 0) 0 45 → count s 0 90 ≤ 40)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 := by
  apply Nat.le_of_not_lt
  intro tooMany
  rcases dense_residue_of_41 (by omega : 41 ≤ count s 0 90) with ev | od
  · have := dense s free ev
    omega
  · have swapped := reflected_even_count s 45
    have same := count_reflect s 90 0 90 (by omega)
    change count (part (reflect 90 s) 0) 0 45 = count (part s 1) 0 45 at swapped
    have bound := dense (reflect 90 s) (free_reflect free) (by omega)
    simp at same
    omega

#print axioms free_reflect
#print axioms reflected_even_count
#print axioms upper_90_of_dense_even
end Erdos142Interval90.Orientation
