import IntervalSearch

namespace Erdos142Interval90

open FourTermInterval

/-- Restriction to the residue b modulo two. -/
def part (s : Nat → Bool) (b i : Nat) : Bool := s (2*i+b)

/-- Odd common differences give the two mixed configurations, distinguished by
whether the progression begins at an even or an odd original index. -/
def Mixed (e o : Nat → Bool) (n : Nat) : Prop :=
  (∀ i r, i+3*r+1 < n → e i = true → o (i+r) = true →
    e (i+2*r+1) = true → o (i+3*r+1) = true → False) ∧
  (∀ i r, i+3*r+2 < n → o i = true → e (i+r+1) = true →
    o (i+2*r+1) = true → e (i+3*r+2) = true → False)

private theorem transfer {s : Nat → Bool} {x y : Nat} (h : s x = true) (eq : x = y) :
    s y = true := eq ▸ h

theorem part_free {s : Nat → Bool} {n b : Nat} (h : Free s (2*n)) (hb : b ≤ 1) :
    Free (part s b) n := by
  intro i d hd hl p q r t
  unfold part at p q r t
  exact h (2*i+b) (2*d) (by omega) (by omega) p
    (transfer q (by omega)) (transfer r (by omega)) (transfer t (by omega))

theorem mixed_of_free {s : Nat → Bool} {n : Nat} (h : Free s (2*n)) :
    Mixed (part s 0) (part s 1) n := by
  constructor
  · intro i r hi a b c d
    unfold part at a b c d
    exact h (2*i) (2*r+1) (by omega) (by omega) a
      (transfer b (by omega)) (transfer c (by omega)) (transfer d (by omega))
  · intro i r hi a b c d
    unfold part at a b c d
    exact h (2*i+1) (2*r+1) (by omega) (by omega) a
      (transfer b (by omega)) (transfer c (by omega)) (transfer d (by omega))

/-- The parity restrictions and the mixed odd-step clauses characterize the
original progression-free predicate at every even length, including length zero. -/
theorem free_iff_parity (s : Nat → Bool) (n : Nat) :
    Free s (2*n) ↔ Free (part s 0) n ∧ Free (part s 1) n ∧ Mixed (part s 0) (part s 1) n := by
  constructor
  · intro h
    exact ⟨part_free h (by decide), part_free h (by decide), mixed_of_free h⟩
  rintro ⟨ev, od, mixEv, mixOd⟩ a d hd bound a0 a1 a2 a3
  let i := a/2
  let r := d/2
  have parityA : a = 2*i ∨ a = 2*i+1 := by dsimp [i]; omega
  have parityD : d = 2*r ∨ d = 2*r+1 := by dsimp [r]; omega
  rcases parityA with ha | ha <;> rcases parityD with hdiff | hdiff
  · apply ev i r (by omega) (by omega)
    all_goals unfold part
    · exact transfer a0 (by omega)
    · exact transfer a1 (by omega)
    · exact transfer a2 (by omega)
    · exact transfer a3 (by omega)
  · apply mixEv i r (by omega)
    all_goals unfold part
    · exact transfer a0 (by omega)
    · exact transfer a1 (by omega)
    · exact transfer a2 (by omega)
    · exact transfer a3 (by omega)
  · apply od i r (by omega) (by omega)
    all_goals unfold part
    · exact transfer a0 (by omega)
    · exact transfer a1 (by omega)
    · exact transfer a2 (by omega)
    · exact transfer a3 (by omega)
  · apply mixOd i r (by omega)
    all_goals unfold part
    · exact transfer a0 (by omega)
    · exact transfer a1 (by omega)
    · exact transfer a2 (by omega)
    · exact transfer a3 (by omega)

/-- On an interval starting at 2i and containing 2n positions, the two residue
counts add to the original count. -/
theorem count_split (s : Nat → Bool) (i n : Nat) :
    count s (2*i) (2*n) = count (part s 0) i n + count (part s 1) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change (if s (2*i) then 1 else 0) + ((if s (2*i+1) then 1 else 0) +
      count s (2*i+1+1) (2*n)) = ((if s (2*i) then 1 else 0) + count (part s 0) (i+1) n) +
      ((if s (2*i+1) then 1 else 0) + count (part s 1) (i+1) n)
    rw [show 2*i+1+1 = 2*(i+1) by omega, ih (i+1)]
    omega

theorem dense_residue_of_41 {s : Nat → Bool} (h : 41 ≤ count s 0 90) :
    21 ≤ count (part s 0) 0 45 ∨ 21 ≤ count (part s 1) 0 45 := by
  have eq := count_split s 0 45
  change count s 0 90 = count (part s 0) 0 45 + count (part s 1) 0 45 at eq
  omega

end Erdos142Interval90
