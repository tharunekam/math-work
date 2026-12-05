import ResolutionPages

namespace Erdos142Interval90.Resolution

/-- A checked half-open interval of entries in a table. -/
def Window (p : Nat → Bool) (start stop : Nat) : Prop :=
  ∀ i, start ≤ i → i < stop → p i = true

theorem window_of_all (p : Nat → Bool) (start length : Nat)
    (h : (List.range length).all (fun j => p (start + j)) = true) :
    Window p start (start + length) := by
  intro i low high
  have ok := List.all_eq_true.mp h (i-start) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le low] using ok

theorem join_windows {p : Nat → Bool} {a b c : Nat}
    (left : Window p a b) (right : Window p b c) : Window p a c := by
  intro i low high
  by_cases h : i < b
  · exact left i low h
  · exact right i (by omega) high

#print axioms window_of_all
#print axioms join_windows
end Erdos142Interval90.Resolution
