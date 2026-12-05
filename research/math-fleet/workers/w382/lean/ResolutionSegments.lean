import ResolutionWindows

namespace Erdos142Interval90.Resolution

/-- The clause table is shared by every segment. Each segment can use a separate
parent array, so a join needs only the checked interval endpoints. -/
def Segment (table : Nat → Clause) (first stop : Nat) : Prop :=
  ∀ {v : Valuation}, (∀ i < first, Sat v (table i)) → ∀ i < stop, Sat v (table i)

theorem segment_of_window {table : Nat → Clause} {first stop : Nat}
    (parents : Nat → List Nat) (checks : Window (checkedAt table parents) first stop) :
    Segment table first stop := by
  intro v prior
  exact append_checked prior checks

theorem combine_segments {table : Nat → Clause} {first middle last : Nat}
    (left : Segment table first middle) (right : Segment table middle last) :
    Segment table first last := by
  intro v prior
  exact right (left prior)

theorem refute_by_segments {table : Nat → Clause} {first stop node : Nat}
    (all : Segment table first stop) (inside : node < stop) (empty : table node = (0,0))
    {v : Valuation} (prior : ∀ i < first, Sat v (table i)) : False := by
  have last := all prior node inside
  rw [empty] at last
  exact empty_unsat v last

#print axioms segment_of_window
#print axioms combine_segments
#print axioms refute_by_segments
end Erdos142Interval90.Resolution
