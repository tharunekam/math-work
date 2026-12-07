import Mathlib

namespace W9061584.Search

/-- A bounded certificate for each position in a half-open interval. -/
def checkedSpan (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → f i = true

theorem joinSpans {f : ℕ → Bool} {lo mid hi : ℕ}
    (left : checkedSpan f lo mid) (right : checkedSpan f mid hi) :
    checkedSpan f lo hi := by
  intro i hlow hhigh
  by_cases below : i < mid
  · exact left i hlow below
  · exact right i (by omega) hhigh

theorem singletonSpan {f : ℕ → Bool} {i : ℕ} (h : f i = true) :
    checkedSpan f i (i+1) := by
  intro k hl hh
  have eq : k=i := by omega
  simpa only [eq] using h

end W9061584.Search
