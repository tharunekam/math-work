import Window33At12
import Orientation

namespace Erdos142Interval90.Window33
open FourTermInterval Erdos142Interval90.Orientation

/-- A 21-point half adjacent to a sparse outer end cannot occur on a board of size 41. -/
theorem sparse_ends {s : Nat → Bool} (free : Free s 90)
    (ends : (count s 0 45 = 21 ∧ count s 0 12 ≤ 2) ∨
            (count s 45 45 = 21 ∧ count s 78 12 ≤ 2)) : count s 0 90 ≤ 40 := by
  rcases ends with h | h
  · exact sparseFront free h.1 h.2
  · have size : count (reflect 90 s) 0 45 = count s 45 45 :=
      count_reflect s 90 0 45 (by decide)
    have edge : count (reflect 90 s) 0 12 = count s 78 12 :=
      count_reflect s 90 0 12 (by decide)
    have all : count (reflect 90 s) 0 90 = count s 0 90 :=
      count_reflect s 90 0 90 (by decide)
    rw [← all]
    exact sparseFront (free_reflect free) (size.trans h.1) (edge ▸ h.2)

#print axioms sparse_ends
end Erdos142Interval90.Window33
