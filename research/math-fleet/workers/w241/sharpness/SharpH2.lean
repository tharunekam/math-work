import Conclusion
import OrderedRun

namespace W241Bounds

open W40Coloring OrderedRun

/-- In the seven-sign H2 branch, joined ordered monochromatic sequences of
lengths (4,4) or (5,3) have endpoint difference at most 11 or 12, respectively. -/
theorem sharp_joined_chains (h : Coloring) (hp : Packet h)
    (noTrue : ∀ xs : List Point, xs.length = 5 → ¬ OrderedMonochromatic h true xs)
    (noFalse : ∀ xs : List Point, xs.length = 6 → ¬ OrderedMonochromatic h false xs)
    (a : h 6 7 8 = true) (b : h 7 8 9 = false)
    (c : h 6 7 9 = true) (d : h 6 8 9 = true) (e : h 3 4 5 = false)
    (f : h 10 11 12 = true) (g : h 7 9 10 = false) :
    Joined h 4 4 11 ∨ Joined h 5 3 12 := by
  apply joined_of_outcome hp noTrue noFalse
  apply bounded_outcome_for_H2 h hp
  intro unit hu
  simp only [h2Units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g

#print axioms sharp_joined_chains

end W241Bounds
