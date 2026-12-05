import Conclusion
import SharpShapes

namespace W241Bounds

open W40Coloring OrderedRun

/-- The (4,4) and (5,3) alternatives have independently sharp endpoint bounds. -/
theorem sharp_H2_shapes_iff (u v : Nat) :
    (∀ h : Coloring, Extremal.Instance h → Joined h 4 4 u ∨ Joined h 5 3 v) ↔
      11 ≤ u ∧ 12 ≤ v :=
  sharp_H2_shapes_iff_of_outcome bounded_outcome_for_H2 u v

#print axioms sharp_H2_shapes_iff

end W241Bounds
