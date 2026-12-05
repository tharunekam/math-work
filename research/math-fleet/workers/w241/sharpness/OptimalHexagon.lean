import Conclusion
import OutcomeCriterion

namespace W241Bounds

open W40Coloring OrderedRun

/-- Twelve is the smallest uniform endpoint difference for a six-point set
satisfying every four-point parity in the H2 instance. -/
theorem sharp_H2_hexagon_iff (bound : Nat) :
    (∀ h : Coloring, Extremal.Instance h → BoundedEvenSet h 6 bound) ↔ 12 ≤ bound :=
  sharp_H2_hexagon_iff_of_outcome bounded_outcome_for_H2 bound

#print axioms sharp_H2_hexagon_iff

end W241Bounds
