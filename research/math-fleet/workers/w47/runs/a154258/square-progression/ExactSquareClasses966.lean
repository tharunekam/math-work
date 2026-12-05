module
public import CoreExact966
public import LeastSquareObstruction
@[expose] public section
namespace A154258.SquareProgression

theorem exactly_five {r : Nat} (hr : r<966) : (¬ SquareRepresented 966 r) ↔ Exceptional966 r := by
  simpa only [represented_iff] using exactly_five_core hr

end A154258.SquareProgression
#print axioms A154258.SquareProgression.exactly_five
