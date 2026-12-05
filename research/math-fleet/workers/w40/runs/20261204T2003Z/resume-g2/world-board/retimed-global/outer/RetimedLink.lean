import RetimedGate
import RetimedFinite
namespace W40RetimedLink
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
theorem sufficient (closed : W40Joint.Passed) : W40BoundPairs.Passed := by
  intro i hi h p q
  exact W40Joint.geometric hi closed p q
theorem cover (passed : W40FullPairs.Passed) (h : W40Coloring.Coloring) : W40Reflection.Target h :=
  W40BoundCover.cover (sufficient passed) h
end W40RetimedLink
#print axioms W40RetimedLink.cover
