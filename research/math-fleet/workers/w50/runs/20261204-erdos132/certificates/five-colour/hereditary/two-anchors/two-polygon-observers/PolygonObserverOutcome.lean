import PolygonObserverSoundness
import Mathlib.Tactic.FinCases
import SquareObserver0
import SquareObserver1
import SquareObserver2
import SquareObserver3
import SquareObserver4
import SquareObserver5
import HexagonObserver0
import HexagonObserver1
import HexagonObserver2
import HexagonObserver3
import HexagonObserver4
import HexagonObserver5
import HexagonObserver6
import HexagonObserver7
import HexagonObserver8

namespace Erdos132.PolygonObserverIdentity

/-- Each old-label triple plus the exact spoke membership equations forces
either the center or a point on the unit circle. -/
theorem square_identity (i j k : Fin 6) (t : ℝ)
    (roots : ∀p∈(problem false i.val j.val k.val).2,value t p=0) :
    value t (problem false i.val j.val k.val).1=0 := by
  fin_cases i
  · exact sound t _ _ _ (SquareObserver0.all_valid j k) roots
  · exact sound t _ _ _ (SquareObserver1.all_valid j k) roots
  · exact sound t _ _ _ (SquareObserver2.all_valid j k) roots
  · exact sound t _ _ _ (SquareObserver3.all_valid j k) roots
  · exact sound t _ _ _ (SquareObserver4.all_valid j k) roots
  · exact sound t _ _ _ (SquareObserver5.all_valid j k) roots

/-- Each old-label triple plus the exact spoke membership equations forces
either the center or a point on the unit circle. -/
theorem hexagon_identity (i j k : Fin 9) (t : ℝ)
    (roots : ∀p∈(problem true i.val j.val k.val).2,value t p=0) :
    value t (problem true i.val j.val k.val).1=0 := by
  fin_cases i
  · exact sound t _ _ _ (HexagonObserver0.all_valid j k) roots
  · exact sound t _ _ _ (HexagonObserver1.all_valid j k) roots
  · exact sound t _ _ _ (HexagonObserver2.all_valid j k) roots
  · exact sound t _ _ _ (HexagonObserver3.all_valid j k) roots
  · exact sound t _ _ _ (HexagonObserver4.all_valid j k) roots
  · exact sound t _ _ _ (HexagonObserver5.all_valid j k) roots
  · exact sound t _ _ _ (HexagonObserver6.all_valid j k) roots
  · exact sound t _ _ _ (HexagonObserver7.all_valid j k) roots
  · exact sound t _ _ _ (HexagonObserver8.all_valid j k) roots

end Erdos132.PolygonObserverIdentity
#print axioms Erdos132.PolygonObserverIdentity.square_identity
#print axioms Erdos132.PolygonObserverIdentity.hexagon_identity
