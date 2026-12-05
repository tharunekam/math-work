import Rice
import Carry
namespace W40RetimedGeometry
open W40PackedBoard W40SharedGeometry W40Joint

def geom (j : Nat) := rule ((reference j) % 65536)
theorem sound {h : W40Coloring.Coloring} (p : W40Coloring.Packet h) (no : ¬ W40Coloring.Outcome h)
    (units : W40Rules.UnitsHold h W40Rules.fixedUnits) (j : Nat) :
    modelsClause (fun i => W40Rules.atomValue h (W40GuardedRows.decode i)) (geom j) :=
  rule_ok p no units _

end W40RetimedGeometry
#print axioms W40RetimedGeometry.sound
