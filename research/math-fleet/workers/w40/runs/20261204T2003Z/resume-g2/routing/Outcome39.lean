import Geometry39
import ClosedCase

namespace W40RouteGeometry39
open W40PackedBoard W40Coloring W40Rules W40Bridge

theorem outcome {h : Coloring} (packet : Packet h)
    (units : UnitsHold h (W40Cases.unitsFor true true))
    (path : ∀ l ∈ cube, denseValue h l.1 = l.2) : Outcome h :=
  of_unsat W40ClosedRoute.unsat packet units path

end W40RouteGeometry39
#print axioms W40RouteGeometry39.outcome
