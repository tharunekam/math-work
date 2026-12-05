import GeometryAdapter
import RouteData
import Binding

namespace W40RouteGeometry39
open W40PackedBoard W40Coloring W40Rules W40Bridge

def cube : List Lit := [(0,false),(404,false),(506,false)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem rows : W40Grouped.formula true true 3 cube =
    W40ClosedRoute.sourceRows.map (fun p => W40BitRoute.denseClause p.2) := by
  apply W40Grouped_n00039.rows.trans
  decide +kernel

theorem of_unsat
    (closed : ∀ u, (∀ p ∈ W40ClosedRoute.sourceRows, W40BitRoute.models u p.2) → False)
    {h : Coloring} (packet : Packet h) (units : UnitsHold h (W40Cases.unitsFor true true))
    (path : ∀ l ∈ cube, denseValue h l.1 = l.2) : Outcome h := by
  apply W40Grouped.outcome_of_refuted (group := 3) packet units path
  rw [rows]
  exact W40BitRoute.refutes_dense _ closed

end W40RouteGeometry39
#print axioms W40RouteGeometry39.of_unsat
