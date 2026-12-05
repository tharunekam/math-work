import GeometryAdapter
import RouteData

namespace W40RouteGeometry39
open W40PackedBoard W40Coloring W40Rules W40Bridge

def cube : List Lit := [(0,false),(404,false),(506,false)]

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
private abbrev lhs := W40Grouped.formula true true 3 cube
private abbrev rhs := W40ClosedRoute.sourceRows.map (fun p => W40BitRoute.denseClause p.2)

private theorem chk0 : (lhs.drop 0).take 24 = (rhs.drop 0).take 24 := by decide +kernel
private theorem chk24 : (lhs.drop 24).take 24 = (rhs.drop 24).take 24 := by decide +kernel
private theorem chk48 : (lhs.drop 48).take 24 = (rhs.drop 48).take 24 := by decide +kernel
private theorem chk72 : (lhs.drop 72).take 24 = (rhs.drop 72).take 24 := by decide +kernel
private theorem chk96 : (lhs.drop 96).take 24 = (rhs.drop 96).take 24 := by decide +kernel
private theorem chk120 : (lhs.drop 120).take 24 = (rhs.drop 120).take 24 := by decide +kernel
private theorem chk144 : (lhs.drop 144).take 24 = (rhs.drop 144).take 24 := by decide +kernel
private theorem chk168 : (lhs.drop 168).take 24 = (rhs.drop 168).take 24 := by decide +kernel
private theorem chk192 : (lhs.drop 192).take 24 = (rhs.drop 192).take 24 := by decide +kernel
private theorem chk216 : (lhs.drop 216).take 24 = (rhs.drop 216).take 24 := by decide +kernel
private theorem chk240 : (lhs.drop 240).take 24 = (rhs.drop 240).take 24 := by decide +kernel
private theorem chk264 : (lhs.drop 264).take 24 = (rhs.drop 264).take 24 := by decide +kernel
private theorem chk288 : (lhs.drop 288).take 24 = (rhs.drop 288).take 24 := by decide +kernel
private theorem chk312 : (lhs.drop 312).take 24 = (rhs.drop 312).take 24 := by decide +kernel
private theorem chk336 : (lhs.drop 336).take 24 = (rhs.drop 336).take 24 := by decide +kernel
private theorem chk360 : (lhs.drop 360).take 24 = (rhs.drop 360).take 24 := by decide +kernel
private theorem chk384 : (lhs.drop 384).take 24 = (rhs.drop 384).take 24 := by decide +kernel
private theorem chk408 : (lhs.drop 408).take 24 = (rhs.drop 408).take 24 := by decide +kernel
private theorem chk432 : (lhs.drop 432).take 24 = (rhs.drop 432).take 24 := by decide +kernel
private theorem chk456 : (lhs.drop 456).take 24 = (rhs.drop 456).take 24 := by decide +kernel
private theorem chk480 : (lhs.drop 480).take 24 = (rhs.drop 480).take 24 := by decide +kernel
private theorem chk504 : (lhs.drop 504).take 24 = (rhs.drop 504).take 24 := by decide +kernel
private theorem chk528 : (lhs.drop 528).take 24 = (rhs.drop 528).take 24 := by decide +kernel
private theorem chk552 : (lhs.drop 552).take 24 = (rhs.drop 552).take 24 := by decide +kernel
private theorem chk576 : (lhs.drop 576).take 24 = (rhs.drop 576).take 24 := by decide +kernel

theorem rows : lhs = rhs := by
  change lhs.drop 0 = rhs.drop 0
  apply W40Grouped.eq_drop_of_chunk lhs rhs 0 24 chk0
  apply W40Grouped.eq_drop_of_chunk lhs rhs 24 24 chk24
  apply W40Grouped.eq_drop_of_chunk lhs rhs 48 24 chk48
  apply W40Grouped.eq_drop_of_chunk lhs rhs 72 24 chk72
  apply W40Grouped.eq_drop_of_chunk lhs rhs 96 24 chk96
  apply W40Grouped.eq_drop_of_chunk lhs rhs 120 24 chk120
  apply W40Grouped.eq_drop_of_chunk lhs rhs 144 24 chk144
  apply W40Grouped.eq_drop_of_chunk lhs rhs 168 24 chk168
  apply W40Grouped.eq_drop_of_chunk lhs rhs 192 24 chk192
  apply W40Grouped.eq_drop_of_chunk lhs rhs 216 24 chk216
  apply W40Grouped.eq_drop_of_chunk lhs rhs 240 24 chk240
  apply W40Grouped.eq_drop_of_chunk lhs rhs 264 24 chk264
  apply W40Grouped.eq_drop_of_chunk lhs rhs 288 24 chk288
  apply W40Grouped.eq_drop_of_chunk lhs rhs 312 24 chk312
  apply W40Grouped.eq_drop_of_chunk lhs rhs 336 24 chk336
  apply W40Grouped.eq_drop_of_chunk lhs rhs 360 24 chk360
  apply W40Grouped.eq_drop_of_chunk lhs rhs 384 24 chk384
  apply W40Grouped.eq_drop_of_chunk lhs rhs 408 24 chk408
  apply W40Grouped.eq_drop_of_chunk lhs rhs 432 24 chk432
  apply W40Grouped.eq_drop_of_chunk lhs rhs 456 24 chk456
  apply W40Grouped.eq_drop_of_chunk lhs rhs 480 24 chk480
  apply W40Grouped.eq_drop_of_chunk lhs rhs 504 24 chk504
  apply W40Grouped.eq_drop_of_chunk lhs rhs 528 24 chk528
  apply W40Grouped.eq_drop_of_chunk lhs rhs 552 24 chk552
  apply W40Grouped.eq_drop_of_chunk lhs rhs 576 24 chk576
  decide +kernel

theorem of_unsat
    (closed : ∀ u, (∀ p ∈ W40ClosedRoute.sourceRows, W40BitRoute.models u p.2) → False)
    {h : Coloring} (packet : Packet h) (units : UnitsHold h (W40Cases.unitsFor true true))
    (path : ∀ l ∈ cube, denseValue h l.1 = l.2) : Outcome h := by
  apply W40Grouped.outcome_of_refuted (group := 3) packet units path
  change ∀ v, ¬ ∀ c ∈ lhs, W40PackedBoard.modelsClause v c
  rw [rows]
  exact W40BitRoute.refutes_dense _ closed

end W40RouteGeometry39
#print axioms W40RouteGeometry39.of_unsat
