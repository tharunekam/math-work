import IntegralReference

namespace Erdos132.IntegralReference

open Erdos132.IntegralAnchor (Datum scale)
open Erdos132.IntegralProjection (Model)

/-- Lower-threshold anchors may use a different common coordinate denominator.
The two catalogues are tied by exact cross-multiplication, including any
decrease of the common denominator. -/
def aligned (oldDen newDen : Int) (prior newer : Datum) (pins : Pins) : Bool :=
  decide (0<oldDen ∧ 0<newDen) && pins.correct newer &&
  prior.trace==newer.trace && prior.constant==newer.constant && prior.word==newer.word &&
  prior.lengths.length==newer.lengths.length &&
  (List.range newer.lengths.length).all fun i =>
    scale (oldDen:Int) (newer.lengths.getD i default)==scale (newDen:Int) (prior.lengths.getD i default)

def refit (m : Model) (newer : Datum) : Model := {m with lengths:=newer.lengths}

end Erdos132.IntegralReference
