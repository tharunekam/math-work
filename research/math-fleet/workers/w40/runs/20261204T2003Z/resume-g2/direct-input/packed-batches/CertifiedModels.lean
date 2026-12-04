import Complete
import Model

theorem W40PackedValidate.certifiedModels (a b : Bool) (h : W40Coloring.Coloring)
    (hp : W40Coloring.Packet h) (hn : ¬ W40Coloring.Outcome h)
    (hu : W40Rules.UnitsHold h (W40Cases.unitsFor a b)) :
    W40Range.Models (W40PackedValidate.rows a b) (W40PackedDirect.valuation h) :=
  W40PackedValidate.rows_sound W40PackedValidate.full a b h hp hn hu

#print axioms W40PackedValidate.certifiedModels
