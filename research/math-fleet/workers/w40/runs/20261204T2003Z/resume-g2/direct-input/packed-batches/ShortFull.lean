import Join
import Model

set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem W40PackedValidate.certified : W40PackedValidate.range W40Data.count 0 = true := by
  change W40PackedValidate.range 14536 0 = true
  iterate 9 (all_goals apply W40PackedValidate.halves)
  all_goals as_aux_lemma => decide +kernel

theorem W40PackedValidate.models (a b : Bool) (h : W40Coloring.Coloring)
    (hp : W40Coloring.Packet h) (hn : ¬ W40Coloring.Outcome h)
    (hu : W40Rules.UnitsHold h (W40Cases.unitsFor a b)) :
    W40Range.Models (W40PackedValidate.rows a b) (W40PackedDirect.valuation h) :=
  W40PackedValidate.rows_sound W40PackedValidate.certified a b h hp hn hu

#print axioms W40PackedValidate.certified
#print axioms W40PackedValidate.models
