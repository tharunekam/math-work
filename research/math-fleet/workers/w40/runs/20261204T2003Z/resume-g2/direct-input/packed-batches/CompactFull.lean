import CompactModel

set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem W40CompactValidate.certified : W40CompactValidate.range W40CompactData.count 0 = true := by
  change W40CompactValidate.range 14536 0 = true
  iterate 9 (all_goals apply W40CompactValidate.halves)
  all_goals as_aux_lemma => decide +kernel

theorem W40CompactValidate.models (a b : Bool) (h : W40Coloring.Coloring)
    (hp : W40Coloring.Packet h) (hn : ¬ W40Coloring.Outcome h)
    (hu : W40Rules.UnitsHold h (W40Cases.unitsFor a b)) :
    W40Range.Models (W40CompactValidate.rows a b) (W40PackedDirect.valuation h) :=
  W40CompactValidate.rows_sound W40CompactValidate.certified a b h hp hn hu

#print axioms W40CompactValidate.certified
#print axioms W40CompactValidate.models
