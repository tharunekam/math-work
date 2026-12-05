prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_0_3_weights : WheelWeightedCover.Points := [(1,2),(2,6),(4,4),(8,6),(11,3),(13,5),(14,7),(16,6),(19,4),(22,7),(23,2),(26,8),(28,8),(29,6),(32,9),(34,8),(37,7),(41,8),(43,8),(44,9),(46,9),(47,8),(49,8),(53,7),(56,8),(58,9),(61,6),(62,8),(64,8),(67,5),(68,7),(71,5),(74,6),(76,7),(77,5),(79,3),(82,6),(83,2),(86,4),(88,6),(89,2),(91,3),(92,5)]
private def case_0_0_3_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,3)]
private def case_0_0_3_bounds : List (Nat × Nat) := [(11,30),(13,27),(17,22),(19,18),(23,17),(29,15),(31,14),(37,13),(41,14),(43,13),(47,14),(53,12),(59,12),(61,11),(67,9),(71,9),(73,9)]
private theorem case_0_0_3_small : WheelWeightedCover.mass case_0_0_3_weights < 512 := by decide
private theorem case_0_0_3_cap11 : WheelWeightedCover.commonBound
    case_0_0_3_weights (11,30) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 11 30 512
    29756613590206391532022937118 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap13 : WheelWeightedCover.commonBound
    case_0_0_3_weights (13,27) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 13 27 512
    4230813634884704647658272746909712 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap17 : WheelWeightedCover.commonBound
    case_0_0_3_weights (17,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 17 22 512
    246136873311986299966862229391204756322782223 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap19 : WheelWeightedCover.commonBound
    case_0_0_3_weights (19,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 19 18 512
    87758852222335325904501834833994305441214955528203 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap23 : WheelWeightedCover.commonBound
    case_0_0_3_weights (23,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 23 17 512
    6840486971118179643004003847011356428447092991503156332205072 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap29 : WheelWeightedCover.commonBound
    case_0_0_3_weights (29,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 29 15 512
    86957366105225321113753678210523825944937737566774428302222973326204044578831 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap31 : WheelWeightedCover.commonBound
    case_0_0_3_weights (31,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 31 14 512
    20901919664320511003128293092240398316342082628587038155954839674860385883211175432 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap37 : WheelWeightedCover.commonBound
    case_0_0_3_weights (37,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 37 13 512
    1694818415028269212685976585532019112670016607994683446664924726962022406969231824018061132813 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap41 : WheelWeightedCover.commonBound
    case_0_0_3_weights (41,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 41 14 512
    26999594293976031647743983024028136300386759017520593231258572026283294177579341914523341170323609880590 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap43 : WheelWeightedCover.commonBound
    case_0_0_3_weights (43,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 43 13 512
    9624355026313149018411404507469003639009545196978279543554449032308201609962350858834302920508473703702172014092 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap47 : WheelWeightedCover.commonBound
    case_0_0_3_weights (47,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 47 14 512
    381183337214062207186555837814309686937844551945287788990505376250758668212003561723597310561796324338718036810621582755496968 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap53 : WheelWeightedCover.commonBound
    case_0_0_3_weights (53,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 53 12 512
    45427593941101006270739094748899388079604985496751471040837680050504647069477034500640472561733759165636851790234918261992770766373895 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap59 : WheelWeightedCover.commonBound
    case_0_0_3_weights (59,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 59 12 512
    123566776876351517105815147992542671842123658892373646842293142022446162902369675337225876061132747882754587477224830772070140079319603411476003105877756216320 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap61 : WheelWeightedCover.commonBound
    case_0_0_3_weights (61,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 61 11 512
    123566776876351517105815147992542671842123658892373646842293142022444888267773304204637566040734394820231437847467581262034356377767924329089178548952330933254 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap67 : WheelWeightedCover.commonBound
    case_0_0_3_weights (67,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 67 9 512
    1978650770766216580602860958013036039123049635552975032255810411037842029644573782363372233750409652147469663136748831873526922874642249969972169841213679106733999748344713733 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap71 : WheelWeightedCover.commonBound
    case_0_0_3_weights (71,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 71 9 512
    119140891015689720595574471162903479925882392259267897908228288282333833932325260729072962571732616375353147372531137652226274058789605988093973331612009636100964773499998444423573144581 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_cap73 : WheelWeightedCover.commonBound
    case_0_0_3_weights (73,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_3_weights 73 9 512
    11406101663196379062292649609825199475136551194003792085715879202976476200355527398590042757366391071179222149287133390807859414029712649857466541708315340233151150624105048810080193304946282496 (by decide) case_0_0_3_small (by decide) (by decide)
private theorem case_0_0_3_checked : WheelWeightedCover.valid
    case_0_0_3_weights case_0_0_3_fixed case_0_0_3_bounds := by
  have caps : case_0_0_3_bounds.all (WheelWeightedCover.commonBound case_0_0_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_3 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_3_weights case_0_0_3_fixed case_0_0_3_bounds a case_0_0_3_checked
  intro z membership
  simp only [case_0_0_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_0_3

end WheelWeighted73
