prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_4_4_weights : WheelWeightedCover.Points := [(2,1),(3,3),(5,2),(6,2),(8,2),(12,2),(15,3),(17,3),(20,2),(21,4),(23,2),(26,3),(27,4),(30,4),(33,5),(35,4),(36,5),(38,3),(41,5),(42,5),(45,5),(47,5),(48,5),(50,5),(51,4),(56,4),(57,5),(62,4),(63,5),(65,4),(66,3),(68,3),(71,3),(72,3),(75,3),(77,3),(78,3),(80,2),(83,3),(86,2),(87,3),(90,2),(92,2),(93,2)]
private def case_1_4_4_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,4)]
private def case_1_4_4_bounds : List (Nat × Nat) := [(11,16),(13,14),(17,10),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,7),(47,8),(53,7),(59,7),(61,6),(67,5),(71,6),(73,5)]
private theorem case_1_4_4_small : WheelWeightedCover.mass case_1_4_4_weights < 256 := by decide
private theorem case_1_4_4_cap11 : WheelWeightedCover.commonBound
    case_1_4_4_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 11 16 256
    13355148142440337197961227 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap13 : WheelWeightedCover.commonBound
    case_1_4_4_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 13 14 256
    1112306107168317650931968444682 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap17 : WheelWeightedCover.commonBound
    case_1_4_4_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 17 10 256
    3414833635100709442502022086152675722762 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap19 : WheelWeightedCover.commonBound
    case_1_4_4_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 19 11 256
    156978388970606120721743310536081997400900872 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap23 : WheelWeightedCover.commonBound
    case_1_4_4_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 23 10 256
    768499996016266741558758136232653847794465864891827972 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap29 : WheelWeightedCover.commonBound
    case_1_4_4_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 29 9 256
    189563363952684677655543490386495877045857539327840026554539456922627 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap31 : WheelWeightedCover.commonBound
    case_1_4_4_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 31 8 256
    10601136733115077237206302036002675044225989371952105084382253968838231302 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap37 : WheelWeightedCover.commonBound
    case_1_4_4_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 37 8 256
    2500237778160832335048139740043272548793983329580916088558353342571530699801799562429952 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap41 : WheelWeightedCover.commonBound
    case_1_4_4_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 41 8 256
    16785562375621208780513521836017338093908500628312168470807209875061852140888907839275152771077 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap43 : WheelWeightedCover.commonBound
    case_1_4_4_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 43 7 256
    702660703395685200033789175279987508407272805942752169707085764309686227251326866118649541680343417602 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap47 : WheelWeightedCover.commonBound
    case_1_4_4_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 47 8 256
    1218893672834111915047205942359672119766116341409007291989587319731804482643037572478928918739346236974758429957 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap53 : WheelWeightedCover.commonBound
    case_1_4_4_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 53 7 256
    2657135322331042096965283089251360216753678059096038785823780562812184970096197361486230023628014654070757704846718655332352 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap59 : WheelWeightedCover.commonBound
    case_1_4_4_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 59 7 256
    933260921995561904600654100370294787393160469821007953622587342810492178122013129044863247101954221376203210494083333761507928108618022912 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap61 : WheelWeightedCover.commonBound
    case_1_4_4_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 61 6 256
    933260921995561904600654100370294787393160469821007953607351188124481360899255131497051997897071916251437285520940050990028425465925338112 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap67 : WheelWeightedCover.commonBound
    case_1_4_4_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 67 5 256
    2649812159500011633649332037925886514185434645341210377769605411749572966459839748550076714063353593925435268563664931812248398154576544731790047770082822652672 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap71 : WheelWeightedCover.commonBound
    case_1_4_4_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 71 6 256
    172760939522618241111558328027179629267110554777438939921446783593706312670751594059999712423103472267324922199999093575267635221537247955573033362344979547239285507 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap73 : WheelWeightedCover.commonBound
    case_1_4_4_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 73 5 256
    744889607734337485462647318088698888640797872068025900768621034638727098270019084500102942568665289325368334257396966850743905178740569425480540328547351912317930363544666112 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_checked : WheelWeightedCover.valid
    case_1_4_4_weights case_1_4_4_fixed case_1_4_4_bounds := by
  have caps : case_1_4_4_bounds.all (WheelWeightedCover.commonBound case_1_4_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_4 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_4_weights case_1_4_4_fixed case_1_4_4_bounds a case_1_4_4_checked
  intro z membership
  simp only [case_1_4_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_4

end WheelWeighted73
