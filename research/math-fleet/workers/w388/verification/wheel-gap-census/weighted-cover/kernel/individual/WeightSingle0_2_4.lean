prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_2_4_weights : WheelWeightedCover.Points := [(1,2),(5,1),(8,3),(10,3),(13,3),(14,3),(16,2),(19,3),(20,3),(23,3),(26,4),(28,4),(29,4),(31,4),(34,5),(35,5),(38,4),(40,6),(41,6),(43,5),(44,5),(49,6),(50,6),(55,5),(56,5),(58,6),(59,6),(61,5),(64,5),(65,5),(68,4),(70,4),(71,4),(73,4),(76,3),(79,4),(80,3),(83,2),(85,3),(86,3),(89,3),(91,3),(94,1)]
private def case_0_2_4_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,4)]
private def case_0_2_4_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,12),(29,10),(31,10),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,7),(73,6)]
private theorem case_0_2_4_small : WheelWeightedCover.mass case_0_2_4_weights < 256 := by decide
private theorem case_0_2_4_cap11 : WheelWeightedCover.commonBound
    case_0_2_4_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 11 18 256
    19413926326129835308487178 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap13 : WheelWeightedCover.commonBound
    case_0_2_4_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 13 16 256
    716781837357304912457342193423 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap17 : WheelWeightedCover.commonBound
    case_0_2_4_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 17 13 256
    2732955229712455062995103024810142665228 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap19 : WheelWeightedCover.commonBound
    case_0_2_4_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 19 12 256
    134243786397252334179250523574847156268043018 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap23 : WheelWeightedCover.commonBound
    case_0_2_4_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 23 12 256
    672353643660640658948148138875026290364618733680657923 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap29 : WheelWeightedCover.commonBound
    case_0_2_4_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 29 10 256
    189565830602606848171318224792884093185001676422390135521683207292938 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap31 : WheelWeightedCover.commonBound
    case_0_2_4_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 31 10 256
    8882818097250341729317866481192969377324944619181925981943563303944258308 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap37 : WheelWeightedCover.commonBound
    case_0_2_4_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 37 9 256
    1999074705628235434414379173458708621879576849742051909693884632085100965844402374379008 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap41 : WheelWeightedCover.commonBound
    case_0_2_4_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 41 9 256
    12841214054223208767971831106076966034339819610415395147674530963161430821529503977391829788460038 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap43 : WheelWeightedCover.commonBound
    case_0_2_4_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 43 8 256
    423250103272554420422029949000643559798355920841260530044348392417636422894035652644188483640012834568 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap47 : WheelWeightedCover.commonBound
    case_0_2_4_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 47 8 256
    73571558536912939683834636082558869275486377747617275507735406440128499268181120049226354179067100218655233 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap53 : WheelWeightedCover.commonBound
    case_0_2_4_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 53 8 256
    15554020750039159507161315318185196225194820134202363321955399204531015520694394497739737583946818880980770094398367400448 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap59 : WheelWeightedCover.commonBound
    case_0_2_4_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 59 7 256
    285808264202311671022821758853048813322822539590791942161451264895913347974668950718009592588270999736007235027899944547119055337575604879878 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap61 : WheelWeightedCover.commonBound
    case_0_2_4_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 61 7 256
    73451789912233379594029006832130384104305591508301053290420999866518736324613566326369439253295676096304158559930166959214727741145661881451013 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap67 : WheelWeightedCover.commonBound
    case_0_2_4_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 67 6 256
    17229033193972148869147004412242550756953070081203535418577447829335478107964820566835887705549892968183902646620998117401004655898918777575197407517838673408 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap71 : WheelWeightedCover.commonBound
    case_0_2_4_weights (71,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 71 7 256
    15096080043689675053814990372393816090351101560915171841717643495086391823482061266631432056160599477083204156731388088712783004387707644856782376295322146568012791284228 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap73 : WheelWeightedCover.commonBound
    case_0_2_4_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 73 6 256
    3879633603060948019749166881304381160389278431267350170498952894946605534113042485802825198638083177439546820188233540746518967725454696849253600251908053371930788486971908 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_checked : WheelWeightedCover.valid
    case_0_2_4_weights case_0_2_4_fixed case_0_2_4_bounds := by
  have caps : case_0_2_4_bounds.all (WheelWeightedCover.commonBound case_0_2_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_4 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_4_weights case_0_2_4_fixed case_0_2_4_bounds a case_0_2_4_checked
  intro z membership
  simp only [case_0_2_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_4

end WheelWeighted73
