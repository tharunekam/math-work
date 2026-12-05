prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_1_4_weights : WheelWeightedCover.Points := [(2,3),(5,2),(7,2),(8,3),(10,3),(13,3),(14,4),(17,2),(19,3),(20,4),(22,4),(23,3),(28,5),(29,4),(34,4),(35,4),(37,5),(38,6),(40,5),(43,5),(44,6),(47,5),(49,5),(50,6),(52,6),(55,5),(58,5),(59,4),(62,4),(64,5),(65,4),(68,4),(70,5),(73,3),(77,3),(79,3),(80,3),(82,4),(83,2),(85,2),(89,2),(92,3),(94,3)]
private def case_0_1_4_fixed : List (Nat × Nat) := [(3,0),(5,1),(7,4)]
private def case_0_1_4_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,11),(29,9),(31,9),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_0_1_4_small : WheelWeightedCover.mass case_0_1_4_weights < 256 := by decide
private theorem case_0_1_4_cap11 : WheelWeightedCover.commonBound
    case_0_1_4_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 11 18 256
    14549870690260416099059986 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap13 : WheelWeightedCover.commonBound
    case_0_1_4_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 13 16 256
    1113235752271172415171920072461 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap17 : WheelWeightedCover.commonBound
    case_0_1_4_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 17 13 256
    2051061369288074347419796564698714540556 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap19 : WheelWeightedCover.commonBound
    case_0_1_4_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 19 12 256
    179019155782474770227354484720333367634824201 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap23 : WheelWeightedCover.commonBound
    case_0_1_4_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 23 11 256
    768508753540946293481595308594513049551344536958405126 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap29 : WheelWeightedCover.commonBound
    case_0_1_4_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 29 9 256
    135012418038992813518982348932156134247627968718572310109484344476681 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap31 : WheelWeightedCover.commonBound
    case_0_1_4_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 31 9 256
    5328391556428392788052539401057353176118567058945835279873877444307452676 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap37 : WheelWeightedCover.commonBound
    case_0_1_4_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 37 9 256
    1499770887215387372775772391437185019947316353705456544972286082331006294963920664987141 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap41 : WheelWeightedCover.commonBound
    case_0_1_4_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 41 9 256
    10705260248935854086873580006264787988815959929504143062024853751779741401753973433620093681009156 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap43 : WheelWeightedCover.commonBound
    case_0_1_4_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 43 8 256
    279983078252849880464259645760086202074334330732403557936440364289712894642740729140277759451198588421 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap47 : WheelWeightedCover.commonBound
    case_0_1_4_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 47 8 256
    7100851174663408593067265889016147294428883478581306462938080728597326418526912153748839564523369517139099656 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap53 : WheelWeightedCover.commonBound
    case_0_1_4_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 53 8 256
    1015397511996427871315359718056933635106932078671177754391550187148272336611104661744531832921006202924290865736272678065012736 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap59 : WheelWeightedCover.commonBound
    case_0_1_4_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 59 7 256
    238170527373254315191286502838093263989306179135138628524338422667228958469745870495216691711509057625928750327470526233495272131813236211716 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap61 : WheelWeightedCover.commonBound
    case_0_1_4_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 61 7 256
    49015491626060632930528743218356316791311152158275312860692837910138338595221364612132914532447630147320864067804576206307595586840809663824896 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap67 : WheelWeightedCover.commonBound
    case_0_1_4_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 67 6 256
    13796635178258633404988765287084170400819273839866875607595900371725397903816950148954889736804042722811475144904282874568091900435550922127788738647890789376 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap71 : WheelWeightedCover.commonBound
    case_0_1_4_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 71 6 256
    18870042468507784008040831437917926742142864400975478473852513135521034438416600038513410910920377246655716052131508700922975145477018283773140556973980890028043602886656 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap73 : WheelWeightedCover.commonBound
    case_0_1_4_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 73 6 256
    18870042468507784008040831437917926742142864400975478473852513135521034438416600038513410910920377246655716052131435141137030665183319711922410682833115127621390214299651 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_checked : WheelWeightedCover.valid
    case_0_1_4_weights case_0_1_4_fixed case_0_1_4_bounds := by
  have caps : case_0_1_4_bounds.all (WheelWeightedCover.commonBound case_0_1_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_1_4 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_1_4_weights case_0_1_4_fixed case_0_1_4_bounds a case_0_1_4_checked
  intro z membership
  simp only [case_0_1_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_1_4

end WheelWeighted73
