prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_2_8_weights : WheelWeightedCover.Points := [(3,2),(5,2),(6,2),(11,2),(14,2),(15,3),(18,2),(20,2),(21,3),(24,3),(26,2),(29,3),(33,4),(35,4),(36,4),(38,3),(39,4),(45,4),(48,4),(50,4),(53,4),(54,4),(56,3),(59,3),(60,4),(66,3),(68,3),(69,4),(71,1),(75,3),(78,2),(80,2),(81,2),(83,2),(84,2),(89,2),(90,2),(95,1)]
private def case_1_2_2_8_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,8)]
private def case_1_2_2_8_bounds : List (Nat × Nat) := [(13,11),(17,11),(19,9),(23,8),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,6),(59,5),(61,5),(67,4),(71,4),(73,4)]
private theorem case_1_2_2_8_small : WheelWeightedCover.mass case_1_2_2_8_weights < 128 := by decide
private theorem case_1_2_2_8_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (13,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 13 11 128
    98384677008971264400966792 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 17 11 128
    52249393664291559766246801235117315 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 19 9 128
    683265015019370605463136703318331622148 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 23 8 128
    160753528137195368471019939285847427333570511236 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 29 7 128
    2378723047241638895447044816620870414820416821246147264899 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 31 7 128
    90492280297538283626166005303684596320526696468531950234189824 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 37 6 128
    29174634357351307778941666855064197358561111936616213564060160716581927715584 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 41 6 128
    3976757983921621696863385472356480160741500628420592629906580378778749112724190429440 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 43 6 128
    501269877334577748016806171502370965804089709255193295533207467128466606756354538405888 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 47 6 128
    267006591291454424708915695826231039879222116954122588093847392557527166885162430988149315338880 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 53 6 128
    9174554400412828908814784898316714508029528443944999108388475996060983873721894360414691176874038838428164 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 59 5 128
    30263222623488247327623285936418589374179215963990018461530771856791157748706597895892510002121132780348357069793919491 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 61 5 128
    10894202395926519534215811604003352672790698549430563221237164617071097492570823987818363441421552481977026873354521556610449408 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 67 4 128
    35725576976588564086676290324845414684154183513175847997505236833347577742200585417296781614264235706117744998588452414222701034578936660352 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 71 4 128
    100481317188872976536159247510257865311697686871212272094127112143178486190838948098207669555510364151791117258402227252191675302702437419351801857 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_8_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_8_weights 73 4 128
    409274307304206606728184871350960151892391953442254310957505548124159903036775158308506969210293529633891043417628686347541945092251397233659086946304 (by decide) case_1_2_2_8_small (by decide) (by decide)
private theorem case_1_2_2_8_checked : WheelWeightedCover.valid
    case_1_2_2_8_weights case_1_2_2_8_fixed case_1_2_2_8_bounds := by
  have caps : case_1_2_2_8_bounds.all (WheelWeightedCover.commonBound case_1_2_2_8_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_8_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_8 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 8) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_8_weights case_1_2_2_8_fixed case_1_2_2_8_bounds a case_1_2_2_8_checked
  intro z membership
  simp only [case_1_2_2_8_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_8

end WheelWeighted73
