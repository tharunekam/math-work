prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_3_1_weights : WheelWeightedCover.Points := [(2,15),(5,3),(6,15),(9,2),(11,15),(12,19),(14,18),(17,14),(20,22),(21,7),(24,21),(26,26),(27,16),(30,24),(32,28),(35,24),(39,23),(41,28),(42,28),(44,28),(45,27),(47,27),(51,23),(54,24),(56,28),(59,20),(60,28),(62,27),(65,16),(66,21),(69,13),(72,17),(74,23),(75,14),(77,13),(80,19),(81,7),(84,14),(86,15),(87,6),(89,7),(90,15),(95,7)]
private def case_1_3_1_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,1)]
private def case_1_3_1_bounds : List (Nat × Nat) := [(11,81),(13,86),(17,69),(19,58),(23,50),(29,50),(31,45),(37,41),(41,42),(43,42),(47,39),(53,35),(59,31),(61,32),(67,28),(71,28),(73,29)]
private theorem case_1_3_1_small : WheelWeightedCover.mass case_1_3_1_weights < 1024 := by decide
private theorem case_1_3_1_cap11 : WheelWeightedCover.commonBound
    case_1_3_1_weights (11,81) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 11 81 1024
    102780062515006778051094461367373 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap13 : WheelWeightedCover.commonBound
    case_1_3_1_weights (13,86) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 13 86 1024
    93101828938027829058270926192924220481 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap17 : WheelWeightedCover.commonBound
    case_1_3_1_weights (17,69) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 17 69 1024
    20531005527654889187951636063593055719256675635237 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap19 : WheelWeightedCover.commonBound
    case_1_3_1_weights (19,58) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 19 58 1024
    64420256266790402235231691455558216367260369125925513223 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap23 : WheelWeightedCover.commonBound
    case_1_3_1_weights (23,50) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 23 50 1024
    45577265644685245316612791794623607823553787286096561351049465610253 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap29 : WheelWeightedCover.commonBound
    case_1_3_1_weights (29,50) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 29 50 1024
    29223581587745021643364510461089660472495437283197058617076875619008841347439232331782 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap31 : WheelWeightedCover.commonBound
    case_1_3_1_weights (31,45) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 31 45 1024
    48944631671599185733675977341811152478971186271210891300488326178013773627167768431185391643 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap37 : WheelWeightedCover.commonBound
    case_1_3_1_weights (37,41) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 37 41 1024
    94033443343168449379470667076365051664015714276669731787103682994450509533402506370243154129086850485205015 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap41 : WheelWeightedCover.commonBound
    case_1_3_1_weights (41,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 41 42 1024
    18181661739294854616663676857794996233970669523971562158741834524532486799112862309162017737999449948377017729178825420828 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap43 : WheelWeightedCover.commonBound
    case_1_3_1_weights (43,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 43 42 1024
    75926244409389830273324344135796520984157022996047566421900381519992212491861011607783729169821952551767859629651727102450370575 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap47 : WheelWeightedCover.commonBound
    case_1_3_1_weights (47,39) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 47 39 1024
    78578121894283825538803225468278633138536815660248387603613379148183023062423864567159114561738530487262255217106221231287082536269782043 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap53 : WheelWeightedCover.commonBound
    case_1_3_1_weights (53,35) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 53 35 1024
    77094895597252245130482758995335395386468930214031651141306972998484591553270284834703445773467575918843444451154777601447941392057522529168506285070508032 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap59 : WheelWeightedCover.commonBound
    case_1_3_1_weights (59,31) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 59 31 1024
    105671034274148090187029675482256006999284460851443652706219443209635022730031240467231897888749689478097311743287012188075061014494711209264555552496747291705742793404436 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap61 : WheelWeightedCover.commonBound
    case_1_3_1_weights (61,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 61 32 1024
    116267481154728180766342513739627259895061462350261002756432889066265018709054189082952529235586988959870932402980558240499029541691026188816720427989361526229529173888238659860196352 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap67 : WheelWeightedCover.commonBound
    case_1_3_1_weights (67,28) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 67 28 1024
    100540131421536631833752470234267094419403747095907274558222562515998967845387282181439098999851220827434422147321384965846169419904402164653479921471390370015063145680697594831561185808626991880994816 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap71 : WheelWeightedCover.commonBound
    case_1_3_1_weights (71,28) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 71 28 1024
    66779069163165966962682011206254103683636642697432321484069043835462326193598626719877189380275671134568778049241372176881188378152585424624056674037590809858254599921323212828523319544080131129754181337891840 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap73 : WheelWeightedCover.commonBound
    case_1_3_1_weights (73,29) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 73 29 1024
    93766088539512853241554346489007545731592026538083552696685901219744424921673995135785846752921935373450014324941488873124372268131056827585498307772307148005628857818567939367484704421983231894449976926443322261658624 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_checked : WheelWeightedCover.valid
    case_1_3_1_weights case_1_3_1_fixed case_1_3_1_bounds := by
  have caps : case_1_3_1_bounds.all (WheelWeightedCover.commonBound case_1_3_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_1 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_1_weights case_1_3_1_fixed case_1_3_1_bounds a case_1_3_1_checked
  intro z membership
  simp only [case_1_3_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_1

end WheelWeighted73
