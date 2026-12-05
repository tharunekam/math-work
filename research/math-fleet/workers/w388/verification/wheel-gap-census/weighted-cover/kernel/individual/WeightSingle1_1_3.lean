prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_1_3_weights : WheelWeightedCover.Points := [(2,3),(5,4),(8,3),(9,2),(12,8),(14,6),(15,8),(18,7),(20,7),(23,8),(27,10),(29,10),(30,12),(32,10),(33,11),(35,11),(39,13),(42,13),(44,5),(47,14),(48,14),(50,14),(53,14),(54,14),(57,14),(60,14),(62,14),(63,14),(65,13),(68,12),(69,12),(72,11),(74,10),(75,11),(77,10),(78,10),(83,6),(84,8),(89,7),(90,7),(92,7),(93,7),(95,8)]
private def case_1_1_3_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,3)]
private def case_1_1_3_bounds : List (Nat × Nat) := [(11,47),(13,37),(17,33),(19,34),(23,27),(29,25),(31,24),(37,22),(41,22),(43,21),(47,22),(53,21),(59,19),(61,17),(67,15),(71,14),(73,14)]
private theorem case_1_1_3_small : WheelWeightedCover.mass case_1_1_3_weights < 512 := by decide
private theorem case_1_1_3_cap11 : WheelWeightedCover.commonBound
    case_1_1_3_weights (11,47) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 11 47 512
    45917605087188029946640220698 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap13 : WheelWeightedCover.commonBound
    case_1_1_3_weights (13,37) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 13 37 512
    8135188668593130417422765505137188 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap17 : WheelWeightedCover.commonBound
    case_1_1_3_weights (17,33) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 17 33 512
    736972750642603278860003822496800920211569676 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap19 : WheelWeightedCover.commonBound
    case_1_1_3_weights (19,34) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 19 34 512
    105422938637276621368362888383139427325846760995862 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap23 : WheelWeightedCover.commonBound
    case_1_1_3_weights (23,27) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 23 27 512
    4830251318180744655217654405083503726363119866406039873399323 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap29 : WheelWeightedCover.commonBound
    case_1_1_3_weights (29,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 29 25 512
    101459647783590923324986239621084404998960219135727911520949799976057073309706 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap31 : WheelWeightedCover.commonBound
    case_1_1_3_weights (31,24) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 31 24 512
    36134593435470581144311274483954387652499543712328836341638345483489400258939072533 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap37 : WheelWeightedCover.commonBound
    case_1_1_3_weights (37,22) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 37 22 512
    1468493899072883158732378677675227376965916229640523301663016923184621202149565605402962728850954 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap41 : WheelWeightedCover.commonBound
    case_1_1_3_weights (41,22) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 41 22 512
    59631139338293452659309436304086713299138982872684122786640890928237076941988476928027826722679029444126208 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap43 : WheelWeightedCover.commonBound
    case_1_1_3_weights (43,21) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 43 21 512
    8013166289948130871039889978356987617612845516919482611171476606550465307001212532117972600456464978502070125201920 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap47 : WheelWeightedCover.commonBound
    case_1_1_3_weights (47,22) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 47 22 512
    296732307162635216007570466214992046296080271308584681010665383738772258373814370140537377749068587347091431933970150457093134 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap53 : WheelWeightedCover.commonBound
    case_1_1_3_weights (53,21) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 53 21 512
    40703124133317605237824410601285281679889799853212517916986199135491501204374688950490914488724777462418963208168544256801591730780249102 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap59 : WheelWeightedCover.commonBound
    case_1_1_3_weights (59,19) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 59 19 512
    375418624840942479874957849805910209854056779296429822341233278603929227345101098714838848666877048971851662827669083854514482433258026462888783689844268032 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap61 : WheelWeightedCover.commonBound
    case_1_1_3_weights (61,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 61 17 512
    50387834874302424328420511161040846625250817579038245587158284754212453295443392257643119279581893696365400281389349226534366271973547352770545964836145713725578240 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap67 : WheelWeightedCover.commonBound
    case_1_1_3_weights (67,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 67 15 512
    1646237928354567933619077032042350281821788941796342515004371889078323179612013895441142363588481128258702022628208946783033439691081899002020401093394249354056663292705813305344 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap71 : WheelWeightedCover.commonBound
    case_1_1_3_weights (71,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 71 14 512
    104629935482606822233413927918802976866953557729105261556701242187378269953187328181285113541673189806074327922355476512399208301000588332843673595013662903485246775369041920428508283934208 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap73 : WheelWeightedCover.commonBound
    case_1_1_3_weights (73,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 73 14 512
    12847832883854037218300361475065948289702308343365502493616267687105601058237905473587978657954831403449846549833569773342375904893759036466572144100656326516195183386837118008901527454349383963648 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_checked : WheelWeightedCover.valid
    case_1_1_3_weights case_1_1_3_fixed case_1_1_3_bounds := by
  have caps : case_1_1_3_bounds.all (WheelWeightedCover.commonBound case_1_1_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_3 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_3_weights case_1_1_3_fixed case_1_1_3_bounds a case_1_1_3_checked
  intro z membership
  simp only [case_1_1_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_3

end WheelWeighted73
