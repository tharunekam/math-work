prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_3_5_weights : WheelWeightedCover.Points := [(1,2),(2,2),(4,2),(7,1),(10,2),(11,1),(14,3),(16,4),(17,3),(20,3),(22,2),(25,3),(29,4),(31,5),(32,4),(34,4),(35,4),(37,4),(41,5),(44,5),(46,5),(49,5),(50,5),(52,5),(55,4),(56,5),(59,3),(62,4),(64,4),(65,5),(67,3),(70,3),(71,3),(74,3),(76,3),(77,3),(79,3),(80,4),(85,1),(86,2),(91,2),(92,2),(94,2),(95,3)]
private def case_0_3_5_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,5)]
private def case_0_3_5_bounds : List (Nat × Nat) := [(11,15),(13,14),(17,13),(19,11),(23,10),(29,8),(31,9),(37,7),(41,7),(43,8),(47,7),(53,7),(59,6),(61,7),(67,5),(71,5),(73,5)]
private theorem case_0_3_5_small : WheelWeightedCover.mass case_0_3_5_weights < 256 := by decide
private theorem case_0_3_5_cap11 : WheelWeightedCover.commonBound
    case_0_3_5_weights (11,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 11 15 256
    16991333727301148106165775 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap13 : WheelWeightedCover.commonBound
    case_0_3_5_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 13 14 256
    796318271067254166415899232780 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap17 : WheelWeightedCover.commonBound
    case_0_3_5_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 17 13 256
    4095419037034579277583116427383961619720 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap19 : WheelWeightedCover.commonBound
    case_0_3_5_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 19 11 256
    246182730899449677580435969553552142370146310 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap23 : WheelWeightedCover.commonBound
    case_0_3_5_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 23 10 256
    386121453820737081388164078447120614543886755643917575 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap29 : WheelWeightedCover.commonBound
    case_0_3_5_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 29 8 256
    54553417409807254026496176678372063195585204553368125836538627425540 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap31 : WheelWeightedCover.commonBound
    case_0_3_5_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 31 9 256
    3575185487490406685488437511803016950625475918429590585898416895085316105 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap37 : WheelWeightedCover.commonBound
    case_0_3_5_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 37 7 256
    7823884815184497297380716668713945928899248738428729110859874233498957853762840232455 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap41 : WheelWeightedCover.commonBound
    case_0_3_5_weights (41,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 41 7 256
    33473085927721194061225527947120299273777476222363852444968961973650985120794589865696177553925 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap43 : WheelWeightedCover.commonBound
    case_0_3_5_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 43 8 256
    142718109793111545847067059258620730991212080863479991334821366913791333040157604419681335687023560450 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap47 : WheelWeightedCover.commonBound
    case_0_3_5_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 47 7 256
    3010895809080036000283118553523158727181693750172614803158024339206776166604363506863855272491654047017747285250 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap53 : WheelWeightedCover.commonBound
    case_0_3_5_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 53 7 256
    846164601735479578766709612201156082792632138641885765661715894865000784984404261781076542798243215230055540900634704124183040 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap59 : WheelWeightedCover.commonBound
    case_0_3_5_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 59 6 256
    3645550477391317912146931802704981933772857259177792823268112457561500605513973469851401061476225418834419313358688205246721600780370435 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap61 : WheelWeightedCover.commonBound
    case_0_3_5_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 61 7 256
    36582994469566011352821004683570470350473318257212389850427736607128875992365750709907358615649419518514260733418401414908935641621095946257920 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap67 : WheelWeightedCover.commonBound
    case_0_3_5_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 67 5 256
    17215626200393983232882985167005083455587977338271495081081507476951437466361665610719618606767017723084063860046840435139496169490806886302938640242587075075 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap71 : WheelWeightedCover.commonBound
    case_0_3_5_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 71 5 256
    11321887949318908864404515147778465810815047575159477007754385360931289886429035094447922388999798836733710247511173213656010220918906538665465608834147253241809865933315 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap73 : WheelWeightedCover.commonBound
    case_0_3_5_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 73 5 256
    2909725030212262667385918433346768974035010544854985726000680823949570646603599353496593247325441732308581422271118926038956353837628700962584465894153306103615593065350400 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_checked : WheelWeightedCover.valid
    case_0_3_5_weights case_0_3_5_fixed case_0_3_5_bounds := by
  have caps : case_0_3_5_bounds.all (WheelWeightedCover.commonBound case_0_3_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_5 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_5_weights case_0_3_5_fixed case_0_3_5_bounds a case_0_3_5_checked
  intro z membership
  simp only [case_0_3_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_5

end WheelWeighted73
