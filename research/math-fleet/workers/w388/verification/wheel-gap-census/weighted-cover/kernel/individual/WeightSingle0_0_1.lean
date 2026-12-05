prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_0_1_weights : WheelWeightedCover.Points := [(2,3),(4,3),(7,2),(11,2),(13,2),(14,4),(16,3),(17,3),(19,3),(23,3),(26,5),(28,4),(31,4),(32,5),(34,4),(37,4),(38,5),(41,5),(44,6),(46,6),(47,5),(49,5),(52,6),(53,5),(56,5),(58,6),(59,5),(61,4),(62,4),(67,4),(68,5),(73,3),(74,4),(76,4),(77,3),(79,2),(82,4),(83,3),(86,3),(88,3),(89,2),(91,2),(94,3)]
private def case_0_0_1_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,1)]
private def case_0_0_1_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,11),(29,9),(31,9),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_0_0_1_small : WheelWeightedCover.mass case_0_0_1_weights < 256 := by decide
private theorem case_0_0_1_cap11 : WheelWeightedCover.commonBound
    case_0_0_1_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 11 18 256
    10937333469041611030794766 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap13 : WheelWeightedCover.commonBound
    case_0_0_1_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 13 16 256
    637557292175838788803902835471 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap17 : WheelWeightedCover.commonBound
    case_0_0_1_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 17 13 256
    2399318982410037730659236689136367372556 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap19 : WheelWeightedCover.commonBound
    case_0_0_1_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 19 12 256
    268220784751705347281054321222952593006266636 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap23 : WheelWeightedCover.commonBound
    case_0_0_1_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 23 11 256
    674211200689641567456454745323482725528064034441921801 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap29 : WheelWeightedCover.commonBound
    case_0_0_1_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 29 9 256
    189248249886622644512677832892859019709910768410763851635637541734406 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap31 : WheelWeightedCover.commonBound
    case_0_0_1_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 31 9 256
    7081435237124518860334682278007301970729409162501456820780620996854089736 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap37 : WheelWeightedCover.commonBound
    case_0_0_1_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 37 9 256
    1492000064013839282802811199185523649063282289954721322881590442454289491445269068711176 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap41 : WheelWeightedCover.commonBound
    case_0_0_1_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 41 9 256
    228658788114404562132847208098454549651445458880006103680906377452900353531581909081308463881 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap43 : WheelWeightedCover.commonBound
    case_0_0_1_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 43 8 256
    2740504905357095700487184472982686871998711840523704535414658751281986362303920290195718456618649091 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap47 : WheelWeightedCover.commonBound
    case_0_0_1_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 47 8 256
    3607434799380662139742977007175243978909222126916227511093096855857383036664641577333545017596048242153819209736 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap53 : WheelWeightedCover.commonBound
    case_0_0_1_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 53 8 256
    1015382018497162957225049746293723903107380260615531247229038530864149906841324989597385409019536604772584828818584194376728581 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap59 : WheelWeightedCover.commonBound
    case_0_0_1_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 59 7 256
    285808250006460467310567342885390819660954041190953200603889664365446241945485509468417951952509032301202018655491636624430706643575425662981 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap61 : WheelWeightedCover.commonBound
    case_0_0_1_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 61 7 256
    61257459623365683736482388237283170228813261515116170990815971114068551163689160943942545441324177162952800694917264842172084172927376860316676 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap67 : WheelWeightedCover.commonBound
    case_0_0_1_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 67 6 256
    821544383747018666913915916252596227634417304822116642945473609566660854901943174398094120259821538072421643437582475266605437273875261528233082029316 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap71 : WheelWeightedCover.commonBound
    case_0_0_1_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 71 6 256
    288830265609674029320820319212106949255350807591210682262373329878322918152719087935337313991044190807208294797702187513055920655525386451878423971521366092331483136 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_cap73 : WheelWeightedCover.commonBound
    case_0_0_1_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_1_weights 73 6 256
    288830265609674029320820319212106949255350807591210682262373329878322918152719087935337313991044190807208294724143521061747190269667072340692459888629532082166760451 (by decide) case_0_0_1_small (by decide) (by decide)
private theorem case_0_0_1_checked : WheelWeightedCover.valid
    case_0_0_1_weights case_0_0_1_fixed case_0_0_1_bounds := by
  have caps : case_0_0_1_bounds.all (WheelWeightedCover.commonBound case_0_0_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_1 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_1_weights case_0_0_1_fixed case_0_0_1_bounds a case_0_0_1_checked
  intro z membership
  simp only [case_0_0_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_0_1

end WheelWeighted73
