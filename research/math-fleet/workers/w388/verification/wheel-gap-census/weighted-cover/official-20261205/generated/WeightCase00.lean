prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_0_0_weights : WheelWeightedCover.Points := [(1,2),(2,1),(4,2),(8,1),(11,2),(13,2),(16,2),(17,2),(19,2),(22,3),(23,2),(26,2),(29,3),(31,3),(32,3),(34,3),(37,4),(38,3),(41,3),(43,4),(44,4),(46,4),(47,3),(52,4),(53,4),(58,4),(59,3),(61,3),(62,3),(64,3),(67,3),(68,3),(71,2),(73,3),(74,2),(76,3),(79,2),(82,2),(83,2),(86,2),(88,2),(89,2),(92,1),(94,2)]
private def case_0_0_0_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,0)]
private def case_0_0_0_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,8),(19,8),(23,7),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,5),(59,5),(61,5),(67,5),(71,4),(73,4)]
private theorem case_0_0_0_small : WheelWeightedCover.mass case_0_0_0_weights < 128 := by decide
private theorem case_0_0_0_cap11 : WheelWeightedCover.commonBound
    case_0_0_0_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 11 12 128
    11917466469189298619915 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap13 : WheelWeightedCover.commonBound
    case_0_0_0_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 13 12 128
    117727490481976301188138120 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap17 : WheelWeightedCover.commonBound
    case_0_0_0_weights (17,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 17 8 128
    26165912895467409025975366369526792 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap19 : WheelWeightedCover.commonBound
    case_0_0_0_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 19 8 128
    513113446026767727039339836178971034376 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap23 : WheelWeightedCover.commonBound
    case_0_0_0_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 23 7 128
    138273027079590491506393487508356681787510964871 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap29 : WheelWeightedCover.commonBound
    case_0_0_0_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 29 7 128
    200879613540145414983369059430844513175614786511074215691143 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap31 : WheelWeightedCover.commonBound
    case_0_0_0_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 31 7 128
    6620890775577322985544192021322173390033368297866445530092077958 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap37 : WheelWeightedCover.commonBound
    case_0_0_0_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 37 6 128
    21713225372976322206357488184244935684180321331357827997880267246898964923014 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap41 : WheelWeightedCover.commonBound
    case_0_0_0_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 41 6 128
    596561014700170697361043093185820365908071544170439703951792338688927505619960325 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap43 : WheelWeightedCover.commonBound
    case_0_0_0_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 43 6 128
    749900906033692787745636573991751301546875921481621777898511279700369416525873556800262 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap47 : WheelWeightedCover.commonBound
    case_0_0_0_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 47 6 128
    34244644455635380013148051998542198519037240691235245689847053976839362580987512205856921106792709 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap53 : WheelWeightedCover.commonBound
    case_0_0_0_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 53 5 128
    150306725300840380566898381543211842889587790113588200860579782641342019819818062450255064644369412356309008644 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap59 : WheelWeightedCover.commonBound
    case_0_0_0_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 59 5 128
    661055968809638166515299390216208562761507730210451228246132835591461349187251549870763284365085043904707146284861122216195 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap61 : WheelWeightedCover.commonBound
    case_0_0_0_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 61 5 128
    64122428972673503665899168961362228386288357294781335204811351846796686984927194520536753770456088249888064254797812563198595 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap67 : WheelWeightedCover.commonBound
    case_0_0_0_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 67 5 128
    2180650300847396195039477033116070693696440048091763843266075804689539491521180785897783894288910181266920881201580203372236939919901315 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap71 : WheelWeightedCover.commonBound
    case_0_0_0_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 71 4 128
    589900729217900785976633562192775548899619268506666530212122116398409233851282311338834715542029518782451986633520907679795108959765998367473922 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap73 : WheelWeightedCover.commonBound
    case_0_0_0_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 73 4 128
    818348241874764685404083400840461980829709411130034704037353054146149847510402490003128861916191581311394625351232203559994793414018955353954078179843 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_checked : WheelWeightedCover.valid
    case_0_0_0_weights case_0_0_0_fixed case_0_0_0_bounds := by
  have caps : case_0_0_0_bounds.all (WheelWeightedCover.commonBound case_0_0_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_0 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_0_weights case_0_0_0_fixed case_0_0_0_bounds a case_0_0_0_checked
  intro z membership
  simp only [case_0_0_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_0_0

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

private def case_0_0_2_weights : WheelWeightedCover.Points := [(1,3),(4,4),(7,3),(8,2),(11,8),(13,6),(14,8),(17,7),(19,7),(22,8),(26,10),(28,10),(29,12),(31,10),(32,11),(34,11),(38,13),(41,13),(43,5),(46,14),(47,14),(49,14),(52,14),(53,14),(56,14),(59,14),(61,14),(62,14),(64,13),(67,12),(68,12),(71,11),(73,10),(74,11),(76,10),(77,10),(82,6),(83,8),(88,7),(89,7),(91,7),(92,7),(94,8)]
private def case_0_0_2_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,2)]
private def case_0_0_2_bounds : List (Nat × Nat) := [(11,47),(13,37),(17,33),(19,34),(23,27),(29,25),(31,24),(37,22),(41,22),(43,21),(47,22),(53,21),(59,19),(61,17),(67,15),(71,14),(73,14)]
private theorem case_0_0_2_small : WheelWeightedCover.mass case_0_0_2_weights < 512 := by decide
private theorem case_0_0_2_cap11 : WheelWeightedCover.commonBound
    case_0_0_2_weights (11,47) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 11 47 512
    32276123843855801268366761505 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap13 : WheelWeightedCover.commonBound
    case_0_0_2_weights (13,37) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 13 37 512
    11698556972071708122040145579622437 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap17 : WheelWeightedCover.commonBound
    case_0_0_2_weights (17,33) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 17 33 512
    269048342285966312227452064237594402369053214 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap19 : WheelWeightedCover.commonBound
    case_0_0_2_weights (19,34) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 19 34 512
    128818048262145387703034349045406224923717858236958 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap23 : WheelWeightedCover.commonBound
    case_0_0_2_weights (23,27) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 23 27 512
    10856265883354006126812966104562776285240423176522925934912021 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap29 : WheelWeightedCover.commonBound
    case_0_0_2_weights (29,25) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 29 25 512
    72568219147899948161850979379689872886807334594024821101850345083023942496268 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap31 : WheelWeightedCover.commonBound
    case_0_0_2_weights (31,24) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 31 24 512
    39910464769151612941013010344005669741011272175312097284151696577621063271315680280 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap37 : WheelWeightedCover.commonBound
    case_0_0_2_weights (37,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 37 22 512
    341760793899492239908122872164233172764903360132200459838600217831483251088187936373996986571431947 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap41 : WheelWeightedCover.commonBound
    case_0_0_2_weights (41,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 41 22 512
    116467069020104399725213742781419361912380825923211177317657990094213040902321244000054349067732479383059 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap43 : WheelWeightedCover.commonBound
    case_0_0_2_weights (43,21) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 43 21 512
    15650715410054943107499785113978491440650088900233364474944290247168877552736743226792915235266533161136855713285 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap47 : WheelWeightedCover.commonBound
    case_0_0_2_weights (47,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 47 22 512
    592885703323489766567180902064189008026672627715895551934144276393482378514871322051050269619901044808104013927416964490724886 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap53 : WheelWeightedCover.commonBound
    case_0_0_2_weights (53,21) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 53 21 512
    10670039069836153394991016386645413352236969588971678451593833195958202496925959061689891857132862184090770687268407809053863699688176230598158 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap59 : WheelWeightedCover.commonBound
    case_0_0_2_weights (59,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 59 19 512
    733239501642465781005777050402168378621204647063339496760221247273299272158400583427419626302494236273147778960291179403348598502457082935329655644227086 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap61 : WheelWeightedCover.commonBound
    case_0_0_2_weights (61,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 61 17 512
    98413739988871922516446310861407903564943003084059073412418524910571197842662875503209217342933386125713672424588572708074934124948334673379972587570597097120270 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap67 : WheelWeightedCover.commonBound
    case_0_0_2_weights (67,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 67 15 512
    3215308453817515495349759828207715394183181526945981474617913845856099960179714639533481178883752203630277387945720599185612186896644333988321095885535643269641920493566041612 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap71 : WheelWeightedCover.commonBound
    case_0_0_2_weights (71,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 71 14 512
    204355342739466449674636577966412064193268667439658713977932113647223183502319000354072487386080448839988921723350540063279703712891774087585299990261060358369622608142660000836930242059 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap73 : WheelWeightedCover.commonBound
    case_0_0_2_weights (73,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 73 14 512
    25093423601277416441992893505988180253324820983135747057844272826378127066870909128101520816318030084862981542643690963559327939245623118098773718946594387726943717552416246111135795809276140554 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_checked : WheelWeightedCover.valid
    case_0_0_2_weights case_0_0_2_fixed case_0_0_2_bounds := by
  have caps : case_0_0_2_bounds.all (WheelWeightedCover.commonBound case_0_0_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_2 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_2_weights case_0_0_2_fixed case_0_0_2_bounds a case_0_0_2_checked
  intro z membership
  simp only [case_0_0_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_0_2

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

private def case_0_0_4_weights : WheelWeightedCover.Points := [(1,13),(2,8),(7,16),(8,2),(13,16),(14,14),(16,9),(17,15),(19,19),(22,16),(23,12),(26,9),(28,19),(29,25),(31,26),(34,15),(37,29),(38,16),(41,24),(43,29),(44,29),(47,28),(49,29),(52,29),(56,26),(58,25),(59,29),(61,29),(62,23),(64,29),(68,19),(71,22),(73,21),(76,22),(77,26),(79,25),(82,9),(83,11),(86,13),(89,16),(91,18),(92,10),(94,10)]
private def case_0_0_4_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,4)]
private def case_0_0_4_bounds : List (Nat × Nat) := [(11,85),(13,79),(17,75),(19,65),(23,54),(29,50),(31,49),(37,45),(41,41),(43,42),(47,47),(53,34),(59,37),(61,36),(67,32),(71,29),(73,29)]
private theorem case_0_0_4_small : WheelWeightedCover.mass case_0_0_4_weights < 1024 := by decide
private theorem case_0_0_4_cap11 : WheelWeightedCover.commonBound
    case_0_0_4_weights (11,85) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 11 85 1024
    64734450095268985771196684519495 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap13 : WheelWeightedCover.commonBound
    case_0_0_4_weights (13,79) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 13 79 1024
    94462239858550760056011698868216461384 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap17 : WheelWeightedCover.commonBound
    case_0_0_4_weights (17,75) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 17 75 1024
    13210673039114304044505307110644388568737581685809 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap19 : WheelWeightedCover.commonBound
    case_0_0_4_weights (19,65) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 19 65 1024
    99634717328687485925663849804371892633122133367004921913 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap23 : WheelWeightedCover.commonBound
    case_0_0_4_weights (23,54) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 23 54 1024
    89352615309208298407379306139012256120710995891057752394472013997078 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap29 : WheelWeightedCover.commonBound
    case_0_0_4_weights (29,50) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 29 50 1024
    62214746822543587076294148578704716323949645427972759233619260529816656752356720945202 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap31 : WheelWeightedCover.commonBound
    case_0_0_4_weights (31,49) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 31 49 1024
    79530035999613629818923412406215891518209095492184602811517862366330530865594122523397610545 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap37 : WheelWeightedCover.commonBound
    case_0_0_4_weights (37,45) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 37 45 1024
    49319477108806052231102441940442950647125888631734508606864654027291908550630771415859177294013355025877726237 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap41 : WheelWeightedCover.commonBound
    case_0_0_4_weights (41,41) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 41 41 1024
    101037444311396622620488618382245995240268321320768060513477154654967841708060387628702184787919962350113338042638369 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap43 : WheelWeightedCover.commonBound
    case_0_0_4_weights (43,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 43 42 1024
    63489800487550197847679088918409806062123414537681591522850976142632206497042282163032266197657045018467891036343106745182250 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap47 : WheelWeightedCover.commonBound
    case_0_0_4_weights (47,47) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 47 47 1024
    29207072469670477079629206983569848082719510403637152377863867123344511652150330064214757784702105935324674213073670805687728518198211622 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap53 : WheelWeightedCover.commonBound
    case_0_0_4_weights (53,34) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 53 34 1024
    99539566164597371177733272010307437471752688149659309865639067046384605172296552657198013452922126141815815200605275656867410795423265299554242234349397226496 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap59 : WheelWeightedCover.commonBound
    case_0_0_4_weights (59,37) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 59 37 1024
    98932258712264859083815732852875352886776975490743877822565035146977831061037997664626871361038992335138083811420200258426787642914962870637882465307715372927345416482646406173 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap61 : WheelWeightedCover.commonBound
    case_0_0_4_weights (61,36) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 61 36 1024
    117614509893037260754454741560043962637418945662044132647230829254901793756343177039172461965811899826387360244187978953662658998312402406849380973528717261653067033013973283803165 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap67 : WheelWeightedCover.commonBound
    case_0_0_4_weights (67,32) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 67 32 1024
    132310878109163847852583503196005192586746795227253348374860492791949410309611659740519116128886664568873130458621678920480273905967202815032428548485375405320645319514307308118262319591632961536 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap71 : WheelWeightedCover.commonBound
    case_0_0_4_weights (71,29) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 71 29 1024
    95312673692281565331366541257522883648780546755277770936984586301165989539846750988983607811926131387735977050260884140196923261070969295184025929887388193937252910336951666547182901358113490985124065457174 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap73 : WheelWeightedCover.commonBound
    case_0_0_4_weights (73,29) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 73 29 1024
    118500341685394432063406585412890079835040938726781007462055043121316984273170626300423430718245120441167603710127959938899785909929063994499512689082905605789581026904633800479407683784202816133510517656461479261205 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_checked : WheelWeightedCover.valid
    case_0_0_4_weights case_0_0_4_fixed case_0_0_4_bounds := by
  have caps : case_0_0_4_bounds.all (WheelWeightedCover.commonBound case_0_0_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_4 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_4_weights case_0_0_4_fixed case_0_0_4_bounds a case_0_0_4_checked
  intro z membership
  simp only [case_0_0_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_0_4

private def case_0_0_5_weights : WheelWeightedCover.Points := [(1,1),(2,2),(4,2),(7,2),(8,2),(11,1),(13,2),(14,2),(16,3),(17,2),(22,3),(23,2),(28,3),(29,2),(31,3),(32,3),(34,4),(37,4),(38,4),(41,3),(43,4),(44,4),(46,4),(49,3),(52,4),(53,3),(56,2),(58,4),(59,3),(62,3),(64,3),(67,2),(71,2),(73,2),(74,2),(76,3),(77,2),(79,2),(83,1),(86,2),(88,2),(91,1),(92,1),(94,2)]
private def case_0_0_5_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,5)]
private def case_0_0_5_bounds : List (Nat × Nat) := [(11,12),(13,10),(17,10),(19,8),(23,8),(29,6),(31,6),(37,6),(41,6),(43,6),(47,5),(53,5),(59,5),(61,5),(67,4),(71,4),(73,4)]
private theorem case_0_0_5_small : WheelWeightedCover.mass case_0_0_5_weights < 128 := by decide
private theorem case_0_0_5_cap11 : WheelWeightedCover.commonBound
    case_0_0_5_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 11 12 128
    11908171035262901716364 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap13 : WheelWeightedCover.commonBound
    case_0_0_5_weights (13,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 13 10 128
    175306096602870938675086471 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap17 : WheelWeightedCover.commonBound
    case_0_0_5_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 17 10 128
    26247035087197656634784870326944646 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap19 : WheelWeightedCover.commonBound
    case_0_0_5_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 19 8 128
    683254670680929552554501960021829567367 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap23 : WheelWeightedCover.commonBound
    case_0_0_5_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 23 8 128
    92419885580195342538622709601295330706421022855 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap29 : WheelWeightedCover.commonBound
    case_0_0_5_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 29 6 128
    503737463295306929379553285547289664969147758031024471229190 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap31 : WheelWeightedCover.commonBound
    case_0_0_5_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 31 6 128
    1684676823057386194445586658472270523581925997021492239468151558 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap37 : WheelWeightedCover.commonBound
    case_0_0_5_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 37 6 128
    14476661506776722779682301259225751785116834377833309354816002256740825514630 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap41 : WheelWeightedCover.commonBound
    case_0_0_5_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 41 6 128
    715146588532021952234580084190001955781116791183789450564419109116095933146300675 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap43 : WheelWeightedCover.commonBound
    case_0_0_5_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 43 6 128
    747928001511126735805065034958796305537528440865607450163672880843162200504599320789638 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap47 : WheelWeightedCover.commonBound
    case_0_0_5_weights (47,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 47 5 128
    34245165873187947499697196261683579065029999643095571008885986480078189351144969081693472443940994 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap53 : WheelWeightedCover.commonBound
    case_0_0_5_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 53 5 128
    150306779051433316747024917035504950916762613653264252077389953424741006765916860364901884503933685916709716099 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap59 : WheelWeightedCover.commonBound
    case_0_0_5_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 59 5 128
    661076142632000905332885859570202306565043543356294115688040999638552351091742344243042373784184014737597895284632743608451 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap61 : WheelWeightedCover.commonBound
    case_0_0_5_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 61 5 128
    64122449146495866404716755430716222130091893107927178092226305000489432055502738213217673795796760699695161242401838607663616 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap67 : WheelWeightedCover.commonBound
    case_0_0_5_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 67 4 128
    2180649261096260919907727053949569226509405253171664113148005958647111712546579413793451251560667925956645903926760033929105110042968194 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap71 : WheelWeightedCover.commonBound
    case_0_0_5_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 71 4 128
    3048584749317222259719510952446942920026841883101514061175008616390110735802889909976580898531562026862379376924744786884709313702535301759106 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap73 : WheelWeightedCover.commonBound
    case_0_0_5_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 73 4 128
    818347655022620216820519683926410740501103431537608080472336903199042065491279374523707433058056937813437868368083573446264960579424721508686998045058 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_checked : WheelWeightedCover.valid
    case_0_0_5_weights case_0_0_5_fixed case_0_0_5_bounds := by
  have caps : case_0_0_5_bounds.all (WheelWeightedCover.commonBound case_0_0_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_5 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_5_weights case_0_0_5_fixed case_0_0_5_bounds a case_0_0_5_checked
  intro z membership
  simp only [case_0_0_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_0_5

private def case_0_0_6_weights : WheelWeightedCover.Points := [(1,2),(2,2),(4,2),(7,3),(8,2),(11,3),(14,3),(16,3),(17,3),(19,3),(22,3),(23,4),(26,3),(28,3),(29,4),(31,5),(32,4),(37,5),(38,4),(43,3),(44,5),(46,5),(47,5),(49,5),(52,5),(53,5),(56,3),(58,5),(59,4),(61,5),(64,4),(67,4),(68,3),(71,2),(73,4),(74,2),(77,2),(79,4),(82,2),(86,2),(88,3),(89,2),(91,3),(92,1),(94,2)]
private def case_0_0_6_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,6)]
private def case_0_0_6_bounds : List (Nat × Nat) := [(11,16),(13,15),(17,10),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,7),(47,8),(53,7),(59,7),(61,6),(67,5),(71,6),(73,5)]
private theorem case_0_0_6_small : WheelWeightedCover.mass case_0_0_6_weights < 256 := by decide
private theorem case_0_0_6_cap11 : WheelWeightedCover.commonBound
    case_0_0_6_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 11 16 256
    8538260758267569055338256 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap13 : WheelWeightedCover.commonBound
    case_0_0_6_weights (13,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 13 15 256
    795391029815033346656741953291 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap17 : WheelWeightedCover.commonBound
    case_0_0_6_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 17 10 256
    2393991726635065717560860627163830421766 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap19 : WheelWeightedCover.commonBound
    case_0_0_6_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 19 11 256
    223445746359769666720357567886424741872273671 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap23 : WheelWeightedCover.commonBound
    case_0_0_6_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 23 10 256
    865403383361243737683334141532312987551442449599956746 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap29 : WheelWeightedCover.commonBound
    case_0_0_6_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 29 9 256
    135116904383337541790379653411342061019776243101117489070489557600521 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap31 : WheelWeightedCover.commonBound
    case_0_0_6_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 31 8 256
    10649584072383641961556590705633838665631122921167114545668538745059936261 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap37 : WheelWeightedCover.commonBound
    case_0_0_6_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 37 8 256
    1989308123206661036944373287712302835155933955268643607872047343937916507253719093609991 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap41 : WheelWeightedCover.commonBound
    case_0_0_6_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 41 8 256
    261378173359951779669133277810077268254088226000558113720962284817622035181678173552107651586 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap43 : WheelWeightedCover.commonBound
    case_0_0_6_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 43 7 256
    16818407583668244861342970642074124334409461020879585409678104542307430480559042415486161979141 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap47 : WheelWeightedCover.commonBound
    case_0_0_6_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 47 8 256
    3008556548278348219383616681021439896064618094137976904591702298077587278367817413253941839358705024293142987271 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap53 : WheelWeightedCover.commonBound
    case_0_0_6_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 53 7 256
    846151690486858714657391747338824682412095254987857018813561956417681891311205555019077633666965222625761823089166207934398981 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap59 : WheelWeightedCover.commonBound
    case_0_0_6_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 59 7 256
    238172693693574813687417748859784210830486685599311958100506808865259383556006849258320332678584493315378988272764787518403773088524233277956 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap61 : WheelWeightedCover.commonBound
    case_0_0_6_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 61 6 256
    49015493792380953429024874464378007738152332664739486190270948994523093980558437395228723793762973426322814548832626373058280394184726541369861 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap67 : WheelWeightedCover.commonBound
    case_0_0_6_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 67 5 256
    53631235715657548296558537114696863519634712648313348454722058360798235389705250683185099689189030573041219825688687545630428733918333030095579726238319876 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap71 : WheelWeightedCover.commonBound
    case_0_0_6_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 71 6 256
    173658072522998616092144334693237436867067172286088694686002513557538988974717667184020221166795286564549768665878839280684324994765156255618978781945192890537214466 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap73 : WheelWeightedCover.commonBound
    case_0_0_6_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 73 5 256
    1932268935166701695346292037610328365386900531920389785417312311728273128683769186985764067311182455776518372565519705428034277951678600622805641905324844793715814884836356 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_checked : WheelWeightedCover.valid
    case_0_0_6_weights case_0_0_6_fixed case_0_0_6_bounds := by
  have caps : case_0_0_6_bounds.all (WheelWeightedCover.commonBound case_0_0_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_6 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_6_weights case_0_0_6_fixed case_0_0_6_bounds a case_0_0_6_checked
  intro z membership
  simp only [case_0_0_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_0_6

end WheelWeighted73
