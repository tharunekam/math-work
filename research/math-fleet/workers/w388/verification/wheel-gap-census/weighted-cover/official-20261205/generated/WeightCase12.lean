prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_0_weights : WheelWeightedCover.Points := [(3,2),(5,1),(6,3),(8,2),(9,3),(11,2),(15,3),(18,4),(20,2),(23,2),(24,4),(26,2),(29,3),(30,5),(33,4),(36,5),(38,4),(39,5),(41,3),(44,5),(45,5),(48,5),(50,5),(51,4),(53,5),(54,2),(59,4),(60,5),(65,4),(66,4),(68,4),(69,3),(71,3),(74,4),(75,3),(78,3),(80,3),(81,2),(83,3),(86,3),(89,2),(90,3),(93,2),(95,2)]
private def case_1_2_0_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,0)]
private def case_1_2_0_bounds : List (Nat × Nat) := [(11,16),(13,14),(17,10),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,7),(47,8),(53,8),(59,7),(61,6),(67,5),(71,6),(73,5)]
private theorem case_1_2_0_small : WheelWeightedCover.mass case_1_2_0_weights < 256 := by decide
private theorem case_1_2_0_cap11 : WheelWeightedCover.commonBound
    case_1_2_0_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 11 16 256
    7329371977099605038533647 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap13 : WheelWeightedCover.commonBound
    case_1_2_0_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 13 14 256
    875545238896370267388900083982 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap17 : WheelWeightedCover.commonBound
    case_1_2_0_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 17 10 256
    3075880455372436875694252767343347894792 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap19 : WheelWeightedCover.commonBound
    case_1_2_0_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 19 11 256
    157064142785566833146053561224523795841615622 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap23 : WheelWeightedCover.commonBound
    case_1_2_0_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 23 10 256
    865033612095746166527416370201433107357519433358116357 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap29 : WheelWeightedCover.commonBound
    case_1_2_0_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 29 9 256
    80880670845013468959926411434748399391878612017305272635725613304067 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap31 : WheelWeightedCover.commonBound
    case_1_2_0_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 31 8 256
    8889638225740295866741403057721553249794287639908575862321768880096542722 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap37 : WheelWeightedCover.commonBound
    case_1_2_0_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 37 8 256
    2486639066620307761812915772640975767807426239954046352247212291790153354277868143970052 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap41 : WheelWeightedCover.commonBound
    case_1_2_0_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 41 8 256
    4338854421447718759532777091140616001243909006769173932818899780397836481543677511421258394239747 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap43 : WheelWeightedCover.commonBound
    case_1_2_0_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 43 7 256
    1646887919131707421782634840321672138528129352541942694134534162700193065575432195187260011697210627 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap47 : WheelWeightedCover.commonBound
    case_1_2_0_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 47 8 256
    1214242493055747802479477730593305478087729341231678886682649228734214954419239579297917383310877026822767249152 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap53 : WheelWeightedCover.commonBound
    case_1_2_0_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 53 8 256
    2657135321561471709311504691198508536173145370639012534914460295376289070261751387148057432205365584145049250416618897408517 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap59 : WheelWeightedCover.commonBound
    case_1_2_0_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 59 7 256
    22397975029955029099003586392505566875584325110295319292807072963470367115574574629350582783232213894495344777004255856554439345412 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap61 : WheelWeightedCover.commonBound
    case_1_2_0_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 61 6 256
    15657520072678670933498353560710448755856705064870871512852074774467708585033533240323278563795762939595584177229199840510273794677659195578253312 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap67 : WheelWeightedCover.commonBound
    case_1_2_0_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 67 5 256
    3528505997307149051020769689398769612030050454722414837133819088892882048341154501167275976144990792953451700583176716145086242675952105041603933763782647677952 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap71 : WheelWeightedCover.commonBound
    case_1_2_0_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 71 6 256
    44456470080664046683529668338319487735376411074262674124063263400140223130045422880499133611080183985082735349868604152882946751253580513610984376123740554258687197187 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_cap73 : WheelWeightedCover.commonBound
    case_1_2_0_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_0_weights 73 5 256
    2898447598733024422568197447867328827711930873690900511667050501852039496940300363825025824070053013655832794758963947283708824412968695115636710351443979786206813534487552 (by decide) case_1_2_0_small (by decide) (by decide)
private theorem case_1_2_0_checked : WheelWeightedCover.valid
    case_1_2_0_weights case_1_2_0_fixed case_1_2_0_bounds := by
  have caps : case_1_2_0_bounds.all (WheelWeightedCover.commonBound case_1_2_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_0 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_0_weights case_1_2_0_fixed case_1_2_0_bounds a case_1_2_0_checked
  intro z membership
  simp only [case_1_2_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_2_0

private def case_1_2_1_weights : WheelWeightedCover.Points := [(3,2),(5,1),(6,1),(9,2),(11,1),(14,1),(18,1),(20,1),(21,2),(23,2),(24,2),(26,1),(30,2),(33,3),(35,2),(38,2),(39,3),(41,2),(44,2),(45,3),(48,3),(51,3),(53,3),(54,3),(56,2),(59,3),(60,2),(63,3),(65,3),(66,2),(68,2),(69,2),(74,1),(75,2),(80,1),(81,2),(83,2),(84,1),(86,1),(89,2),(90,1),(93,2),(95,1)]
private def case_1_2_1_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,1)]
private def case_1_2_1_bounds : List (Nat × Nat) := [(11,9),(13,8),(17,7),(19,6),(23,5),(29,5),(31,5),(37,4),(41,5),(43,4),(47,4),(53,4),(59,4),(61,3),(67,3),(71,3),(73,3)]
private theorem case_1_2_1_small : WheelWeightedCover.mass case_1_2_1_weights < 128 := by decide
private theorem case_1_2_1_cap11 : WheelWeightedCover.commonBound
    case_1_2_1_weights (11,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 11 9 128
    9528323179154233214088 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap13 : WheelWeightedCover.commonBound
    case_1_2_1_weights (13,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 13 8 128
    117270601020329012576256775 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap17 : WheelWeightedCover.commonBound
    case_1_2_1_weights (17,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 17 7 128
    20933675081018541182557804264735493 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap19 : WheelWeightedCover.commonBound
    case_1_2_1_weights (19,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 19 6 128
    427372885420582845829296253595811922435 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap23 : WheelWeightedCover.commonBound
    case_1_2_1_weights (23,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 23 5 128
    115078847132285711999524004345567888303802335748 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap29 : WheelWeightedCover.commonBound
    case_1_2_1_weights (29,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 29 5 128
    102015404499294560791341982766702916102144660173013104263808 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap31 : WheelWeightedCover.commonBound
    case_1_2_1_weights (31,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 31 5 128
    3317123433363954798062276453654302624597758889426052463584149890 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap37 : WheelWeightedCover.commonBound
    case_1_2_1_weights (37,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 37 4 128
    113088619109796305363275071500187937579270183142398200261068898009069175297 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap41 : WheelWeightedCover.commonBound
    case_1_2_1_weights (41,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 41 5 128
    3946283329646245638047575053555669148338815882598774009513171099236752163007402885378 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap43 : WheelWeightedCover.commonBound
    case_1_2_1_weights (43,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 43 4 128
    749916198912140280464577134967352484898024233945625304691875711276426685593833879683329 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap47 : WheelWeightedCover.commonBound
    case_1_2_1_weights (47,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 47 4 128
    17289192172631460348581531265987367597935946705447638978527036994069860416240567982025681393418752 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap53 : WheelWeightedCover.commonBound
    case_1_2_1_weights (53,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 53 4 128
    880703888492527910576212113367335561892188367522029924613458900174563917921387432004111402276846826690707843 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap59 : WheelWeightedCover.commonBound
    case_1_2_1_weights (59,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 59 4 128
    20175688571920761798823824174791390714683027007946791116626185143256484307705900088464331324039192051755378837639135491 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap61 : WheelWeightedCover.commonBound
    case_1_2_1_weights (61,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 61 3 128
    5478831889509268960034235871799430552889208727090982515930724939394447721934591184252314835688759111113696843550981401293668352 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap67 : WheelWeightedCover.commonBound
    case_1_2_1_weights (67,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 67 3 128
    24096174423136039145667189397839907933869991733528248652196091913178585935021976673286203084072652947649636247037980451411208822123606868224 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap71 : WheelWeightedCover.commonBound
    case_1_2_1_weights (71,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 71 3 128
    50338219470019797867067400997604204520104078920464393335852558170051032467054655646416508752214532815201706893278829828144228173981403736029790208 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_cap73 : WheelWeightedCover.commonBound
    case_1_2_1_weights (73,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_1_weights 73 3 128
    50338219470019797867067400997604204520104078920464393335852558170051032467054655646416508752214158647949363633484261012038892468234995571884064896 (by decide) case_1_2_1_small (by decide) (by decide)
private theorem case_1_2_1_checked : WheelWeightedCover.valid
    case_1_2_1_weights case_1_2_1_fixed case_1_2_1_bounds := by
  have caps : case_1_2_1_bounds.all (WheelWeightedCover.commonBound case_1_2_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_1 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_1_weights case_1_2_1_fixed case_1_2_1_bounds a case_1_2_1_checked
  intro z membership
  simp only [case_1_2_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_2_1

private def case_1_2_2_0_weights : WheelWeightedCover.Points := [(3,1),(5,1),(6,1),(8,1),(14,1),(15,1),(18,1),(20,1),(21,1),(24,1),(26,1),(29,1),(35,1),(36,1),(38,1),(39,1),(41,1),(45,1),(48,1),(50,1),(53,1),(54,1),(56,1),(59,1),(60,1),(63,1),(68,1),(69,1),(71,1),(74,1),(75,1),(78,1),(80,1),(81,1),(83,1),(84,1),(89,1),(90,1),(95,1)]
private def case_1_2_2_0_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,0)]
private def case_1_2_2_0_bounds : List (Nat × Nat) := [(13,4),(17,4),(19,3),(23,3),(29,2),(31,2),(37,2),(41,2),(43,2),(47,2),(53,2),(59,2),(61,2),(67,2),(71,2),(73,2)]
private theorem case_1_2_2_0_small : WheelWeightedCover.mass case_1_2_2_0_weights < 64 := by decide
private theorem case_1_2_2_0_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (13,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 13 4 64
    9742241610622559076483 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (17,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 17 4 64
    160971207208010880523655192769 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (19,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 19 3 64
    983857856322404737764364366131330 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (23,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 23 3 64
    11061836035112780237125916761378664489025 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (29,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 29 2 64
    6031593704932265854762944757278217578325903679553 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (31,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 31 2 64
    48644713290682053507486868256908946862315595767222336 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (37,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 37 2 64
    106983513609791932012115708020555227111503952147808036792821878913 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (41,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 41 2 64
    1822499241669959008433861084170635554521866944868777554623952522477572161 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (43,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 43 2 64
    227951747908682063537933862986230209262708860191621004414218289447992561664 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (47,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 47 2 64
    1897608108532972585496996557645210856910349878412430932900821781814012857146671232 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (53,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 53 2 64
    2037533301468040813086624391346714513910031905388949318692906196543303560210629967751938113 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (59,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 59 2 64
    140018756177484011250147095214334062923562971278717031743998489681235541537991455045070595110413271105 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (61,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 61 2 64
    2385238700648430549559264981261265632762490407011402887967190512964743540938822364468839698374007313473474560 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 67 2 64
    615658732057364386122409560829725226970003688591429589878571319542765132722276615320834448600849766790771081744448 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 71 2 64
    42968637971981817663931859408252527149676029619648282942093601282714947749528858214149715704863587923948865471593190338854913 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 73 2 64
    173334824520522910541314818368350983991926993240608184231097067389696546685601130298190254796511838774727238056169282260877709376 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_checked : WheelWeightedCover.valid
    case_1_2_2_0_weights case_1_2_2_0_fixed case_1_2_2_0_bounds := by
  have caps : case_1_2_2_0_bounds.all (WheelWeightedCover.commonBound case_1_2_2_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_0 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_0_weights case_1_2_2_0_fixed case_1_2_2_0_bounds a case_1_2_2_0_checked
  intro z membership
  simp only [case_1_2_2_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_0

private def case_1_2_2_1_weights : WheelWeightedCover.Points := [(3,1),(5,3),(6,2),(8,2),(11,3),(14,2),(15,2),(18,2),(20,4),(21,3),(24,3),(26,5),(29,4),(33,3),(35,5),(36,4),(38,5),(39,3),(41,4),(48,5),(50,5),(53,5),(54,4),(59,4),(60,4),(63,3),(66,3),(68,4),(69,3),(71,1),(74,4),(75,3),(80,3),(81,3),(83,3),(84,2),(90,3),(95,2)]
private def case_1_2_2_1_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,1)]
private def case_1_2_2_1_bounds : List (Nat × Nat) := [(13,14),(17,10),(19,9),(23,9),(29,8),(31,8),(37,8),(41,7),(43,8),(47,7),(53,7),(59,6),(61,7),(67,5),(71,5),(73,5)]
private theorem case_1_2_2_1_small : WheelWeightedCover.mass case_1_2_2_1_weights < 128 := by decide
private theorem case_1_2_2_1_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 13 14 128
    156866519018284735571117320 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 17 10 128
    52249713149081261078110071794320644 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 19 9 128
    430716888112143668874682644805124735879 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 23 9 128
    92424045191168596667358521499537621579261378947 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 29 8 128
    43248110538113145642619846126438363001603512520975385092 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 31 8 128
    103547100877983789396421210015351684594722871886975398391660928 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 37 8 128
    29231169985801733453934047201364863373170850902616421342620635158858807952388 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (41,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 41 7 128
    5919662165729230452984389315687637362587780673158219014445062139938255206797895827844 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 43 8 128
    1497844198585234556267901905500359493111858892122087011913018314608544499146941681106944 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 47 7 128
    12223210550605797365838778202375788599855036964024817271087266826213383188738934112314721152 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 53 7 128
    11468193000182288186521970537461275128491778500824109531781555087021697070688740880470417860611861068644869 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 59 6 128
    2486674474790452003203316410434694948221859495767043872282106180363934488479521393297491642703404041633320025457156 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 61 7 128
    10915356156667071540368816018240318726057052820054418879196156187472851251115057561155779660107700460398669719041709079846240256 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 67 5 128
    35725594011871185918723528126628315063674694392698505460792898536431638318238095178533287210558104805689839223716146014860621253194360603136 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 71 5 128
    75702438070756823482189651546012409542718568634319943106840017063813801098017634526012400665322098004774688126910821311136841321675876275756990465 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_1_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_1_weights 73 5 128
    409249528425088490575130901754995906436622974324017418628518261029080538351682336994934773941403340993622443784151102910949100104775740811487188402688 (by decide) case_1_2_2_1_small (by decide) (by decide)
private theorem case_1_2_2_1_checked : WheelWeightedCover.valid
    case_1_2_2_1_weights case_1_2_2_1_fixed case_1_2_2_1_bounds := by
  have caps : case_1_2_2_1_bounds.all (WheelWeightedCover.commonBound case_1_2_2_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_1 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_1_weights case_1_2_2_1_fixed case_1_2_2_1_bounds a case_1_2_2_1_checked
  intro z membership
  simp only [case_1_2_2_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_1

private def case_1_2_2_2_weights : WheelWeightedCover.Points := [(3,2),(5,2),(6,2),(8,2),(11,2),(14,2),(15,3),(18,3),(20,2),(21,3),(26,3),(29,4),(33,5),(36,4),(38,4),(39,5),(41,4),(45,5),(48,5),(50,3),(53,5),(54,3),(56,4),(59,4),(60,4),(63,5),(66,4),(69,4),(71,3),(74,2),(75,4),(78,3),(80,2),(81,3),(83,3),(84,3),(89,2),(95,1)]
private def case_1_2_2_2_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,2)]
private def case_1_2_2_2_bounds : List (Nat × Nat) := [(13,13),(17,11),(19,11),(23,10),(29,7),(31,8),(37,8),(41,7),(43,7),(47,7),(53,6),(59,5),(61,6),(67,6),(71,5),(73,5)]
private theorem case_1_2_2_2_small : WheelWeightedCover.mass case_1_2_2_2_weights < 128 := by decide
private theorem case_1_2_2_2_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 13 13 128
    79194151136096455963641227 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 17 11 128
    57523139665980314147340472612438912 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 19 11 128
    939780097603278758366155319211907515269 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 23 10 128
    114726184272684372857299385266047104537369640964 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 29 7 128
    3175619983125889061842670174132343203405053721911022944772 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 31 8 128
    103247357200591357643482208341071713766804942644435565357924992 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 37 8 128
    28949364806833389133235833935324666728121179863228955210907161005111646438402 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (41,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 41 7 128
    5934723474078252826560468250596261754743388368205085858206512907299478409255403438468 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 43 7 128
    1746536051494019740168151696935615301990423467477112296447718975972267812275890967101440 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 47 7 128
    333748039014739296264156235406611272214959010590555802916592053710262753395234768926410115384064 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 53 6 128
    6881195768535893105834314049870501119378794425995905120075314342617680932966538794215364625788235275043205 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 59 5 128
    40349525363231331504407602123907071518029563371740077641749916524205638453150495469690553482691027321524760677491671556 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 61 6 128
    10915356197014110229125357070644717533553689643135767628004332979962478810777207895525548243191523032192864223105157108808630272 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 67 6 128
    47634131027585476332381661266938636145648008120653281936612607206840844500735606015006390237456725145984522715832292916489782648055324016640 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 71 5 128
    99896001244242778989687443735042588722591286213287197480774959320619102483077000579455709870794588445694617120465064019748380418839745893266096131 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 73 5 128
    1227621373962297444033935823754084724669963358552362583253715037995370792754236035081805740332084853145906617971157509191555597607846068225928243249408 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_checked : WheelWeightedCover.valid
    case_1_2_2_2_weights case_1_2_2_2_fixed case_1_2_2_2_bounds := by
  have caps : case_1_2_2_2_bounds.all (WheelWeightedCover.commonBound case_1_2_2_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_2 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_2_weights case_1_2_2_2_fixed case_1_2_2_2_bounds a case_1_2_2_2_checked
  intro z membership
  simp only [case_1_2_2_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_2

private def case_1_2_2_3_weights : WheelWeightedCover.Points := [(5,3),(6,4),(8,2),(11,3),(15,2),(18,4),(20,3),(21,4),(24,2),(26,5),(29,4),(33,6),(35,6),(38,5),(39,4),(41,6),(45,4),(48,6),(50,5),(53,6),(54,6),(56,5),(59,5),(60,6),(63,4),(66,4),(68,5),(71,5),(74,4),(75,4),(78,3),(81,4),(83,4),(84,3),(89,2),(90,2),(95,4)]
private def case_1_2_2_3_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,3)]
private def case_1_2_2_3_bounds : List (Nat × Nat) := [(13,16),(17,14),(19,13),(23,12),(29,10),(31,10),(37,9),(41,10),(43,9),(47,10),(53,9),(59,6),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_2_2_3_small : WheelWeightedCover.mass case_1_2_2_3_weights < 256 := by decide
private theorem case_1_2_2_3_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 13 16 256
    559553809240508319619601009164 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (17,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 17 14 256
    4777276652397777480528362350499162622469 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (19,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 19 13 256
    290262230814392981976400330107185914977191689 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 23 12 256
    864286761990096003438000983700311039781632190444143104 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 29 10 256
    529868587152767909288644227191179300067766346538531158811111589124 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 31 10 256
    69206395784087118528155157188585902081128275340823076148268475372667904 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 37 9 256
    11694133964066346171000146450674431575840446058968380926616504340473140071452001962244 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (41,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 41 10 256
    8577486285953943535203104400640295113450980784173251463502510978249435450784376525348910091404294 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 43 9 256
    4929891747036094810752095600975905647065728165655152083788464612590713974897909371665998360137170944 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (47,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 47 10 256
    9394242286176084998836964027582057124321586893433747088699916084903142472795186635491942164080174428674066944 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (53,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 53 9 256
    12911485802481115486049181962336859676415120880199264861084018683200157467926187407920149791768340873832492073699741009414 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 59 6 256
    3634260425488490087615444487972257358436963267247364062679377423453487928541754294822673063564223525558896463503804608400363916317689349 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 61 7 256
    18791462956903573037047245287268840101872998521900715390190534467207852284458766517148094826595781546556749859533606597362650741514297667821502464 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 67 6 256
    3514776611483889870886769793546850971453583884378565189364633718749035858586599722236765466548161872261923240611196089236035192185320987938120349816800594101504 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 71 6 256
    287933997627376052389745351261696385818632069155207043083637721280876354198833810300140840676115455179680556660402292123782913086653689842008042583759256565919514629 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 73 6 256
    4830672191705570558245242253410335442070044980765112903528587147952120208738304729504052508368243898568534699719909273850180799140225565747058308379644394551216615389922304 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_checked : WheelWeightedCover.valid
    case_1_2_2_3_weights case_1_2_2_3_fixed case_1_2_2_3_bounds := by
  have caps : case_1_2_2_3_bounds.all (WheelWeightedCover.commonBound case_1_2_2_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_3 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_3_weights case_1_2_2_3_fixed case_1_2_2_3_bounds a case_1_2_2_3_checked
  intro z membership
  simp only [case_1_2_2_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_3

private def case_1_2_2_4_weights : WheelWeightedCover.Points := [(3,12),(5,22),(6,32),(8,23),(11,21),(14,16),(18,36),(20,45),(21,32),(24,26),(29,33),(33,45),(35,44),(36,45),(38,45),(39,31),(41,43),(45,45),(50,44),(53,45),(54,44),(56,38),(60,42),(63,23),(66,34),(68,45),(69,33),(71,13),(74,18),(75,22),(78,24),(80,32),(83,32),(84,25),(89,5),(90,23),(95,19)]
private def case_1_2_2_4_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,4)]
private def case_1_2_2_4_bounds : List (Nat × Nat) := [(13,119),(17,114),(19,97),(23,90),(29,76),(31,78),(37,68),(41,63),(43,68),(47,77),(53,50),(59,64),(61,56),(67,45),(71,45),(73,46)]
private theorem case_1_2_2_4_small : WheelWeightedCover.mass case_1_2_2_4_weights < 2048 := by decide
private theorem case_1_2_2_4_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (13,119) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 13 119 2048
    370543658483277440946197455884274807011383 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (17,114) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 17 114 2048
    10922117785503389608578762245723074197212308770516076589 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (19,97) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 19 97 2048
    38578879537089561405496459122798812159184163218596896406921280 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (23,90) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 23 90 2048
    636254882884506843236013951352445208358142507508864600602625156267326361633 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (29,76) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 29 76 2048
    9679033773759626352791397678332023286279108277578556979300293176382575287127978709713158177 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (31,78) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 31 78 2048
    80111509188012578443602081953113548770537406668835629191051823461715822746495228915625191412905984 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (37,68) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 37 68 2048
    7266045659731273185935229104471365609390904060235742657696038424910882050221169971739949351391644155223321964545298274322 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (41,63) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 41 63 2048
    87369564763785194221518793940872057161395232717396013430664965510579701204505846000126734394172621173920200017449942881819277983787 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (43,68) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 43 68 2048
    395491163864199401398072895657585105399826800512321055229281605352969995558900472275562185599002691412278614044483334905508636409884311552 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (47,77) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 47 77 2048
    4603206103352934800469362742782257749769620090114296126839852846794411642709760095355551126786755691015417029860497423471002308952759331731478075709440 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (53,50) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 53 50 2048
    162162447941550609582334840982301203695124250552502628264837084355047079258864903772128362565033126675146448767094858621076376497680135468322987532929034259632857636909 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (59,64) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 59 64 2048
    10333823642459597390434531688095281031653357674912313551443533098098645177791637079609920639174612315154624027105700569306770441740314498771729501977447606794752804866593902685545243430912 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (61,56) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 61 56 2048
    200930760788690394714081636217379558935920258240131624423889222006798958557800351746535401846464213209814004410845341210273721983650273673804384833232574205268199268958723005867735680489783577802702848 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (67,45) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 67 45 2048
    12002059325455105032044116704740724183537358881177660722160167517285177753229145655582019833011077294610229773952107853719969473952208672553532762223547433936845268266208535156067026276558659299861203433194683833079916544 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (71,45) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 71 45 2048
    100131269528188434538305994071303631808527139714300102940476128624976749128181271546784382386798958478672941326703542371093543273568831904610114977299248495491082727568764268630192615249685686029951181575532292734588142218125508621 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (73,46) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 73 46 2048
    165337066888925826946060257909296743428269141805999436599967426317750947234037521067964773810997922114773620041262997475706819681921324842263155427757762925286000540439114929997402889696173973121181985923511751530787747779684841608482816 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_checked : WheelWeightedCover.valid
    case_1_2_2_4_weights case_1_2_2_4_fixed case_1_2_2_4_bounds := by
  have caps : case_1_2_2_4_bounds.all (WheelWeightedCover.commonBound case_1_2_2_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_4 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_4_weights case_1_2_2_4_fixed case_1_2_2_4_bounds a case_1_2_2_4_checked
  intro z membership
  simp only [case_1_2_2_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_4

private def case_1_2_2_5_weights : WheelWeightedCover.Points := [(3,3),(6,3),(8,3),(11,2),(14,3),(15,4),(18,4),(20,5),(21,4),(24,4),(26,4),(29,4),(33,5),(35,5),(36,5),(39,5),(41,4),(45,5),(48,6),(50,5),(53,4),(54,6),(56,5),(59,4),(63,4),(66,4),(68,4),(69,4),(74,3),(75,3),(78,4),(80,3),(81,3),(83,3),(84,4),(89,2),(90,4),(95,2)]
private def case_1_2_2_5_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,5)]
private def case_1_2_2_5_bounds : List (Nat × Nat) := [(13,17),(17,14),(19,12),(23,11),(29,9),(31,9),(37,8),(41,9),(43,9),(47,8),(53,8),(59,7),(61,8),(67,6),(71,6),(73,6)]
private theorem case_1_2_2_5_small : WheelWeightedCover.mass case_1_2_2_5_weights < 256 := by decide
private theorem case_1_2_2_5_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (13,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 13 17 256
    322183632873847294027208133389 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (17,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 17 14 256
    4778621437239411642792816722599654001924 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 19 12 256
    268309594472030498318132890665216884930775554 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 23 11 256
    865037973787082934744119145155603592405950460120663044 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 29 9 256
    529866980190491068942931642539392350701726936235872629271816176644 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 31 9 256
    27822877238647301220358353490707849681307705779172470138532252613018624 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 37 8 256
    2496329675188913743453810605045593577039293025832153696435133863581255441017966457848579 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 41 9 256
    6474711214390605300184772526070751639874758254677021154221081913137693817659057961391885729923844 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 43 9 256
    4380951227332757119235926151412221224951921983160472510347525960361794104449397581446815982282932224 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 47 8 256
    11742856539688050734935459550902631625410144995814109985019499855296705175730566821643864263865048000664438784 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 53 8 256
    12911485802483464028350894085611125719859865128640070566467977446614028739039003071616942145065193493915395400579724346884 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 59 7 256
    3634260338842562146339980128495356685645813581094651078095013081249097000006381653063154318376906265792686540418001049850797877100544004 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (61,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 61 8 256
    48777324732947717457899603055498352022678531624953755325830774293438849139925882534491859864508961324598290288981266215504355111643783910129664 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 67 6 256
    3514776611483871128201137622921531382107899671036815339044643442987400993882921984924050647358481230039699329332292779164271406213470990113365534926740406928384 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 71 6 256
    59198510788893806767445318100672846613282404669363610861808321171299046608908699875728049888080084759282856028334103283586189258029796937691568027869043348648119762944 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 73 6 256
    59198510788893806767445318100672846613282404669363610861808321171299046608908699875728049888080084759282856015780091374732555751021528844828191874564874210307901424384 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_checked : WheelWeightedCover.valid
    case_1_2_2_5_weights case_1_2_2_5_fixed case_1_2_2_5_bounds := by
  have caps : case_1_2_2_5_bounds.all (WheelWeightedCover.commonBound case_1_2_2_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_5_weights case_1_2_2_5_fixed case_1_2_2_5_bounds a case_1_2_2_5_checked
  intro z membership
  simp only [case_1_2_2_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_5

private def case_1_2_2_6_weights : WheelWeightedCover.Points := [(3,1),(5,3),(8,3),(11,3),(14,3),(15,1),(18,2),(20,4),(21,2),(24,4),(26,4),(29,4),(33,3),(35,5),(36,4),(38,5),(41,4),(45,5),(48,5),(53,5),(54,5),(56,5),(59,5),(60,5),(63,4),(66,4),(68,4),(69,4),(71,2),(74,4),(75,3),(78,3),(80,3),(81,3),(84,3),(89,2),(90,3),(95,1)]
private def case_1_2_2_6_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,6)]
private def case_1_2_2_6_bounds : List (Nat × Nat) := [(13,14),(17,12),(19,11),(23,10),(29,9),(31,9),(37,8),(41,7),(43,8),(47,6),(53,6),(59,5),(61,7),(67,6),(71,5),(73,6)]
private theorem case_1_2_2_6_small : WheelWeightedCover.mass case_1_2_2_6_weights < 256 := by decide
private theorem case_1_2_2_6_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 13 14 256
    637857134020995201377057442823 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (17,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 17 12 256
    2048381941600642995809229198284171053828 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 19 11 256
    223707761128953646835694911325452602922632198 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 23 10 256
    863914078983372279930737250352903962946475631730689028 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 29 9 256
    529449182576082844918280532666411636950337858355804085200871687428 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 31 9 256
    62331608972600095635731266760807555499550439513376251889982850528969728 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 37 8 256
    1999021556594297925300902858326698165532431969394655225308532529833425422084654965458948 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (41,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 41 7 256
    6433155552661309997066957889035146079990839397250180557892008582239466803407859107078625585987588 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 43 8 256
    3827689029494824918414868543474433985348136747834413124286416319892369554179387963303183394567159808 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 47 6 256
    11742820703772134334404869366784152125046897743642542867356891393051255194943851408607936845569235720802928128 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 53 6 256
    197010042724685452101858614191712142358181168525897026661636989916603788488745267622465621826030238364623721660941573 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 59 5 256
    3634249291486736722429481555011998981738502090846251745193537049402779597524215789746951709680913142551635186160704742094792679906870533 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 61 7 256
    15669714406587569671663894692289710863164142002537283062931757137040217998438549325997673758970506723604002787651671147092835551944945524785020928 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 67 6 256
    3514776611483886749138219477543485588102988905249326480508114355316708599809292320253560209610894372493085399683786890013629733169850638870702639255384385389568 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 71 5 256
    59198510788893806767460939037754701235236610664452845074319462634769958938216305802098385217589647038655945142618231623008779749668007869414144025533703677313240006658 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 73 6 256
    1932327960019418066154443406405031426850698901463881952173691945188394341103718428573898981676178878628270463960887429814351115562313594247602807341604209441943011339731968 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_checked : WheelWeightedCover.valid
    case_1_2_2_6_weights case_1_2_2_6_fixed case_1_2_2_6_bounds := by
  have caps : case_1_2_2_6_bounds.all (WheelWeightedCover.commonBound case_1_2_2_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_6 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_6_weights case_1_2_2_6_fixed case_1_2_2_6_bounds a case_1_2_2_6_checked
  intro z membership
  simp only [case_1_2_2_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_6

private def case_1_2_2_7_weights : WheelWeightedCover.Points := [(3,1),(5,1),(6,1),(8,1),(11,1),(14,1),(15,1),(20,1),(21,1),(24,1),(26,2),(33,1),(35,2),(36,2),(38,2),(39,1),(41,2),(45,2),(48,2),(50,2),(53,2),(54,2),(56,2),(59,2),(60,2),(63,1),(66,1),(68,2),(69,1),(71,1),(74,1),(75,1),(78,1),(80,1),(81,1),(83,1),(89,1),(90,1)]
private def case_1_2_2_7_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,7)]
private def case_1_2_2_7_bounds : List (Nat × Nat) := [(13,6),(17,5),(19,5),(23,4),(29,3),(31,3),(37,3),(41,3),(43,3),(47,3),(53,3),(59,2),(61,2),(67,2),(71,2),(73,2)]
private theorem case_1_2_2_7_small : WheelWeightedCover.mass case_1_2_2_7_weights < 64 := by decide
private theorem case_1_2_2_7_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (13,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 13 6 64
    14613371286653502513412 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (17,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 17 5 64
    241456647998765295345450893506 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (19,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 19 5 64
    989088172336068541437058909225090 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (23,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 23 4 64
    21952201004578615935901291235614927892545 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (29,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 29 3 64
    11879049802778873054560227173892291528262687404160 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (31,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 31 3 64
    49018950481287239706116060851483509889222660248047680 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (37,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 37 3 64
    213941711668261104206518683454033193215861236493699741964944281793 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (41,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 41 3 64
    1822930707774831379036093940005530061471498353608779465040986907206746178 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (43,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 43 3 64
    227952179374786935908536089996058902895169457269213385189749203294891810816 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (47,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 47 3 64
    3794745811675798003251586252300871928372436140927852848262507229961190957627736192 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (53,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 53 3 64
    4075066602936067152134480287483281906850932835010413085069965177936509025606082432858849410 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (59,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 59 2 64
    280037512354968022500294190428640518651114598600020915171446764071908562677652071582686192360132706434 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (61,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 61 2 64
    4770477401296861099118529962522531265497373828584623237807209188311673256499074261848715157706192454454349824 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 67 2 64
    161391233041549082918529501209308336852094847688249944403105019713657807516522089788002527740544456235970816671708614784 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 71 2 64
    43629855331389449079909328859664097937011561170490248722731223593130495879404065346198382251044800082390174530730001068195841 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_7_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_7_weights 73 2 64
    173335485737882318172730795837802395562714328772159026196877705012006962233731005505344598763738679875012101827175275887277117504 (by decide) case_1_2_2_7_small (by decide) (by decide)
private theorem case_1_2_2_7_checked : WheelWeightedCover.valid
    case_1_2_2_7_weights case_1_2_2_7_fixed case_1_2_2_7_bounds := by
  have caps : case_1_2_2_7_bounds.all (WheelWeightedCover.commonBound case_1_2_2_7_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_7_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_7 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 7) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_7_weights case_1_2_2_7_fixed case_1_2_2_7_bounds a case_1_2_2_7_checked
  intro z membership
  simp only [case_1_2_2_7_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_7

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

private def case_1_2_2_9_weights : WheelWeightedCover.Points := [(3,2),(5,1),(6,3),(8,2),(11,2),(14,2),(15,1),(18,3),(21,3),(24,3),(26,3),(29,3),(33,3),(35,3),(36,4),(38,3),(39,3),(41,3),(45,4),(48,4),(50,3),(54,4),(56,4),(59,3),(60,3),(63,3),(66,3),(68,3),(69,3),(71,3),(74,2),(78,2),(80,3),(81,2),(83,2),(84,2),(89,1),(90,1),(95,1)]
private def case_1_2_2_9_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,9)]
private def case_1_2_2_9_bounds : List (Nat × Nat) := [(13,12),(17,9),(19,9),(23,7),(29,6),(31,6),(37,6),(41,6),(43,6),(47,6),(53,6),(59,6),(61,5),(67,4),(71,4),(73,4)]
private theorem case_1_2_2_9_small : WheelWeightedCover.mass case_1_2_2_9_weights < 128 := by decide
private theorem case_1_2_2_9_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 13 12 128
    79189447141480849190601352 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (17,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 17 9 128
    41783670386178550426954599980139651 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 19 9 128
    599518215596632561117869507670064628100 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 23 7 128
    160570941128153334165235661676608332624532980099 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 29 6 128
    3169489249773415689127007992046714383299472107344473686403 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 31 6 128
    77535563855855808963477271491704662867114556774661765552210304 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 37 6 128
    29118975196977668610151779397476697370233047444391182919253269021383559528834 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 41 6 128
    3976757983863760906368357689531665513099487548818657143292506234963298938036624064771 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 43 6 128
    1247239555774817369002637876487284052940581762629227480524542257501479573320926597545984 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 47 6 128
    267002486136784303024300971609024245052178306343059370836282629386213137585764141248177240015488 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 53 6 128
    6881055784422757397949933679594956754924862361405223327889183922254892276044239525033427255110763777360384 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 59 6 128
    40350116970502102424108927259919440758812912771604103135042128220363260691540174059970331718386669510686365141761524099 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 61 5 128
    8186517157848555619922621598786763817154404352642564154661328037395619691692736986868037007530006210807784263787215583086428160 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 67 4 128
    35725594011868457079724709610707868869255240837789602812325486681707545201854238053197713320029293791952653848286295149697846080129575469440 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 71 4 128
    75507328786362073964999462720331820728163086830949827501008671286425360640248282790897856631934137093409814415334685268431741153207706874930003971 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 73 4 128
    1227596985289839563328911135773070013901968930352980245883735271707336599012393206364017182478845992694554333157649073084768013748493778613008752181504 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_checked : WheelWeightedCover.valid
    case_1_2_2_9_weights case_1_2_2_9_fixed case_1_2_2_9_bounds := by
  have caps : case_1_2_2_9_bounds.all (WheelWeightedCover.commonBound case_1_2_2_9_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_9 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 9) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_9_weights case_1_2_2_9_fixed case_1_2_2_9_bounds a case_1_2_2_9_checked
  intro z membership
  simp only [case_1_2_2_9_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_9

private def case_1_2_2_10_weights : WheelWeightedCover.Points := [(3,1),(5,1),(6,1),(8,1),(11,1),(14,1),(15,1),(18,1),(20,2),(24,1),(26,2),(29,2),(33,1),(35,2),(36,2),(38,2),(39,1),(41,2),(45,2),(48,2),(50,2),(53,2),(56,2),(59,2),(60,2),(66,1),(68,2),(69,1),(71,2),(74,1),(75,1),(78,1),(80,2),(81,1),(83,1),(84,1),(89,1)]
private def case_1_2_2_10_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,10)]
private def case_1_2_2_10_bounds : List (Nat × Nat) := [(13,6),(17,5),(19,5),(23,4),(29,3),(31,4),(37,3),(41,3),(43,3),(47,3),(53,3),(59,2),(61,3),(67,2),(71,2),(73,2)]
private theorem case_1_2_2_10_small : WheelWeightedCover.mass case_1_2_2_10_weights < 64 := by decide
private theorem case_1_2_2_10_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (13,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 13 6 64
    9817217550550602109188 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (17,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 17 5 64
    320684819957762598677194752258 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (19,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 19 5 64
    1313448269669469045669443329601730 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (23,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 23 4 64
    21783389368563120817669388709885754753089 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (29,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 29 3 64
    11967539165087419398704960580077395787641287618690 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (31,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 31 4 64
    96535291713498017872456217832614586753710898968530944 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (37,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 37 3 64
    213967422677017138445235561457411868338040730953660973883897155777 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (41,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 41 3 64
    1850537693161993635766218989972580520204438210334155913751592384357208130 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (43,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 43 3 64
    341030398260590199789575343340430675315936586354773769088425416678206611456 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (47,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 47 3 64
    3794282643318855478456960490579741076738039994701133658558864385300051207016677504 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (53,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 53 3 64
    4075066602936067152134473547496615217318595115332136531791162968265586028543230207777832962 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (59,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 59 2 64
    279969160769818553377657549734043092983447311957273678154470878526383252648802615486920807573480538242 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (61,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 61 3 64
    4770477401228509513969060839885890570899948160917336693115741542499745803884069415447642482151492445387620352 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 67 2 64
    161390617385202264254723457764157302985492502622726417712833546476905843774132815306575350519727765406112717750766145664 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 71 2 64
    43629855330773792733090665053620652785977694568145183199204533321657259127440322957272349946820362215745616856927637137260546 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 73 2 64
    346627341620432631240034863682939083582340612116545217079509152110149320734830643202954073112963943185063844194499775398242684992 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_checked : WheelWeightedCover.valid
    case_1_2_2_10_weights case_1_2_2_10_fixed case_1_2_2_10_bounds := by
  have caps : case_1_2_2_10_bounds.all (WheelWeightedCover.commonBound case_1_2_2_10_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_10 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 10) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_10_weights case_1_2_2_10_fixed case_1_2_2_10_bounds a case_1_2_2_10_checked
  intro z membership
  simp only [case_1_2_2_10_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_10

private def case_1_2_3_weights : WheelWeightedCover.Points := [(5,3),(6,2),(8,2),(9,4),(11,3),(14,2),(15,4),(18,2),(20,4),(21,5),(23,4),(26,4),(29,5),(30,4),(33,6),(35,6),(36,5),(39,6),(41,6),(44,6),(48,6),(50,6),(51,6),(53,6),(54,6),(56,6),(60,5),(63,5),(65,6),(68,5),(69,5),(71,5),(74,2),(75,4),(78,3),(81,3),(83,5),(84,3),(86,2),(89,4),(93,2),(95,4)]
private def case_1_2_3_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,3)]
private def case_1_2_3_bounds : List (Nat × Nat) := [(11,20),(13,19),(17,15),(19,13),(23,12),(29,11),(31,10),(37,9),(41,10),(43,9),(47,10),(53,9),(59,9),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_2_3_small : WheelWeightedCover.mass case_1_2_3_weights < 256 := by decide
private theorem case_1_2_3_cap11 : WheelWeightedCover.commonBound
    case_1_2_3_weights (11,20) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 11 20 256
    20646538197759960562733327 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap13 : WheelWeightedCover.commonBound
    case_1_2_3_weights (13,19) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 13 19 256
    480955506559599744027284604947 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap17 : WheelWeightedCover.commonBound
    case_1_2_3_weights (17,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 17 15 256
    5116271390702253765628282268791299837707 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap19 : WheelWeightedCover.commonBound
    case_1_2_3_weights (19,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 19 13 256
    268397049704139887525300703226943798656895492 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap23 : WheelWeightedCover.commonBound
    case_1_2_3_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 23 12 256
    483032171577375161672002288681823836404197988846207497 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap29 : WheelWeightedCover.commonBound
    case_1_2_3_weights (29,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 29 11 256
    54554664431441250393566650421663820258500322065789925025933263700997 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap31 : WheelWeightedCover.commonBound
    case_1_2_3_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 31 10 256
    7136406145485768616291586501349566047570105714598344126655428197467424002 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap37 : WheelWeightedCover.commonBound
    case_1_2_3_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 37 9 256
    2498310316591967049979272117458683244561252898388611931081294974376149991946544176563202 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap41 : WheelWeightedCover.commonBound
    case_1_2_3_weights (41,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 41 10 256
    6458023688359674926703282921590943834241436044553444469767569660991635061882161794288248546329862 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap43 : WheelWeightedCover.commonBound
    case_1_2_3_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 43 9 256
    4932044225917766741015893087677738313319699986231228679187845432459262015729497436032327244551554562 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap47 : WheelWeightedCover.commonBound
    case_1_2_3_weights (47,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 47 10 256
    1202508846910203502777300097468870882885995045902285682385202903289724670141942075506639504164446344118116813312 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap53 : WheelWeightedCover.commonBound
    case_1_2_3_weights (53,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 53 9 256
    3981829548422050278660832642048269087792098442625850166380619284673583932783874519256998168430466419204106120076268939511302 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap59 : WheelWeightedCover.commonBound
    case_1_2_3_weights (59,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 59 9 256
    4361099149788065896227387865023436676246418586344590851804628685587732137565107971760840530734256919256525747553257708707058160293119232 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap61 : WheelWeightedCover.commonBound
    case_1_2_3_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 61 7 256
    15608742755941060306696052045193219393766427389571274340638386372163180530742641078170104190056689013012070622713773100873669902095515389077553152 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap67 : WheelWeightedCover.commonBound
    case_1_2_3_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 67 6 256
    20594654851656069579051244512726621911785676451187366100756120315206715627238489277837606733305231940347346707564654224802192928296082987917430652639549654272 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap71 : WheelWeightedCover.commonBound
    case_1_2_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 71 6 256
    73998134113241148956123806953470274127415400113615601232428593759075624842091348118246070482874403443866521682674493988454831729852544453134204483671121548864024215557 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_cap73 : WheelWeightedCover.commonBound
    case_1_2_3_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_3_weights 73 6 256
    4830745901905686172018145987471937650647786577533157363922776492908158003486792622018360454297886096856523386561035287750318121957287390733937247142443140989461366420275712 (by decide) case_1_2_3_small (by decide) (by decide)
private theorem case_1_2_3_checked : WheelWeightedCover.valid
    case_1_2_3_weights case_1_2_3_fixed case_1_2_3_bounds := by
  have caps : case_1_2_3_bounds.all (WheelWeightedCover.commonBound case_1_2_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_3 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_3_weights case_1_2_3_fixed case_1_2_3_bounds a case_1_2_3_checked
  intro z membership
  simp only [case_1_2_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_2_3

private def case_1_2_4_weights : WheelWeightedCover.Points := [(3,13),(5,13),(6,13),(8,12),(9,14),(14,15),(15,13),(20,17),(21,19),(23,20),(24,19),(26,20),(29,22),(30,22),(33,23),(35,25),(36,24),(38,25),(41,25),(44,25),(45,25),(48,24),(50,24),(51,25),(54,11),(56,21),(59,22),(63,20),(65,19),(66,17),(68,18),(69,17),(71,16),(75,13),(78,12),(80,11),(83,13),(84,10),(86,12),(89,2),(90,4),(93,5)]
private def case_1_2_4_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,4)]
private def case_1_2_4_bounds : List (Nat × Nat) := [(11,80),(13,65),(17,58),(19,58),(23,48),(29,44),(31,42),(37,40),(41,38),(43,37),(47,37),(53,35),(59,32),(61,30),(67,25),(71,25),(73,25)]
private theorem case_1_2_4_small : WheelWeightedCover.mass case_1_2_4_weights < 1024 := by decide
private theorem case_1_2_4_cap11 : WheelWeightedCover.commonBound
    case_1_2_4_weights (11,80) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 11 80 1024
    62184299625874406495602287394881 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap13 : WheelWeightedCover.commonBound
    case_1_2_4_weights (13,65) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 13 65 1024
    71862758930463140650592421202990497843 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap17 : WheelWeightedCover.commonBound
    case_1_2_4_weights (17,58) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 17 58 1024
    83367045848864497157624190382425711685997686741035 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap19 : WheelWeightedCover.commonBound
    case_1_2_4_weights (19,58) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 19 58 1024
    52148301774756440601315954662484159416134111416409932825 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap23 : WheelWeightedCover.commonBound
    case_1_2_4_weights (23,48) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 23 48 1024
    72533898766342949184003540964668300726606256650960439173899079409701 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap29 : WheelWeightedCover.commonBound
    case_1_2_4_weights (29,44) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 29 44 1024
    23351922219758568849956341598180864263736787748021085390524556051506104819999685259286 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap31 : WheelWeightedCover.commonBound
    case_1_2_4_weights (31,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 31 42 1024
    44858606437385319689160686402412440266975622154124743939203807038775032887212690459589627909 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap37 : WheelWeightedCover.commonBound
    case_1_2_4_weights (37,40) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 37 40 1024
    56422395338230740143164630108640618491996762469892653489185734741473237901702635664777213923174555323558041600 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap41 : WheelWeightedCover.commonBound
    case_1_2_4_weights (41,38) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 41 38 1024
    27800606912257225483036498852648132820435066629686725005321704539087178120686036753371626277575146262243559765933306905 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap43 : WheelWeightedCover.commonBound
    case_1_2_4_weights (43,37) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 43 37 1024
    92581404940642078780333893998653593608227368095584233683370560517671433519641515079830710718392277219640430903297482528154636 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap47 : WheelWeightedCover.commonBound
    case_1_2_4_weights (47,37) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 47 37 1024
    14958411937443919552972279683963955685362539600265768931962795154708767220724707093267390005232916895961754646093399830454976398515756883968 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap53 : WheelWeightedCover.commonBound
    case_1_2_4_weights (53,35) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 53 35 1024
    83877361011652704557556639118465034614962805927558233887713711059998342019573059383859704777202661176566945391663298801962223682102203714402721895494462464 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap59 : WheelWeightedCover.commonBound
    case_1_2_4_weights (59,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 59 32 1024
    79253250511693844254561826586197071902534822147101593766172572279599719820378643318862006253895053084777475624448293705108878499574135239329935687266458158635372150521878 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap61 : WheelWeightedCover.commonBound
    case_1_2_4_weights (61,30) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 61 30 1024
    89149748629430833604733856951051616939980096423368427420445794208745191274787719565145547841666718165589845287386673522783206450008285954044998567543786951517536066026897443651584 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap67 : WheelWeightedCover.commonBound
    case_1_2_4_weights (67,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 67 25 1024
    81417884395851412294088580426994726122406785028792270503186890362205226671720979617943092980804096652753892882214275169374034109474397458696139051440081560676543585044345651386457755120648634323978240 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap71 : WheelWeightedCover.commonBound
    case_1_2_4_weights (71,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 71 25 1024
    87416771226649090085454731175189351497360843031430668539016653873467849034519804161719561562573960320015947024389102558830063272841965496088724841549295406590230483155608086931405077351681678952820704569982992 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap73 : WheelWeightedCover.commonBound
    case_1_2_4_weights (73,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 73 25 1024
    86182154027739778191726463695839203245728264690297911944688373332531981083852406709314474249933571758863208977686648308112669208050284284458982205918776989835998460480117697670856150666051568665430272762561885634560 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_checked : WheelWeightedCover.valid
    case_1_2_4_weights case_1_2_4_fixed case_1_2_4_bounds := by
  have caps : case_1_2_4_bounds.all (WheelWeightedCover.commonBound case_1_2_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_4 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_4_weights case_1_2_4_fixed case_1_2_4_bounds a case_1_2_4_checked
  intro z membership
  simp only [case_1_2_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_2_4

private def case_1_2_5_weights : WheelWeightedCover.Points := [(3,3),(6,2),(8,2),(9,3),(11,3),(14,3),(15,4),(18,2),(20,3),(21,4),(23,4),(24,3),(29,5),(30,4),(35,4),(36,4),(38,5),(39,6),(41,5),(44,5),(45,6),(48,5),(50,5),(51,6),(53,6),(56,5),(59,5),(60,4),(63,4),(65,5),(66,4),(69,4),(71,5),(74,3),(78,3),(80,3),(81,3),(83,4),(84,2),(86,2),(90,2),(93,3),(95,3)]
private def case_1_2_5_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,5)]
private def case_1_2_5_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,11),(29,9),(31,9),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_2_5_small : WheelWeightedCover.mass case_1_2_5_weights < 256 := by decide
private theorem case_1_2_5_cap11 : WheelWeightedCover.commonBound
    case_1_2_5_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 11 18 256
    10946778850525696661983756 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap13 : WheelWeightedCover.commonBound
    case_1_2_5_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 13 16 256
    1034618130296752348750020545806 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap17 : WheelWeightedCover.commonBound
    case_1_2_5_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 17 13 256
    2397994947185553059724523547674949585926 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap19 : WheelWeightedCover.commonBound
    case_1_2_5_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 19 12 256
    156977713722824984337597066021497750267103496 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap23 : WheelWeightedCover.commonBound
    case_1_2_5_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 23 11 256
    578811675648477261419979524955765181945593821850633736 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap29 : WheelWeightedCover.commonBound
    case_1_2_5_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 29 9 256
    54447284029341323685702015246843105137215131102578612215371067033861 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap31 : WheelWeightedCover.commonBound
    case_1_2_5_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 31 9 256
    7129692695869388621477606100120992930845534289658471810319063149975897091 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap37 : WheelWeightedCover.commonBound
    case_1_2_5_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 37 9 256
    1997101564423026255264165631160959909362662736233828518628902822791117805138057827321091 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap41 : WheelWeightedCover.commonBound
    case_1_2_5_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 41 9 256
    6483217748813740774008697706759018445423953336545078346149302443172549849797294977352511059526661 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap43 : WheelWeightedCover.commonBound
    case_1_2_5_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 43 8 256
    3836283039834661012316336391850831136932755986525714929082027325161150776476407723026634815410930946 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap47 : WheelWeightedCover.commonBound
    case_1_2_5_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 47 8 256
    1817817900713832599825220067588133707373794170516814454512148666520915563142889511359702928517982596387609511936 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap53 : WheelWeightedCover.commonBound
    case_1_2_5_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 53 8 256
    3979247259141971255758059160913390208636323338701202004387227336970565665391246602548655514502501988035600854220725676933126 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap59 : WheelWeightedCover.commonBound
    case_1_2_5_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 59 7 256
    3634193881419797523832154096172110074384670271112012726835127571594431395578800744502687491190522390335367481612348071390758089147810821 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap61 : WheelWeightedCover.commonBound
    case_1_2_5_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 61 7 256
    12547965856271522030215358263899217098575654952518480092337366504995414680376669340706026120306593317714141201357971508814744470231247273939173376 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap67 : WheelWeightedCover.commonBound
    case_1_2_5_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 67 6 256
    3531938605634210151677123913493547622609734103005920155544550495161701863377139238132451772621834937039737637095496415889431526511501036064713917093860042080256 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap71 : WheelWeightedCover.commonBound
    case_1_2_5_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 71 6 256
    58968166419775189262984442005065614914124516678740984699298378985888372699079189190984968213352690783789306288505964575288915812946076245346743505256911307936320454661 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap73 : WheelWeightedCover.commonBound
    case_1_2_5_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 73 6 256
    4830730871937992706058452848106989245988573286649722489306243362693384816234649609859433193195616575143863309345647396131079850286929846252137134805277472671075894860710656 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_checked : WheelWeightedCover.valid
    case_1_2_5_weights case_1_2_5_fixed case_1_2_5_bounds := by
  have caps : case_1_2_5_bounds.all (WheelWeightedCover.commonBound case_1_2_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_5_weights case_1_2_5_fixed case_1_2_5_bounds a case_1_2_5_checked
  intro z membership
  simp only [case_1_2_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_2_5

private def case_1_2_6_weights : WheelWeightedCover.Points := [(3,2),(5,1),(8,2),(9,2),(11,2),(14,2),(15,3),(18,3),(21,3),(23,3),(24,3),(26,3),(29,3),(30,3),(33,3),(35,4),(36,4),(38,4),(39,4),(44,4),(45,4),(50,4),(51,4),(53,4),(54,4),(56,3),(59,3),(60,3),(63,3),(65,3),(66,3),(68,3),(71,3),(74,3),(75,2),(78,2),(80,2),(81,2),(84,1),(86,2),(93,1),(95,1)]
private def case_1_2_6_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,6)]
private def case_1_2_6_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,9),(19,8),(23,8),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,6),(59,6),(61,4),(67,4),(71,5),(73,4)]
private theorem case_1_2_6_small : WheelWeightedCover.mass case_1_2_6_weights < 128 := by decide
private theorem case_1_2_6_cap11 : WheelWeightedCover.commonBound
    case_1_2_6_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 11 12 128
    11898949352076181931532 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap13 : WheelWeightedCover.commonBound
    case_1_2_6_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 13 12 128
    156566602699018367769150604 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap17 : WheelWeightedCover.commonBound
    case_1_2_6_weights (17,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 17 9 128
    41783360881830656852777759529895047 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap19 : WheelWeightedCover.commonBound
    case_1_2_6_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 19 8 128
    685923470698902627061306699404833587717 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap23 : WheelWeightedCover.commonBound
    case_1_2_6_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 23 8 128
    161104797629573110964550573547535985269408842243 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap29 : WheelWeightedCover.commonBound
    case_1_2_6_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 29 7 128
    203245882807504470065392386838865967866185235208251396637443 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap31 : WheelWeightedCover.commonBound
    case_1_2_6_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 31 7 128
    5013948017506857465553809662263229987397218930890575815595065729 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap37 : WheelWeightedCover.commonBound
    case_1_2_6_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 37 6 128
    29175514222175673722219372458955576897331632401610374007174858244051796296451 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap41 : WheelWeightedCover.commonBound
    case_1_2_6_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 41 6 128
    3976876555020565898635878524584746746437260825108712679196943832369934792326815694848 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap43 : WheelWeightedCover.commonBound
    case_1_2_6_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 43 6 128
    248723039916332344331863927754101795657984401658558038980374835371075305797807096529410 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap47 : WheelWeightedCover.commonBound
    case_1_2_6_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 47 6 128
    8813032448013612141476035816742144206754030170492091910732016564414037483910393068330108430844032 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap53 : WheelWeightedCover.commonBound
    case_1_2_6_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 53 6 128
    1183445285851145984327344153231763602645767847808722480768364252637963655129457481520350193469988767503745540 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap59 : WheelWeightedCover.commonBound
    case_1_2_6_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 59 6 128
    30263222624662518059074019091837116799845637774272447394308071347786303293423756267909688455784506332465632409737494915 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap61 : WheelWeightedCover.commonBound
    case_1_2_6_weights (61,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 61 4 128
    8186517147761661274083037233751855649072080393675289156887987702670764274682474140102937874635266040565863727874544510370365440 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap67 : WheelWeightedCover.commonBound
    case_1_2_6_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 67 4 128
    36004700081997970125685563058591023026082004212125450623514611643195137321195124289131336665313690805174344318095240676752524274219932975488 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap71 : WheelWeightedCover.commonBound
    case_1_2_6_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 71 5 128
    585363857884330541354175166149277273350888233753894216236715444541400396166027248896746085903695875182593933571824201402244725046886001492885507 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap73 : WheelWeightedCover.commonBound
    case_1_2_6_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 73 4 128
    1227522063324911085585487490485515831358514118154383049950450499751494715052149124108475181368299962253313271378854026219551340234254138935940713841024 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_checked : WheelWeightedCover.valid
    case_1_2_6_weights case_1_2_6_fixed case_1_2_6_bounds := by
  have caps : case_1_2_6_bounds.all (WheelWeightedCover.commonBound case_1_2_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_6 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_6_weights case_1_2_6_fixed case_1_2_6_bounds a case_1_2_6_checked
  intro z membership
  simp only [case_1_2_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_2_6

end WheelWeighted73
