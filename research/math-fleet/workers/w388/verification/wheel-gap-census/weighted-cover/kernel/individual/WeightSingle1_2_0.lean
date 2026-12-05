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

end WheelWeighted73
