prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_3_2_weights : WheelWeightedCover.Points := [(4,1),(5,1),(7,1),(10,1),(11,1),(14,1),(17,1),(19,1),(20,1),(22,1),(25,1),(26,1),(29,1),(31,2),(32,2),(34,2),(35,2),(40,2),(41,2),(46,2),(47,2),(49,2),(50,2),(52,2),(55,2),(56,2),(59,1),(61,2),(62,2),(64,2),(67,2),(70,2),(71,1),(74,1),(76,1),(77,1),(80,1),(82,1),(85,1),(89,1),(91,1),(92,1),(94,1),(95,1)]
private def case_0_3_2_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,2)]
private def case_0_3_2_bounds : List (Nat × Nat) := [(11,7),(13,6),(17,4),(19,5),(23,4),(29,4),(31,4),(37,3),(41,3),(43,3),(47,3),(53,3),(59,3),(61,3),(67,2),(71,2),(73,2)]
private theorem case_0_3_2_small : WheelWeightedCover.mass case_0_3_2_weights < 64 := by decide
private theorem case_0_3_2_cap11 : WheelWeightedCover.commonBound
    case_0_3_2_weights (11,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 11 7 64
    4703759539925172677 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap13 : WheelWeightedCover.commonBound
    case_0_3_2_weights (13,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 13 6 64
    19264274659435397271812 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap17 : WheelWeightedCover.commonBound
    case_0_3_2_weights (17,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 17 4 64
    321943009507967274243536204036 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap19 : WheelWeightedCover.commonBound
    case_0_3_2_weights (19,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 19 5 64
    994079547788117722951834210676867 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap23 : WheelWeightedCover.commonBound
    case_0_3_2_weights (23,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 23 4 64
    11061857463635706194702456389390560145667 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap29 : WheelWeightedCover.commonBound
    case_0_3_2_weights (29,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 29 4 64
    17813501461369778396333020986897814216460970504257 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap31 : WheelWeightedCover.commonBound
    case_0_3_2_weights (31,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 31 4 64
    4645757194345982604878369240109807420097171023926407364 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap37 : WheelWeightedCover.commonBound
    case_0_3_2_weights (37,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 37 3 64
    3368958363240821229110138823916855874764191819410681879524544513 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap41 : WheelWeightedCover.commonBound
    case_0_3_2_weights (41,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 41 3 64
    3561301225244572758731722834702894791531967080221125345928145268319191043 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap43 : WheelWeightedCover.commonBound
    case_0_3_2_weights (43,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 43 3 64
    7466723309482194562585569779986567546260234011175966405845484817982520295424 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap47 : WheelWeightedCover.commonBound
    case_0_3_2_weights (47,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 47 3 64
    244760399359821202474368160948570645461159345320682179716758361769334021108372348995 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap53 : WheelWeightedCover.commonBound
    case_0_3_2_weights (53,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 53 3 64
    16691536463243224200487690507327292790070217142724723936149387891897945862325783961025443799040 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap59 : WheelWeightedCover.commonBound
    case_0_3_2_weights (59,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 59 3 64
    284342610913328013411649482662869457002238074647771518006921305006846345692021170066418772695249854465 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap61 : WheelWeightedCover.commonBound
    case_0_3_2_weights (61,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 61 3 64
    36696262198452057513786545974316053922201935132675749559423814520550073299094771914548388427135171711991938 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap67 : WheelWeightedCover.commonBound
    case_0_3_2_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 67 2 64
    78823552303773898915466178192639060868543298141939745663783778197385505216103146515539217808675031779298577620664322 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap71 : WheelWeightedCover.commonBound
    case_0_3_2_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 71 2 64
    5415391154407564770186581349673302560561924861358277680309885321826568345185844193092999559161496264039804960238410769128226817 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap73 : WheelWeightedCover.commonBound
    case_0_3_2_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 73 2 64
    178707247036958493493837467858616034025339242072346813628464859110240400083037445633068756189537374236872096632789523779438248000 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_checked : WheelWeightedCover.valid
    case_0_3_2_weights case_0_3_2_fixed case_0_3_2_bounds := by
  have caps : case_0_3_2_bounds.all (WheelWeightedCover.commonBound case_0_3_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_2 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_2_weights case_0_3_2_fixed case_0_3_2_bounds a case_0_3_2_checked
  intro z membership
  simp only [case_0_3_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_2

end WheelWeighted73
