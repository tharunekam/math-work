prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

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

end WheelWeighted73
