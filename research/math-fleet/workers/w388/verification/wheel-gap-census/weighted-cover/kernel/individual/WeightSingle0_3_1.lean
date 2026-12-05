prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_3_1_weights : WheelWeightedCover.Points := [(2,2),(4,2),(5,2),(7,3),(10,2),(11,3),(14,2),(16,2),(17,3),(19,3),(20,3),(25,3),(26,3),(31,4),(32,4),(34,4),(35,5),(37,4),(40,4),(41,5),(44,4),(46,5),(47,5),(49,5),(52,4),(55,4),(56,4),(59,2),(61,4),(62,4),(65,3),(67,4),(70,3),(74,2),(76,3),(77,3),(79,3),(80,2),(82,2),(86,2),(89,2),(91,2),(94,1),(95,1)]
private def case_0_3_1_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,1)]
private def case_0_3_1_bounds : List (Nat × Nat) := [(11,15),(13,13),(17,11),(19,9),(23,9),(29,8),(31,8),(37,7),(41,8),(43,7),(47,7),(53,6),(59,6),(61,5),(67,5),(71,5),(73,5)]
private theorem case_0_3_1_small : WheelWeightedCover.mass case_0_3_1_weights < 256 := by decide
private theorem case_0_3_1_cap11 : WheelWeightedCover.commonBound
    case_0_3_1_weights (11,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 11 15 256
    14549870255093492099255822 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap13 : WheelWeightedCover.commonBound
    case_0_3_1_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 13 13 256
    479096145537342157076424362252 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap17 : WheelWeightedCover.commonBound
    case_0_3_1_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 17 11 256
    2053714470722892244085445489952844942087 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap19 : WheelWeightedCover.commonBound
    case_0_3_1_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 19 9 256
    201493107343434514008247693425731300665853447 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap23 : WheelWeightedCover.commonBound
    case_0_3_1_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 23 9 256
    194562439835910859537290465178880395136968086035761157 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap29 : WheelWeightedCover.commonBound
    case_0_3_1_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 29 8 256
    54344026967417429105161390375075443340121282218518311932392576123392 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap31 : WheelWeightedCover.commonBound
    case_0_3_1_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 31 8 256
    7081245883570450731214655930660477251434080254514904337511525700459496712 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap37 : WheelWeightedCover.commonBound
    case_0_3_1_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 37 7 256
    9743788055878882442906557617568587538941304614611911392806969255749301090937068650502 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap41 : WheelWeightedCover.commonBound
    case_0_3_1_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 41 8 256
    8560733830895172052871594488867091222050200915923459593404836802651919213802736594283830525952007 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap43 : WheelWeightedCover.commonBound
    case_0_3_1_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 43 7 256
    2742624042286556905293596081316851444578472232410952086951615173627550709544722609869620100752081922 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap47 : WheelWeightedCover.commonBound
    case_0_3_1_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 47 7 256
    3006189550200001010229069789212604323231921531967552657103407254797672372021850044392703632768100841669649694982 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap53 : WheelWeightedCover.commonBound
    case_0_3_1_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 53 6 256
    676921362476555073316420068450683027817384334237734045781872402977418886205914750766333975477009710424840612813374133419507712 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap59 : WheelWeightedCover.commonBound
    case_0_3_1_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 59 6 256
    2918711752926467782338683489366688136183664984333233155792198751064967204443324391626828933194300407150839921049688120710876491283824642 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap61 : WheelWeightedCover.commonBound
    case_0_3_1_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 61 5 256
    24388663468055442234136510696442601130349059173235071448821061251931506326356527829160533633455061277550809241315474714397537000421736916845572 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap67 : WheelWeightedCover.commonBound
    case_0_3_1_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 67 5 256
    10297197311740261450695362802296503732622839744063164472005996253152382346839947578271609305227225596303997956980280875199148315313808095011804602180804149252 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap71 : WheelWeightedCover.commonBound
    case_0_3_1_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 71 5 256
    11321888174257680162675680566523203572749431938921367785256008685359993005797115072902794186919385132680738521707705689013342321408324640719553651968101795195309932019712 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap73 : WheelWeightedCover.commonBound
    case_0_3_1_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 73 5 256
    11321888174257680162675680566523203572749431938921367785256008685359993005797115072902794186919385132680738521701404163501494506423536012682751232341730846726874305004032 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_checked : WheelWeightedCover.valid
    case_0_3_1_weights case_0_3_1_fixed case_0_3_1_bounds := by
  have caps : case_0_3_1_bounds.all (WheelWeightedCover.commonBound case_0_3_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_1 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_1_weights case_0_3_1_fixed case_0_3_1_bounds a case_0_3_1_checked
  intro z membership
  simp only [case_0_3_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_1

end WheelWeighted73
