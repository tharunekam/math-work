prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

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

end WheelWeighted73
