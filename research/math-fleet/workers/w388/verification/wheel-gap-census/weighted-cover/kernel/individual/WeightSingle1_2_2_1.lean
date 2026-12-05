prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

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

end WheelWeighted73
