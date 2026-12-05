prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_1_0_weights : WheelWeightedCover.Points := [(2,2),(4,1),(5,1),(8,2),(10,2),(13,1),(17,2),(19,2),(20,3),(22,2),(23,2),(25,2),(29,2),(32,3),(34,3),(37,3),(38,4),(40,2),(43,3),(44,4),(47,3),(50,4),(52,4),(53,4),(55,3),(58,4),(59,4),(62,4),(64,3),(65,3),(67,2),(68,3),(73,2),(74,3),(79,2),(80,3),(82,2),(83,2),(85,1),(88,2),(89,2),(92,2),(94,2),(95,1)]
private def case_0_1_0_fixed : List (Nat × Nat) := [(3,0),(5,1),(7,0)]
private def case_0_1_0_bounds : List (Nat × Nat) := [(11,12),(13,10),(17,10),(19,8),(23,8),(29,6),(31,6),(37,6),(41,6),(43,6),(47,5),(53,5),(59,5),(61,5),(67,4),(71,4),(73,4)]
private theorem case_0_1_0_small : WheelWeightedCover.mass case_0_1_0_weights < 128 := by decide
private theorem case_0_1_0_cap11 : WheelWeightedCover.commonBound
    case_0_1_0_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 11 12 128
    13079612476061707797643 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap13 : WheelWeightedCover.commonBound
    case_0_1_0_weights (13,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 13 10 128
    175457212329759782746572040 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap17 : WheelWeightedCover.commonBound
    case_0_1_0_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 17 10 128
    31358207239285388529454094814937609 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap19 : WheelWeightedCover.commonBound
    case_0_1_0_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 19 8 128
    430690925058103731301059220092584330119 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap23 : WheelWeightedCover.commonBound
    case_0_1_0_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 23 8 128
    115261478039752072525059051942894966478574027140 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap29 : WheelWeightedCover.commonBound
    case_0_1_0_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 29 6 128
    803221487876123040735145307155827887519780465605466981126 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap31 : WheelWeightedCover.commonBound
    case_0_1_0_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 31 6 128
    3317126578044798854889840009606591084117087935781746258680578692 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap37 : WheelWeightedCover.commonBound
    case_0_1_0_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 37 6 128
    14475336371478138991435257457557333361001355278253892288186539352201472541190 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap41 : WheelWeightedCover.commonBound
    case_0_1_0_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 41 6 128
    3931583292220750055949834311144793400276618880903076874411905693179567730394788872450 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap43 : WheelWeightedCover.commonBound
    case_0_1_0_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 43 6 128
    31836488639853582177054666819582064249407376352089510798982804326243614927264684401820163 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap47 : WheelWeightedCover.commonBound
    case_0_1_0_weights (47,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 47 5 128
    135597400959264831114569113624845064319495089366025803393948044599895461992086436006531602350213 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap53 : WheelWeightedCover.commonBound
    case_0_1_0_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 53 5 128
    150315899295270165056327104915713900317279971595147382020889876355967788551951361409507739150897687315915816964 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap59 : WheelWeightedCover.commonBound
    case_0_1_0_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 59 5 128
    661056205221675354056169093674938560517860755426485947670455798498452428911470938466332378452558018019147964029476070785028 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap61 : WheelWeightedCover.commonBound
    case_0_1_0_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 61 5 128
    85276220210373496019901328521869631658553660174847132374028207642056390864175582858432999145883561266582069741966172725740032 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap67 : WheelWeightedCover.commonBound
    case_0_1_0_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 67 4 128
    281286763753345566594949700167185441280738096149623467041372365125525978109500098524195621484719513364705141103403074961535264290569748866 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap71 : WheelWeightedCover.commonBound
    case_0_1_0_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 71 4 128
    588376717039680257893074666580638738483761047861474501299069866770506478643375340635952651950198110577316252109675356415701574259210762873536512 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap73 : WheelWeightedCover.commonBound
    case_0_1_0_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 73 4 128
    588376717039680257893074666580638738483761047861474501299069866770506478643375340635952651949818142987594907257837385522476415379907798775136642 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_checked : WheelWeightedCover.valid
    case_0_1_0_weights case_0_1_0_fixed case_0_1_0_bounds := by
  have caps : case_0_1_0_bounds.all (WheelWeightedCover.commonBound case_0_1_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_1_0 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_1_0_weights case_0_1_0_fixed case_0_1_0_bounds a case_0_1_0_checked
  intro z membership
  simp only [case_0_1_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_1_0

end WheelWeighted73
