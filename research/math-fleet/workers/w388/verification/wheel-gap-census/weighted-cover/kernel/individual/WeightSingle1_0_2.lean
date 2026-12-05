prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_0_2_weights : WheelWeightedCover.Points := [(3,1),(6,3),(8,3),(11,3),(12,3),(14,1),(17,3),(18,3),(21,4),(24,4),(26,4),(27,4),(29,4),(32,5),(33,5),(36,4),(38,6),(39,6),(41,5),(42,5),(47,6),(48,6),(53,5),(54,5),(56,6),(57,6),(59,4),(62,5),(63,5),(66,4),(68,4),(69,4),(71,4),(74,4),(77,3),(78,3),(81,1),(83,3),(84,3),(87,3),(89,3),(92,1)]
private def case_1_0_2_fixed : List (Nat × Nat) := [(3,1),(5,0),(7,2)]
private def case_1_0_2_bounds : List (Nat × Nat) := [(11,17),(13,15),(17,13),(19,12),(23,11),(29,10),(31,10),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_0_2_small : WheelWeightedCover.mass case_1_0_2_weights < 256 := by decide
private theorem case_1_0_2_cap11 : WheelWeightedCover.commonBound
    case_1_0_2_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 11 17 256
    20599277278028142855720719 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap13 : WheelWeightedCover.commonBound
    case_1_0_2_weights (13,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 13 15 256
    955391167282093462800801861389 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap17 : WheelWeightedCover.commonBound
    case_1_0_2_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 17 13 256
    2738246160325025993546065896696372266759 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap19 : WheelWeightedCover.commonBound
    case_1_0_2_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 19 12 256
    201666990324452261108596326662635088272623884 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap23 : WheelWeightedCover.commonBound
    case_1_0_2_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 23 11 256
    384630722195523080178763172355553853688991259740998149 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap29 : WheelWeightedCover.commonBound
    case_1_0_2_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 29 10 256
    162815695464587513865624990852156031783949498036806665432248478794759 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap31 : WheelWeightedCover.commonBound
    case_1_0_2_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 31 10 256
    1794562631266505934669319698683754599638501724589084859556697569728203269 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap37 : WheelWeightedCover.commonBound
    case_1_0_2_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 37 9 256
    1989323449098399929147566809652307964528412628763475336460639113603401961297953547486724 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap41 : WheelWeightedCover.commonBound
    case_1_0_2_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 41 9 256
    2186245172954543008064025612682254277062664700536059105180970647511667240147470278565225245640709 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap43 : WheelWeightedCover.commonBound
    case_1_0_2_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 43 8 256
    704301191631583781267852161540854901481913458688616488577952103617364738761899441748609394552388715264 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap47 : WheelWeightedCover.commonBound
    case_1_0_2_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 47 8 256
    2348543705386725942015147151618939780569202919321919279238052537536727121676810355685090117964397455125513734 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap53 : WheelWeightedCover.commonBound
    case_1_0_2_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 53 8 256
    237335521698595573534565968600237979510419008395394843672030783754137295211651936036002433782525161872104162500543749 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap59 : WheelWeightedCover.commonBound
    case_1_0_2_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 59 7 256
    1120785368533834527496780499757848878544702018864456989905135231111382499337202845341208363362589565211514129302394562233588573785062113284 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap61 : WheelWeightedCover.commonBound
    case_1_0_2_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 61 7 256
    48778441884055912449864953496017981376200390681159038689164232599735216969112619149315182785044757413120832583966290255871748521858406918980864 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap67 : WheelWeightedCover.commonBound
    case_1_0_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 67 6 256
    3514776664881055419508069028619883303573461282090418068643996877638874799284578022171940381264448832476357367685011298953932301469950669785479644742014453679104 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap71 : WheelWeightedCover.commonBound
    case_1_0_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 71 6 256
    59198510788893860164629609407604252311634326134925221915411050770652481260382505277384087135969818719170350179899157799256315591491054102656397461752343304620390481924 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap73 : WheelWeightedCover.commonBound
    case_1_0_2_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 73 6 256
    3864596721528047238555516520541394948551238964032569923879150662502289794770820807041471150669058547781182786381682076334790196199566302806548883155469072033306652631368704 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_checked : WheelWeightedCover.valid
    case_1_0_2_weights case_1_0_2_fixed case_1_0_2_bounds := by
  have caps : case_1_0_2_bounds.all (WheelWeightedCover.commonBound case_1_0_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_0_2 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_0_2_weights case_1_0_2_fixed case_1_0_2_bounds a case_1_0_2_checked
  intro z membership
  simp only [case_1_0_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_0_2

end WheelWeighted73
