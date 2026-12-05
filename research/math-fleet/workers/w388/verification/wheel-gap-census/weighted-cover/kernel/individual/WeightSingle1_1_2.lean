prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_1_2_weights : WheelWeightedCover.Points := [(3,3),(5,3),(8,2),(12,2),(14,2),(15,4),(17,3),(18,3),(20,3),(24,3),(27,5),(29,4),(32,4),(33,5),(35,4),(38,4),(39,5),(42,5),(45,6),(47,6),(48,5),(50,5),(53,6),(54,5),(57,5),(59,6),(60,5),(62,4),(63,4),(68,4),(69,5),(74,3),(75,4),(77,4),(78,3),(80,2),(83,4),(84,3),(87,3),(89,3),(90,2),(92,2),(95,3)]
private def case_1_1_2_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,2)]
private def case_1_1_2_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,11),(29,9),(31,9),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_1_2_small : WheelWeightedCover.mass case_1_1_2_weights < 256 := by decide
private theorem case_1_1_2_cap11 : WheelWeightedCover.commonBound
    case_1_1_2_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 11 18 256
    14592279682546805360430601 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap13 : WheelWeightedCover.commonBound
    case_1_1_2_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 13 16 256
    955389967801366542221115592456 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap17 : WheelWeightedCover.commonBound
    case_1_1_2_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 17 13 256
    4439657974647932522397295901181412445191 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap19 : WheelWeightedCover.commonBound
    case_1_1_2_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 19 12 256
    156631646550494613152179699500097263232420876 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap23 : WheelWeightedCover.commonBound
    case_1_1_2_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 23 11 256
    958566799568689132717547761976949169885611132568537351 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap29 : WheelWeightedCover.commonBound
    case_1_1_2_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 29 9 256
    135327543441450483202234184632730878579393907962840132585541117412871 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap31 : WheelWeightedCover.commonBound
    case_1_1_2_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 31 9 256
    3596026370811274752382022409120744299385235199739133003314225071004321796 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap37 : WheelWeightedCover.commonBound
    case_1_1_2_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 37 9 256
    7770824826715222186100414735648963049942416045611663410819014351616104363249180674051 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap41 : WheelWeightedCover.commonBound
    case_1_1_2_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 41 9 256
    58536649757287567906008885273204364710770037473281562542312032627942490504084968724814966753536 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap43 : WheelWeightedCover.commonBound
    case_1_1_2_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 43 8 256
    701569255771416499324719225083567839231670231174068361066152640328188508749803594290103924894374167296 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap47 : WheelWeightedCover.commonBound
    case_1_1_2_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 47 8 256
    18788413453901236412111489746510044204475339020336559794668437480953366682370092365659155723139659972374169606 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap53 : WheelWeightedCover.commonBound
    case_1_1_2_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 53 8 256
    12911447323964136405287779221998323370901093195368401403218601628544601795176933064136738285375151290149925968901476189446 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap59 : WheelWeightedCover.commonBound
    case_1_1_2_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 59 7 256
    930353622811708499054705382714542221465576173758006334262836334587809456033702345321409291719195049273077647891251742198970771989782856966 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap61 : WheelWeightedCover.commonBound
    case_1_1_2_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 61 7 256
    15681909663581615036539491388744491578576194947869739773648888605201549097904425201649291632978989353715916977898819799596053548269408476241069056 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap67 : WheelWeightedCover.commonBound
    case_1_1_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 67 6 256
    210315362239236778729962474560664634274410830034461860594041244049065178854897452645912094786514313746539940720021113668250991942112066951227668999504896 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap71 : WheelWeightedCover.commonBound
    case_1_1_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 71 6 256
    73940547996076551506130001718299379009369806743349934659167572448850667047096086511446352381707312846645323468211760003342315687814498931680876536709469719636859682816 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap73 : WheelWeightedCover.commonBound
    case_1_1_2_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 73 6 256
    73940547996076551506130001718299379009369806743349934659167572448850667047096086511446352381707312846645323449380741391807280709034770519217269731489160213034690675456 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_checked : WheelWeightedCover.valid
    case_1_1_2_weights case_1_1_2_fixed case_1_1_2_bounds := by
  have caps : case_1_1_2_bounds.all (WheelWeightedCover.commonBound case_1_1_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_2 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_2_weights case_1_1_2_fixed case_1_1_2_bounds a case_1_1_2_checked
  intro z membership
  simp only [case_1_1_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_2

end WheelWeighted73
