prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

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

end WheelWeighted73
