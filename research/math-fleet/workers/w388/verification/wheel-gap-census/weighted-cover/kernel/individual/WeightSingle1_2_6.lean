prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_6_weights : WheelWeightedCover.Points := [(3,2),(5,1),(8,2),(9,2),(11,2),(14,2),(15,3),(18,3),(21,3),(23,3),(24,3),(26,3),(29,3),(30,3),(33,3),(35,4),(36,4),(38,4),(39,4),(44,4),(45,4),(50,4),(51,4),(53,4),(54,4),(56,3),(59,3),(60,3),(63,3),(65,3),(66,3),(68,3),(71,3),(74,3),(75,2),(78,2),(80,2),(81,2),(84,1),(86,2),(93,1),(95,1)]
private def case_1_2_6_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,6)]
private def case_1_2_6_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,9),(19,8),(23,8),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,6),(59,6),(61,4),(67,4),(71,5),(73,4)]
private theorem case_1_2_6_small : WheelWeightedCover.mass case_1_2_6_weights < 128 := by decide
private theorem case_1_2_6_cap11 : WheelWeightedCover.commonBound
    case_1_2_6_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 11 12 128
    11898949352076181931532 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap13 : WheelWeightedCover.commonBound
    case_1_2_6_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 13 12 128
    156566602699018367769150604 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap17 : WheelWeightedCover.commonBound
    case_1_2_6_weights (17,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 17 9 128
    41783360881830656852777759529895047 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap19 : WheelWeightedCover.commonBound
    case_1_2_6_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 19 8 128
    685923470698902627061306699404833587717 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap23 : WheelWeightedCover.commonBound
    case_1_2_6_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 23 8 128
    161104797629573110964550573547535985269408842243 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap29 : WheelWeightedCover.commonBound
    case_1_2_6_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 29 7 128
    203245882807504470065392386838865967866185235208251396637443 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap31 : WheelWeightedCover.commonBound
    case_1_2_6_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 31 7 128
    5013948017506857465553809662263229987397218930890575815595065729 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap37 : WheelWeightedCover.commonBound
    case_1_2_6_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 37 6 128
    29175514222175673722219372458955576897331632401610374007174858244051796296451 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap41 : WheelWeightedCover.commonBound
    case_1_2_6_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 41 6 128
    3976876555020565898635878524584746746437260825108712679196943832369934792326815694848 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap43 : WheelWeightedCover.commonBound
    case_1_2_6_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 43 6 128
    248723039916332344331863927754101795657984401658558038980374835371075305797807096529410 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap47 : WheelWeightedCover.commonBound
    case_1_2_6_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 47 6 128
    8813032448013612141476035816742144206754030170492091910732016564414037483910393068330108430844032 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap53 : WheelWeightedCover.commonBound
    case_1_2_6_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 53 6 128
    1183445285851145984327344153231763602645767847808722480768364252637963655129457481520350193469988767503745540 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap59 : WheelWeightedCover.commonBound
    case_1_2_6_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 59 6 128
    30263222624662518059074019091837116799845637774272447394308071347786303293423756267909688455784506332465632409737494915 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap61 : WheelWeightedCover.commonBound
    case_1_2_6_weights (61,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 61 4 128
    8186517147761661274083037233751855649072080393675289156887987702670764274682474140102937874635266040565863727874544510370365440 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap67 : WheelWeightedCover.commonBound
    case_1_2_6_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 67 4 128
    36004700081997970125685563058591023026082004212125450623514611643195137321195124289131336665313690805174344318095240676752524274219932975488 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap71 : WheelWeightedCover.commonBound
    case_1_2_6_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 71 5 128
    585363857884330541354175166149277273350888233753894216236715444541400396166027248896746085903695875182593933571824201402244725046886001492885507 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_cap73 : WheelWeightedCover.commonBound
    case_1_2_6_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_6_weights 73 4 128
    1227522063324911085585487490485515831358514118154383049950450499751494715052149124108475181368299962253313271378854026219551340234254138935940713841024 (by decide) case_1_2_6_small (by decide) (by decide)
private theorem case_1_2_6_checked : WheelWeightedCover.valid
    case_1_2_6_weights case_1_2_6_fixed case_1_2_6_bounds := by
  have caps : case_1_2_6_bounds.all (WheelWeightedCover.commonBound case_1_2_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_6 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_6_weights case_1_2_6_fixed case_1_2_6_bounds a case_1_2_6_checked
  intro z membership
  simp only [case_1_2_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_2_6

end WheelWeighted73
