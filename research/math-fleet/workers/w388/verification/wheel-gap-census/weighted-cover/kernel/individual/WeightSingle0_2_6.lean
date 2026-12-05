prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_2_6_weights : WheelWeightedCover.Points := [(1,1),(4,2),(5,2),(8,3),(10,3),(11,3),(14,2),(16,3),(19,3),(23,3),(25,4),(26,4),(28,4),(29,5),(31,5),(35,5),(38,5),(40,5),(43,6),(44,5),(46,6),(49,7),(50,6),(53,7),(56,7),(58,7),(59,7),(61,7),(64,7),(65,6),(68,6),(70,6),(71,5),(73,6),(74,5),(79,4),(80,4),(85,5),(86,4),(88,4),(89,4),(91,5),(94,4),(95,3)]
private def case_0_2_6_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,6)]
private def case_0_2_6_bounds : List (Nat × Nat) := [(11,23),(13,19),(17,18),(19,16),(23,14),(29,12),(31,11),(37,11),(41,11),(43,10),(47,10),(53,10),(59,9),(61,8),(67,7),(71,7),(73,7)]
private theorem case_0_2_6_small : WheelWeightedCover.mass case_0_2_6_weights < 256 := by decide
private theorem case_0_2_6_cap11 : WheelWeightedCover.commonBound
    case_0_2_6_weights (11,23) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 11 23 256
    18242798246260151275556620 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap13 : WheelWeightedCover.commonBound
    case_0_2_6_weights (13,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 13 19 256
    1271694537616179496514442760975 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap17 : WheelWeightedCover.commonBound
    case_0_2_6_weights (17,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 17 18 256
    3071913541286817360460209566830075841035 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap19 : WheelWeightedCover.commonBound
    case_0_2_6_weights (19,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 19 16 256
    245748538553918593842133052427429514203367435 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap23 : WheelWeightedCover.commonBound
    case_0_2_6_weights (23,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 23 14 256
    1055476095831227440779059194273745371479467206678218505 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap29 : WheelWeightedCover.commonBound
    case_0_2_6_weights (29,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 29 12 256
    216944972813550961648959769175809233720172015413118261835677850733580 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap31 : WheelWeightedCover.commonBound
    case_0_2_6_weights (31,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 31 11 256
    12437244638073853694490323683740591750892482044393024820133718744902534405 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap37 : WheelWeightedCover.commonBound
    case_0_2_6_weights (37,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 37 11 256
    2993690883533274326688969333674878500913465710538869249742294300253667803895785905456645 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap41 : WheelWeightedCover.commonBound
    case_0_2_6_weights (41,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 41 11 256
    10713603310231120291380979280234938750454333006420370360527526329240672421246261347432719385493760 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap43 : WheelWeightedCover.commonBound
    case_0_2_6_weights (43,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 43 10 256
    699930912029217556456745301018190747520865421142455756187224284289221546852175866453001431890788615690 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap47 : WheelWeightedCover.commonBound
    case_0_2_6_weights (47,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 47 10 256
    3607453362662876839873047714324039048458236140766542848348121152498087005727808998653628461541742864171281089540 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap53 : WheelWeightedCover.commonBound
    case_0_2_6_weights (53,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 53 10 256
    15564107667232797937234492030559435897462631800351267583014724892174091341614102603668891582396552764373652415587666624775 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap59 : WheelWeightedCover.commonBound
    case_0_2_6_weights (59,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 59 9 256
    333443806319431582264875812575392259163745159408130057542424017226557335212251405244072228263401743271213158140252228211777419386675884654855 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap61 : WheelWeightedCover.commonBound
    case_0_2_6_weights (61,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 61 8 256
    85693755729022344159105425064732283431976975622903434962347779630827774418251063089873107975383073976535669484674062737164827794496203608031495 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap67 : WheelWeightedCover.commonBound
    case_0_2_6_weights (67,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 67 7 256
    20688247641495686420564707673211601915915080213358982830458706513437253517808895746755746747772414201263886446300360471454186587258360620131041715540855883520 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap71 : WheelWeightedCover.commonBound
    case_0_2_6_weights (71,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 71 7 256
    22644120065529357278573023021707568336581500117153243237668018922332180269992525936303009749137401130733110689131200953749540425805527115352008516941022824439487584928005 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap73 : WheelWeightedCover.commonBound
    case_0_2_6_weights (73,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 73 7 256
    4853316023837102288147762886686691748710240662250196991559212083236731108131943056606545217976540623583812630728489993329367297395678827556782213570296832490464217984402950 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_checked : WheelWeightedCover.valid
    case_0_2_6_weights case_0_2_6_fixed case_0_2_6_bounds := by
  have caps : case_0_2_6_bounds.all (WheelWeightedCover.commonBound case_0_2_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_6 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_6_weights case_0_2_6_fixed case_0_2_6_bounds a case_0_2_6_checked
  intro z membership
  simp only [case_0_2_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_6

end WheelWeighted73
