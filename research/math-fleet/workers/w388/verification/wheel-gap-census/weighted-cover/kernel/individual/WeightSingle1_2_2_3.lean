prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_2_3_weights : WheelWeightedCover.Points := [(5,3),(6,4),(8,2),(11,3),(15,2),(18,4),(20,3),(21,4),(24,2),(26,5),(29,4),(33,6),(35,6),(38,5),(39,4),(41,6),(45,4),(48,6),(50,5),(53,6),(54,6),(56,5),(59,5),(60,6),(63,4),(66,4),(68,5),(71,5),(74,4),(75,4),(78,3),(81,4),(83,4),(84,3),(89,2),(90,2),(95,4)]
private def case_1_2_2_3_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,3)]
private def case_1_2_2_3_bounds : List (Nat × Nat) := [(13,16),(17,14),(19,13),(23,12),(29,10),(31,10),(37,9),(41,10),(43,9),(47,10),(53,9),(59,6),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_2_2_3_small : WheelWeightedCover.mass case_1_2_2_3_weights < 256 := by decide
private theorem case_1_2_2_3_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 13 16 256
    559553809240508319619601009164 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (17,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 17 14 256
    4777276652397777480528362350499162622469 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (19,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 19 13 256
    290262230814392981976400330107185914977191689 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 23 12 256
    864286761990096003438000983700311039781632190444143104 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 29 10 256
    529868587152767909288644227191179300067766346538531158811111589124 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 31 10 256
    69206395784087118528155157188585902081128275340823076148268475372667904 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 37 9 256
    11694133964066346171000146450674431575840446058968380926616504340473140071452001962244 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (41,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 41 10 256
    8577486285953943535203104400640295113450980784173251463502510978249435450784376525348910091404294 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 43 9 256
    4929891747036094810752095600975905647065728165655152083788464612590713974897909371665998360137170944 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (47,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 47 10 256
    9394242286176084998836964027582057124321586893433747088699916084903142472795186635491942164080174428674066944 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (53,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 53 9 256
    12911485802481115486049181962336859676415120880199264861084018683200157467926187407920149791768340873832492073699741009414 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 59 6 256
    3634260425488490087615444487972257358436963267247364062679377423453487928541754294822673063564223525558896463503804608400363916317689349 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 61 7 256
    18791462956903573037047245287268840101872998521900715390190534467207852284458766517148094826595781546556749859533606597362650741514297667821502464 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 67 6 256
    3514776611483889870886769793546850971453583884378565189364633718749035858586599722236765466548161872261923240611196089236035192185320987938120349816800594101504 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 71 6 256
    287933997627376052389745351261696385818632069155207043083637721280876354198833810300140840676115455179680556660402292123782913086653689842008042583759256565919514629 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_3_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_3_weights 73 6 256
    4830672191705570558245242253410335442070044980765112903528587147952120208738304729504052508368243898568534699719909273850180799140225565747058308379644394551216615389922304 (by decide) case_1_2_2_3_small (by decide) (by decide)
private theorem case_1_2_2_3_checked : WheelWeightedCover.valid
    case_1_2_2_3_weights case_1_2_2_3_fixed case_1_2_2_3_bounds := by
  have caps : case_1_2_2_3_bounds.all (WheelWeightedCover.commonBound case_1_2_2_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_3 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_3_weights case_1_2_2_3_fixed case_1_2_2_3_bounds a case_1_2_2_3_checked
  intro z membership
  simp only [case_1_2_2_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_3

end WheelWeighted73
