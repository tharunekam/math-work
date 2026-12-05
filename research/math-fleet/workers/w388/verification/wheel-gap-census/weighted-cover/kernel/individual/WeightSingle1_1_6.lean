prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_1_6_weights : WheelWeightedCover.Points := [(2,1),(3,2),(5,2),(8,2),(9,2),(12,1),(14,2),(15,2),(17,3),(18,2),(23,3),(24,2),(29,3),(30,2),(32,3),(33,3),(35,4),(38,4),(39,4),(42,3),(44,4),(45,4),(47,4),(50,3),(53,4),(54,3),(57,2),(59,4),(60,3),(63,3),(65,3),(68,2),(72,2),(74,2),(75,2),(77,3),(78,2),(80,2),(84,1),(87,2),(89,2),(92,1),(93,1),(95,2)]
private def case_1_1_6_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,6)]
private def case_1_1_6_bounds : List (Nat × Nat) := [(11,12),(13,10),(17,10),(19,8),(23,8),(29,6),(31,6),(37,6),(41,6),(43,6),(47,5),(53,5),(59,5),(61,5),(67,4),(71,4),(73,4)]
private theorem case_1_1_6_small : WheelWeightedCover.mass case_1_1_6_weights < 128 := by decide
private theorem case_1_1_6_cap11 : WheelWeightedCover.commonBound
    case_1_1_6_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 11 12 128
    13088617995364951311882 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap13 : WheelWeightedCover.commonBound
    case_1_1_6_weights (13,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 13 10 128
    156259658030635202226832265 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap17 : WheelWeightedCover.commonBound
    case_1_1_6_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 17 10 128
    36550501699010366992945751148053253 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap19 : WheelWeightedCover.commonBound
    case_1_1_6_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 19 8 128
    344311915398736080352351380261522490248 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap23 : WheelWeightedCover.commonBound
    case_1_1_6_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 23 8 128
    137732255617780499314228167235538173174430581636 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap29 : WheelWeightedCover.commonBound
    case_1_1_6_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 29 6 128
    200873531439675938904336856406573015162793276659418905281285 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap31 : WheelWeightedCover.commonBound
    case_1_1_6_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 31 6 128
    5014050014231059493199036917109762380696336817652784143301444353 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap37 : WheelWeightedCover.commonBound
    case_1_1_6_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 37 6 128
    339245070361389022198801041889702842635045712414572785126944736215591633666 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap41 : WheelWeightedCover.commonBound
    case_1_1_6_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 41 6 128
    91538763332098809886026250776320250339982949271525049672245645966860279442726486400 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap43 : WheelWeightedCover.commonBound
    case_1_1_6_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 43 6 128
    95734784193424222183048324474725927108803640430797753620950128747924761664588713061073664 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap47 : WheelWeightedCover.commonBound
    case_1_1_6_weights (47,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 47 5 128
    8879782202033431216236667260255389617501092529808216285865056630102238547804196009738118778339588 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap53 : WheelWeightedCover.commonBound
    case_1_1_6_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 53 5 128
    6880500222740748564331646384789084023106960867885071786399574992532298485757852819021735486582101232337284 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap59 : WheelWeightedCover.commonBound
    case_1_1_6_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 59 5 128
    2582251744295216764230596791202142289774130177650739634202158610759661495167797485204908091997425920855457230001318936964 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap61 : WheelWeightedCover.commonBound
    case_1_1_6_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 61 5 128
    8207673490751470899803744695131676432651762317814678795804967040062647303104350491291862245861985369560980639027435341780942848 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap67 : WheelWeightedCover.commonBound
    case_1_1_6_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 67 4 128
    279123105420321397748189062905544860993203872405973006482944762706830299205962164965561760199765494522450675702625284342925454085499928832 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap71 : WheelWeightedCover.commonBound
    case_1_1_6_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 71 4 128
    390218847912604449244097401913208693763435761036993799830401102897934174182769908477002355012039939438384560246367332721242792153924518625165568 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap73 : WheelWeightedCover.commonBound
    case_1_1_6_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 73 4 128
    104748499842895387753026519542580574784141239236813834300459123609477384382883759939034551431431288040120047151114697401121914954166364353111935749767424 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_checked : WheelWeightedCover.valid
    case_1_1_6_weights case_1_1_6_fixed case_1_1_6_bounds := by
  have caps : case_1_1_6_bounds.all (WheelWeightedCover.commonBound case_1_1_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_6 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_6_weights case_1_1_6_fixed case_1_1_6_bounds a case_1_1_6_checked
  intro z membership
  simp only [case_1_1_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_6

end WheelWeighted73
