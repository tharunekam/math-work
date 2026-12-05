prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_1_1_weights : WheelWeightedCover.Points := [(2,2),(3,1),(5,2),(9,1),(12,2),(14,2),(17,2),(18,2),(20,2),(23,3),(24,2),(27,2),(30,3),(32,3),(33,3),(35,3),(38,4),(39,3),(42,3),(44,4),(45,4),(47,4),(48,3),(53,4),(54,4),(59,4),(60,3),(62,3),(63,3),(65,3),(68,3),(69,3),(72,2),(74,3),(75,2),(77,3),(80,2),(83,2),(84,2),(87,2),(89,2),(90,2),(93,1),(95,2)]
private def case_1_1_1_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,1)]
private def case_1_1_1_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,8),(19,8),(23,7),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,5),(59,5),(61,5),(67,5),(71,4),(73,4)]
private theorem case_1_1_1_small : WheelWeightedCover.mass case_1_1_1_weights < 128 := by decide
private theorem case_1_1_1_cap11 : WheelWeightedCover.commonBound
    case_1_1_1_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 11 12 128
    14278433537943754966410 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap13 : WheelWeightedCover.commonBound
    case_1_1_1_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 13 12 128
    213838310268403253292188678 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap17 : WheelWeightedCover.commonBound
    case_1_1_1_weights (17,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 17 8 128
    26166861157538673065329244598567941 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap19 : WheelWeightedCover.commonBound
    case_1_1_1_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 19 8 128
    344306642606084076067574404008795800582 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap23 : WheelWeightedCover.commonBound
    case_1_1_1_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 23 7 128
    160927818216747894374148408474259032930212987782 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap29 : WheelWeightedCover.commonBound
    case_1_1_1_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 29 7 128
    1581824994768709199846129689496046123444772892814243644290 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap31 : WheelWeightedCover.commonBound
    case_1_1_1_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 31 7 128
    4975685925439848566312357259874735373110378922512137817298158340 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap37 : WheelWeightedCover.commonBound
    case_1_1_1_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 37 6 128
    282706045380552248054847374841979096601498438428446781692191413152398787331 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap41 : WheelWeightedCover.commonBound
    case_1_1_1_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 41 6 128
    76359809881621849262213515927785006836233157653816282105829419352182720719354921600 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap43 : WheelWeightedCover.commonBound
    case_1_1_1_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 43 6 128
    95987315972312676831441481470944166598000117949647587571009443801647285315311815270433536 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap47 : WheelWeightedCover.commonBound
    case_1_1_1_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 47 6 128
    8813040755304792937946201578158679730427946691686575448881696215532411967649715902659547623359108 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap53 : WheelWeightedCover.commonBound
    case_1_1_1_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 53 5 128
    424326909692367788632866961605645693882333329320084539299922203197839624778026079711259566369941783044 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap59 : WheelWeightedCover.commonBound
    case_1_1_1_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 59 5 128
    2481864648113162519480002935437190047509761147069957160583111417720346117833481462447329159310839585259233780728196 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap61 : WheelWeightedCover.commonBound
    case_1_1_1_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 61 5 128
    8207670908502208469235093627054365233444909733732010906215853036389975934070680898628704482618379295985672224614120008089420160 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap67 : WheelWeightedCover.commonBound
    case_1_1_1_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 67 5 128
    279123238508466712965053060238857048793144326155745771938057703000261054914711140594916338468980503202165872793802266031646328309747368320 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap71 : WheelWeightedCover.commonBound
    case_1_1_1_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 71 4 128
    75507293339891300605009095960675270259151266368853315867151630898996381932964135851370843589379778404153854289090676183013773946850047791036662016 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap73 : WheelWeightedCover.commonBound
    case_1_1_1_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 73 4 128
    104748574959969879731722675307579133546202804624644442116781190930707180481331518720400494325272522407858512044957722055679333556994426285306122007019904 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_checked : WheelWeightedCover.valid
    case_1_1_1_weights case_1_1_1_fixed case_1_1_1_bounds := by
  have caps : case_1_1_1_bounds.all (WheelWeightedCover.commonBound case_1_1_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_1 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_1_weights case_1_1_1_fixed case_1_1_1_bounds a case_1_1_1_checked
  intro z membership
  simp only [case_1_1_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_1

end WheelWeighted73
