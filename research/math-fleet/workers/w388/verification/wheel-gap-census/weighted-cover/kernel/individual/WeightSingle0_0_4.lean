prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_0_4_weights : WheelWeightedCover.Points := [(1,13),(2,8),(7,16),(8,2),(13,16),(14,14),(16,9),(17,15),(19,19),(22,16),(23,12),(26,9),(28,19),(29,25),(31,26),(34,15),(37,29),(38,16),(41,24),(43,29),(44,29),(47,28),(49,29),(52,29),(56,26),(58,25),(59,29),(61,29),(62,23),(64,29),(68,19),(71,22),(73,21),(76,22),(77,26),(79,25),(82,9),(83,11),(86,13),(89,16),(91,18),(92,10),(94,10)]
private def case_0_0_4_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,4)]
private def case_0_0_4_bounds : List (Nat × Nat) := [(11,85),(13,79),(17,75),(19,65),(23,54),(29,50),(31,49),(37,45),(41,41),(43,42),(47,47),(53,34),(59,37),(61,36),(67,32),(71,29),(73,29)]
private theorem case_0_0_4_small : WheelWeightedCover.mass case_0_0_4_weights < 1024 := by decide
private theorem case_0_0_4_cap11 : WheelWeightedCover.commonBound
    case_0_0_4_weights (11,85) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 11 85 1024
    64734450095268985771196684519495 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap13 : WheelWeightedCover.commonBound
    case_0_0_4_weights (13,79) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 13 79 1024
    94462239858550760056011698868216461384 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap17 : WheelWeightedCover.commonBound
    case_0_0_4_weights (17,75) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 17 75 1024
    13210673039114304044505307110644388568737581685809 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap19 : WheelWeightedCover.commonBound
    case_0_0_4_weights (19,65) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 19 65 1024
    99634717328687485925663849804371892633122133367004921913 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap23 : WheelWeightedCover.commonBound
    case_0_0_4_weights (23,54) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 23 54 1024
    89352615309208298407379306139012256120710995891057752394472013997078 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap29 : WheelWeightedCover.commonBound
    case_0_0_4_weights (29,50) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 29 50 1024
    62214746822543587076294148578704716323949645427972759233619260529816656752356720945202 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap31 : WheelWeightedCover.commonBound
    case_0_0_4_weights (31,49) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 31 49 1024
    79530035999613629818923412406215891518209095492184602811517862366330530865594122523397610545 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap37 : WheelWeightedCover.commonBound
    case_0_0_4_weights (37,45) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 37 45 1024
    49319477108806052231102441940442950647125888631734508606864654027291908550630771415859177294013355025877726237 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap41 : WheelWeightedCover.commonBound
    case_0_0_4_weights (41,41) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 41 41 1024
    101037444311396622620488618382245995240268321320768060513477154654967841708060387628702184787919962350113338042638369 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap43 : WheelWeightedCover.commonBound
    case_0_0_4_weights (43,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 43 42 1024
    63489800487550197847679088918409806062123414537681591522850976142632206497042282163032266197657045018467891036343106745182250 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap47 : WheelWeightedCover.commonBound
    case_0_0_4_weights (47,47) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 47 47 1024
    29207072469670477079629206983569848082719510403637152377863867123344511652150330064214757784702105935324674213073670805687728518198211622 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap53 : WheelWeightedCover.commonBound
    case_0_0_4_weights (53,34) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 53 34 1024
    99539566164597371177733272010307437471752688149659309865639067046384605172296552657198013452922126141815815200605275656867410795423265299554242234349397226496 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap59 : WheelWeightedCover.commonBound
    case_0_0_4_weights (59,37) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 59 37 1024
    98932258712264859083815732852875352886776975490743877822565035146977831061037997664626871361038992335138083811420200258426787642914962870637882465307715372927345416482646406173 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap61 : WheelWeightedCover.commonBound
    case_0_0_4_weights (61,36) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 61 36 1024
    117614509893037260754454741560043962637418945662044132647230829254901793756343177039172461965811899826387360244187978953662658998312402406849380973528717261653067033013973283803165 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap67 : WheelWeightedCover.commonBound
    case_0_0_4_weights (67,32) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 67 32 1024
    132310878109163847852583503196005192586746795227253348374860492791949410309611659740519116128886664568873130458621678920480273905967202815032428548485375405320645319514307308118262319591632961536 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap71 : WheelWeightedCover.commonBound
    case_0_0_4_weights (71,29) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 71 29 1024
    95312673692281565331366541257522883648780546755277770936984586301165989539846750988983607811926131387735977050260884140196923261070969295184025929887388193937252910336951666547182901358113490985124065457174 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_cap73 : WheelWeightedCover.commonBound
    case_0_0_4_weights (73,29) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_4_weights 73 29 1024
    118500341685394432063406585412890079835040938726781007462055043121316984273170626300423430718245120441167603710127959938899785909929063994499512689082905605789581026904633800479407683784202816133510517656461479261205 (by decide) case_0_0_4_small (by decide) (by decide)
private theorem case_0_0_4_checked : WheelWeightedCover.valid
    case_0_0_4_weights case_0_0_4_fixed case_0_0_4_bounds := by
  have caps : case_0_0_4_bounds.all (WheelWeightedCover.commonBound case_0_0_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_4 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_4_weights case_0_0_4_fixed case_0_0_4_bounds a case_0_0_4_checked
  intro z membership
  simp only [case_0_0_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_0_4

end WheelWeighted73
