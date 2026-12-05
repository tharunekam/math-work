prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_4_0_weights : WheelWeightedCover.Points := [(1,2),(2,1),(5,2),(8,2),(10,1),(11,3),(13,3),(16,2),(17,2),(20,2),(22,2),(23,3),(25,3),(26,2),(31,3),(32,2),(37,2),(38,3),(40,3),(41,4),(43,3),(46,3),(47,4),(50,3),(52,3),(53,4),(55,4),(58,3),(61,3),(62,2),(65,2),(67,3),(68,2),(71,3),(73,3),(76,2),(80,1),(82,1),(83,2),(85,3),(86,1),(88,1),(92,1),(95,2)]
private def case_0_4_0_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,0)]
private def case_0_4_0_bounds : List (Nat × Nat) := [(11,12),(13,10),(17,8),(19,7),(23,7),(29,6),(31,6),(37,6),(41,6),(43,5),(47,6),(53,5),(59,5),(61,4),(67,4),(71,4),(73,4)]
private theorem case_0_4_0_small : WheelWeightedCover.mass case_0_4_0_weights < 128 := by decide
private theorem case_0_4_0_cap11 : WheelWeightedCover.commonBound
    case_0_4_0_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 11 12 128
    11899020292530437768202 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap13 : WheelWeightedCover.commonBound
    case_0_4_0_weights (13,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 13 10 128
    117576346940842860454495498 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap17 : WheelWeightedCover.commonBound
    case_0_4_0_weights (17,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 17 8 128
    41702553030302687999174930029691655 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap19 : WheelWeightedCover.commonBound
    case_0_4_0_weights (19,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 19 7 128
    174160185402243479503193682695273120647 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap23 : WheelWeightedCover.commonBound
    case_0_4_0_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 23 7 128
    91886072212234574225782335055823880005085152007 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap29 : WheelWeightedCover.commonBound
    case_0_4_0_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 29 6 128
    102824562150695100462313898697759744553696991634827383996803 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap31 : WheelWeightedCover.commonBound
    case_0_4_0_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 31 6 128
    6582020601733481283999460526968432495337426913682574181503386117 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap37 : WheelWeightedCover.commonBound
    case_0_4_0_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 37 6 128
    21712341922273323395705318317072021156658131179847805309038988063789480460930 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap41 : WheelWeightedCover.commonBound
    case_0_4_0_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 41 6 128
    5843541343482343901118772201949228814566238501750240108575661933649710918515451560453 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap43 : WheelWeightedCover.commonBound
    case_0_4_0_weights (43,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 43 5 128
    96490436743552766022694364090379138977269939489958933599675976301848316831725453288964356 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap47 : WheelWeightedCover.commonBound
    case_0_4_0_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 47 6 128
    25698606249388459423827287074770061107580819520574254968479732842848176220191068839509703329333764 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap53 : WheelWeightedCover.commonBound
    case_0_4_0_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 53 5 128
    112736924473392098459513849600589360496463549138768434457359225711285649115580808950717668423074508107547754756 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap59 : WheelWeightedCover.commonBound
    case_0_4_0_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 59 5 128
    495792291828088018132326813158229156261323353610889895747269828887080009159498637284600356319280496068050829358419943686400 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap61 : WheelWeightedCover.commonBound
    case_0_4_0_weights (61,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 61 4 128
    495792291828088018132326813158229156261323353596416764565475131983830952581521070055187559955408101081412102943555431973379 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap67 : WheelWeightedCover.commonBound
    case_0_4_0_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 67 4 128
    186070803184857206934299801758506504753680245319760000047476708550401221887513116990297707248277362188357482598687571758553449140018233859 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap71 : WheelWeightedCover.commonBound
    case_0_4_0_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 71 4 128
    394791628713304155525094474591027380180765944573911104951661010632456245886729356073052490521128586141269714094386287984464739937214042879361283 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap73 : WheelWeightedCover.commonBound
    case_0_4_0_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 73 4 128
    1227521872752681914559101661404824273108620948032093869967339214697060806107998844810582357674704579311925303035220200492190449680843760632943737848067 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_checked : WheelWeightedCover.valid
    case_0_4_0_weights case_0_4_0_fixed case_0_4_0_bounds := by
  have caps : case_0_4_0_bounds.all (WheelWeightedCover.commonBound case_0_4_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_0 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_0_weights case_0_4_0_fixed case_0_4_0_bounds a case_0_4_0_checked
  intro z membership
  simp only [case_0_4_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_0

private def case_0_4_1_weights : WheelWeightedCover.Points := [(2,1),(5,3),(7,3),(10,3),(11,3),(13,2),(16,3),(17,4),(20,3),(23,4),(25,4),(26,4),(28,4),(31,5),(32,5),(35,5),(37,6),(38,6),(40,5),(41,5),(46,6),(47,6),(52,5),(53,5),(55,6),(56,6),(58,4),(61,5),(62,5),(65,4),(67,4),(68,4),(70,4),(73,3),(76,3),(77,3),(80,2),(82,3),(83,3),(86,3),(88,3),(91,1),(95,2)]
private def case_0_4_1_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,1)]
private def case_0_4_1_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,12),(29,10),(31,10),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,7),(73,6)]
private theorem case_0_4_1_small : WheelWeightedCover.mass case_0_4_1_weights < 256 := by decide
private theorem case_0_4_1_cap11 : WheelWeightedCover.commonBound
    case_0_4_1_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 11 18 256
    18209630926942934439955983 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap13 : WheelWeightedCover.commonBound
    case_0_4_1_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 13 16 256
    1033698114136479747519919688208 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap17 : WheelWeightedCover.commonBound
    case_0_4_1_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 17 13 256
    2392672862871979061048485561630963928328 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap19 : WheelWeightedCover.commonBound
    case_0_4_1_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 19 12 256
    268483816349274411999634349242732740593715723 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap23 : WheelWeightedCover.commonBound
    case_0_4_1_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 23 12 256
    480405858777616311651965658135550585494418079778933258 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap29 : WheelWeightedCover.commonBound
    case_0_4_1_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 29 10 256
    189355625480463119318216505797487350417148447080537536445151225185028 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap31 : WheelWeightedCover.commonBound
    case_0_4_1_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 31 10 256
    8841245334170306436723788072308326522123821843543239171078884477402023178 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap37 : WheelWeightedCover.commonBound
    case_0_4_1_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 37 9 256
    1501683172844626280260298889197490367941277307825406294529818720395026877486261885732358 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap41 : WheelWeightedCover.commonBound
    case_0_4_1_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 41 9 256
    10696818899172412819386147824270628708214217994206681502932990374913511663859003381070993603756808 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap43 : WheelWeightedCover.commonBound
    case_0_4_1_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 43 8 256
    2751176529938190836767345110372966169122833077003732613274116738115160982781536310368265558793912323 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap47 : WheelWeightedCover.commonBound
    case_0_4_1_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 47 8 256
    3607370581139457004936453195279681220533140067437161887509934283690974799070315240649625800875566849109151252998 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap53 : WheelWeightedCover.commonBound
    case_0_4_1_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 53 8 256
    846151640052445298540087013209159101520730936150919831720500759039218929438800401285979511502029302626087895372563092032913413 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap59 : WheelWeightedCover.commonBound
    case_0_4_1_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 59 7 256
    190540788609593408007284974593820239750782776098277495876136925420305047762770579361500840373715847286089737244885824681125229283216250503168 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap61 : WheelWeightedCover.commonBound
    case_0_4_1_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 61 7 256
    190540788609593408007284974593820239750782776098277494881505629585661933864882188754983010400725841728037693515663889905111827688218744128773 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap67 : WheelWeightedCover.commonBound
    case_0_4_1_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 67 6 256
    13729596347191622732453394643046419154583833133165695580640612803276854686648051791334871239153608492985569462034510849411581975264477079880536158982178407428 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap71 : WheelWeightedCover.commonBound
    case_0_4_1_weights (71,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 71 7 256
    15096080943468934525607486408364824017778277203252226265152932275399569510823518777507689351193235681341164721222823333060189950318983533861840355222541022829458158256128 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_cap73 : WheelWeightedCover.commonBound
    case_0_4_1_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_1_weights 73 6 256
    15096080943468934525607486408364824017778277203252226265152932275399569510823518777507689351193235681341164721210269321149897717429496687686550752441997278222117612093443 (by decide) case_0_4_1_small (by decide) (by decide)
private theorem case_0_4_1_checked : WheelWeightedCover.valid
    case_0_4_1_weights case_0_4_1_fixed case_0_4_1_bounds := by
  have caps : case_0_4_1_bounds.all (WheelWeightedCover.commonBound case_0_4_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_1 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_1_weights case_0_4_1_fixed case_0_4_1_bounds a case_0_4_1_checked
  intro z membership
  simp only [case_0_4_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_1

private def case_0_4_2_weights : WheelWeightedCover.Points := [(1,1),(5,2),(7,2),(8,3),(10,2),(11,3),(13,2),(17,3),(20,4),(22,3),(25,2),(26,4),(28,2),(31,3),(32,4),(35,4),(38,5),(40,4),(41,5),(43,3),(46,5),(47,5),(50,5),(52,5),(53,4),(55,4),(56,2),(61,4),(62,5),(67,3),(68,4),(70,3),(71,4),(73,3),(76,3),(77,3),(80,3),(82,3),(83,3),(85,2),(88,2),(91,2),(92,3),(95,2)]
private def case_0_4_2_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,2)]
private def case_0_4_2_bounds : List (Nat × Nat) := [(11,17),(13,13),(17,10),(19,10),(23,9),(29,8),(31,8),(37,8),(41,8),(43,7),(47,7),(53,7),(59,6),(61,6),(67,5),(71,6),(73,5)]
private theorem case_0_4_2_small : WheelWeightedCover.mass case_0_4_2_weights < 256 := by decide
private theorem case_0_4_2_cap11 : WheelWeightedCover.commonBound
    case_0_4_2_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 11 17 256
    14559333725570237362800143 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap13 : WheelWeightedCover.commonBound
    case_0_4_2_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 13 13 256
    795696892732939212403791170573 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap17 : WheelWeightedCover.commonBound
    case_0_4_2_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 17 10 256
    2731594827732950422335633785064146799113 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap19 : WheelWeightedCover.commonBound
    case_0_4_2_weights (19,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 19 10 256
    45214687244534759971081478714420848645900298 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap23 : WheelWeightedCover.commonBound
    case_0_4_2_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 23 9 256
    863161417036091380185331574449440355242090598823758088 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap29 : WheelWeightedCover.commonBound
    case_0_4_2_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 29 8 256
    54344441588843260396550659504846295162513235381478302326415669003008 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap31 : WheelWeightedCover.commonBound
    case_0_4_2_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 31 8 256
    12381786868510315482216655443326938653451371311678382160604588708691313928 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap37 : WheelWeightedCover.commonBound
    case_0_4_2_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 37 8 256
    1499770828394368251509859325640986764778667937548344119504189542568528110920999406601728 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap41 : WheelWeightedCover.commonBound
    case_0_4_2_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 41 8 256
    8569142206144513645781903642269843971681883564393001200562098453978428577422528728435402083599368 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap43 : WheelWeightedCover.commonBound
    case_0_4_2_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 43 7 256
    282717133281898644939739921955024359502423651514864909084276791856972904269739219293116721952993706243 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap47 : WheelWeightedCover.commonBound
    case_0_4_2_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 47 7 256
    3013198589199339809433562088431036058545379882099744100152138728240704742524251223129979370376652294185434481413 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap53 : WheelWeightedCover.commonBound
    case_0_4_2_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 53 7 256
    846164551301681217769536944514803389773049289378249036332025122378932861502862557414078989033289597741868798733255152337420548 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap59 : WheelWeightedCover.commonBound
    case_0_4_2_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 59 6 256
    1465034477796353072616090741694682313045975353677977966296759209957043515013417211718909665856017896579614647118972320083678038000402688 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap61 : WheelWeightedCover.commonBound
    case_0_4_2_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 61 6 256
    1465034477796353072616090741694682313045975353676983334911881808931944243063447418284558540461217544156367014902725532129809738422552068 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap67 : WheelWeightedCover.commonBound
    case_0_4_2_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 67 5 256
    1026131235483069375458534332175005553455528898568859723147362006240017926816740184645731520090652161905463628587121775357832752857850092690066154456323 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap71 : WheelWeightedCover.commonBound
    case_0_4_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 71 6 256
    11322118293687973850885052299600245723377750952371351642003257523104385828183576043400538985088947922011731395466589315913502480424514867755103814286811073469220829462788 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_cap73 : WheelWeightedCover.commonBound
    case_0_4_2_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_2_weights 73 5 256
    3875859641310946318546236943231587590022305080658806350299238508974623528117744000579594305567011525884475347426956212480244411298830723937215754416499943775067177362653443 (by decide) case_0_4_2_small (by decide) (by decide)
private theorem case_0_4_2_checked : WheelWeightedCover.valid
    case_0_4_2_weights case_0_4_2_fixed case_0_4_2_bounds := by
  have caps : case_0_4_2_bounds.all (WheelWeightedCover.commonBound case_0_4_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_2 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_2_weights case_0_4_2_fixed case_0_4_2_bounds a case_0_4_2_checked
  intro z membership
  simp only [case_0_4_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_2

private def case_0_4_3_weights : WheelWeightedCover.Points := [(1,1),(2,3),(5,4),(7,1),(8,3),(11,4),(13,2),(16,2),(20,3),(22,2),(23,4),(25,2),(26,4),(28,2),(32,4),(35,5),(37,2),(40,4),(41,5),(43,2),(46,2),(47,6),(50,6),(53,6),(55,4),(56,6),(58,2),(61,4),(62,5),(65,6),(67,4),(68,5),(70,3),(71,5),(76,2),(77,4),(82,2),(83,4),(85,3),(86,4),(88,2),(91,2),(92,3),(95,4)]
private def case_0_4_3_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,3)]
private def case_0_4_3_bounds : List (Nat × Nat) := [(11,17),(13,14),(17,12),(19,11),(23,10),(29,9),(31,9),(37,8),(41,8),(43,8),(47,7),(53,7),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_0_4_3_small : WheelWeightedCover.mass case_0_4_3_weights < 256 := by decide
private theorem case_0_4_3_cap11 : WheelWeightedCover.commonBound
    case_0_4_3_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 11 17 256
    16986556166391186190307088 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap13 : WheelWeightedCover.commonBound
    case_0_4_3_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 13 14 256
    479715115593591228694682013198 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap17 : WheelWeightedCover.commonBound
    case_0_4_3_weights (17,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 17 12 256
    4094063927813556375274825267896688314888 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap19 : WheelWeightedCover.commonBound
    case_0_4_3_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 19 11 256
    178757824215609864382329620591071982057359878 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap23 : WheelWeightedCover.commonBound
    case_0_4_3_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 23 10 256
    863532672706006180972041845167207376531082116873193993 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap29 : WheelWeightedCover.commonBound
    case_0_4_3_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 29 9 256
    162710791328978848823234821591346652912578132074902216535269022302978 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap31 : WheelWeightedCover.commonBound
    case_0_4_3_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 31 9 256
    12381787079141351802608931092525370644794280079733663294554787813205148933 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap37 : WheelWeightedCover.commonBound
    case_0_4_3_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 37 8 256
    9751376606691452180473247866006051928576546519093986941112708116310283889604915691778 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap41 : WheelWeightedCover.commonBound
    case_0_4_3_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 41 8 256
    8543948400316028999738751492296162198559155112457723870390278107671831126298275858348578288502023 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap43 : WheelWeightedCover.commonBound
    case_0_4_3_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 43 8 256
    422703307148257779038555456323739335956578894191063220193427254020899084607437578239605532128199377158 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap47 : WheelWeightedCover.commonBound
    case_0_4_3_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 47 7 256
    1209517849793120048814255881776750951194493721255490395231914270842399161919268685006759892223499577274918962438 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap53 : WheelWeightedCover.commonBound
    case_0_4_3_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 53 7 256
    15493500193208425640545834750172333769210344648570352219918793713819012614127795915052766607013134000367453427459512795398 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap59 : WheelWeightedCover.commonBound
    case_0_4_3_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 59 7 256
    95272577660334564917599257509822258573826764188547304894276040622128530636275528582223121356860095178270843167305397707774456869815740465408 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap61 : WheelWeightedCover.commonBound
    case_0_4_3_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 61 6 256
    95272577660334564917599257509822258573826764188547302905013360025874734734183986499898299991836281369074387843977051059834355510304980534788 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap67 : WheelWeightedCover.commonBound
    case_0_4_3_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 67 6 256
    20594394006523064723286190481635280391340500775039378688556831738112261711874166016453152903210135412188912942675095026486845528337833175078447119807367284228 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap71 : WheelWeightedCover.commonBound
    case_0_4_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 71 6 256
    11322176104750828123938963244260286303267738376195656768951503347933190998887237927491528823961477325212804493950080631575632753179568943664061859160171279139654970048773 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap73 : WheelWeightedCover.commonBound
    case_0_4_3_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 73 6 256
    4841994079876323758993128826909244466676926900509239405090495567662332118860837768597733737051364699778292324533302694078338980483554955320984252641616185004774654354850048 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_checked : WheelWeightedCover.valid
    case_0_4_3_weights case_0_4_3_fixed case_0_4_3_bounds := by
  have caps : case_0_4_3_bounds.all (WheelWeightedCover.commonBound case_0_4_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_3 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_3_weights case_0_4_3_fixed case_0_4_3_bounds a case_0_4_3_checked
  intro z membership
  simp only [case_0_4_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_3

private def case_0_4_4_weights : WheelWeightedCover.Points := [(1,4),(2,24),(5,15),(7,16),(8,33),(10,22),(13,16),(16,23),(17,15),(20,36),(22,32),(23,24),(26,24),(28,33),(31,29),(35,34),(37,36),(38,42),(40,42),(41,33),(43,36),(47,42),(50,42),(52,40),(55,27),(56,42),(58,33),(61,18),(62,42),(65,30),(68,35),(70,36),(71,29),(73,15),(76,27),(77,20),(80,26),(82,18),(83,19),(85,18),(86,26),(91,6),(92,22)]
private def case_0_4_4_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,4)]
private def case_0_4_4_bounds : List (Nat × Nat) := [(11,127),(13,116),(17,104),(19,94),(23,83),(29,69),(31,71),(37,64),(41,61),(43,62),(47,60),(53,51),(59,42),(61,51),(67,42),(71,42),(73,42)]
private theorem case_0_4_4_small : WheelWeightedCover.mass case_0_4_4_weights < 2048 := by decide
private theorem case_0_4_4_cap11 : WheelWeightedCover.commonBound
    case_0_4_4_weights (11,127) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 11 127 2048
    149336251178715580785492149114384463 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap13 : WheelWeightedCover.commonBound
    case_0_4_4_weights (13,116) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 13 116 2048
    337839360148493911908589431579379197157492 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap17 : WheelWeightedCover.commonBound
    case_0_4_4_weights (17,104) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 17 104 2048
    6226653486779191457455826344421633796427201636875845700 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap19 : WheelWeightedCover.commonBound
    case_0_4_4_weights (19,94) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 19 94 2048
    31343539562771492554694147908507831435347839363557304830191685 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap23 : WheelWeightedCover.commonBound
    case_0_4_4_weights (23,83) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 23 83 2048
    515919464259744068304070427637544009222521098984098444794953409978161074222 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap29 : WheelWeightedCover.commonBound
    case_0_4_4_weights (29,69) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 29 69 2048
    30782675498403844868878304105316718199129111685096233777944550580566517067790203537951035498529 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap31 : WheelWeightedCover.commonBound
    case_0_4_4_weights (31,71) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 31 71 2048
    87496454169713927672008541019232734175651154531068065370699070072263466866804018397483398306444877895 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap37 : WheelWeightedCover.commonBound
    case_0_4_4_weights (37,64) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 37 64 2048
    2423539713681340786743074766220314810061520315518514454731495713161890290335175390123444520421132292425836371001775058980 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap41 : WheelWeightedCover.commonBound
    case_0_4_4_weights (41,61) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 41 61 2048
    119283051353368921862551539854731066843740221548774874619538324861402855548993416925263326913738885006973108867020062665444025356564531 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap43 : WheelWeightedCover.commonBound
    case_0_4_4_weights (43,62) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 43 62 2048
    214545520499702311522297370375368317561914328405857714010299271771182911323999943428747772826824740764645811156811024908999087111167172157502 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap47 : WheelWeightedCover.commonBound
    case_0_4_4_weights (47,60) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 47 60 2048
    2250756608781399651967373204148736966488311325860425356686295297238851532603123681097112676279955198623977095010692279571733411778269444805977530441770 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap53 : WheelWeightedCover.commonBound
    case_0_4_4_weights (53,51) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 53 51 2048
    618326158474188933742382185925358579734065272895225524908930625852451556900035732834867191738503460357464545237463331291201764366065443287442442420159594170412132409658056704 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap59 : WheelWeightedCover.commonBound
    case_0_4_4_weights (59,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 59 42 2048
    37640146520559689537680860042561106462626042700771135153764345477503813285510183598523832707857764125340790424976168384700271649221876924766011613668633207257158503196844998201016538663001006080 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap61 : WheelWeightedCover.commonBound
    case_0_4_4_weights (61,51) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 61 51 2048
    37640146520559689537680860042561106462626042700771135153764345477503813285510183598110434267884677875681423913014190824110176324065094572108277951645648954192428289987177483297183313837424734226 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap67 : WheelWeightedCover.commonBound
    case_0_4_4_weights (67,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 67 42 2048
    5170923997501054146056407933053744965940521044098266770319831917212898575058805108507452423297986672395898192194410698535144754882855224162457252528537418961495942843521027993893503694489287782495133875201009824905216 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap71 : WheelWeightedCover.commonBound
    case_0_4_4_weights (71,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 71 42 2048
    223562657112184155244864770255557697175697182244961668733940241716418210991570991478966435082909121508472719334107050660338099649051979160130476410682877781765179872453409185530281289253890153040412849274985505967112847636866103517213 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap73 : WheelWeightedCover.commonBound
    case_0_4_4_weights (73,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 73 42 2048
    369052180808807004460717623885315364744443594496624342183816254811489290938788755123333088263686795595249941925590141850104108027569320204506766915767666198660289139539845377855559859112914723875866916663716952124989746934001427074261007 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_checked : WheelWeightedCover.valid
    case_0_4_4_weights case_0_4_4_fixed case_0_4_4_bounds := by
  have caps : case_0_4_4_bounds.all (WheelWeightedCover.commonBound case_0_4_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_4 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_4_weights case_0_4_4_fixed case_0_4_4_bounds a case_0_4_4_checked
  intro z membership
  simp only [case_0_4_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_4

private def case_0_4_5_weights : WheelWeightedCover.Points := [(1,5),(2,2),(7,6),(8,3),(10,3),(11,5),(13,6),(16,5),(17,6),(20,3),(22,6),(23,8),(25,8),(28,6),(31,10),(32,5),(35,7),(37,10),(38,7),(41,10),(43,10),(46,10),(50,9),(52,9),(53,10),(55,10),(56,9),(58,8),(62,7),(65,9),(67,7),(70,5),(71,9),(73,8),(76,2),(77,6),(80,4),(83,5),(85,6),(86,4),(88,3),(91,5),(92,1),(95,4)]
private def case_0_4_5_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,5)]
private def case_0_4_5_bounds : List (Nat × Nat) := [(11,30),(13,29),(17,25),(19,22),(23,19),(29,17),(31,17),(37,15),(41,14),(43,15),(47,13),(53,12),(59,10),(61,12),(67,10),(71,10),(73,10)]
private theorem case_0_4_5_small : WheelWeightedCover.mass case_0_4_5_weights < 512 := by decide
private theorem case_0_4_5_cap11 : WheelWeightedCover.commonBound
    case_0_4_5_weights (11,30) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 11 30 512
    35965675590850153554878151198 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap13 : WheelWeightedCover.commonBound
    case_0_4_5_weights (13,29) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 13 29 512
    6831395112873891026198280581423133 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap17 : WheelWeightedCover.commonBound
    case_0_4_5_weights (17,25) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 17 25 512
    468752827941520435812819109978852383076397580 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap19 : WheelWeightedCover.commonBound
    case_0_4_5_weights (19,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 19 22 512
    111257281112340234529273790172342903341267745778701 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap23 : WheelWeightedCover.commonBound
    case_0_4_5_weights (23,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 23 19 512
    4424592044149156746036417074470072717137683590818354317497363 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap29 : WheelWeightedCover.commonBound
    case_0_4_5_weights (29,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 29 17 512
    72582354192965136866031338369129970119343726298870169771989751781105899409416 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap31 : WheelWeightedCover.commonBound
    case_0_4_5_weights (31,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 31 17 512
    1915707859537574348083764272478632507737336907663766635785644885714559803189629969 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap37 : WheelWeightedCover.commonBound
    case_0_4_5_weights (37,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 37 15 512
    273874762370350386306707931320342452521823488907286554368491410232342541312392326231512516075198474 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap41 : WheelWeightedCover.commonBound
    case_0_4_5_weights (41,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 41 14 512
    18410876966415035060471181727643287099193613844851760853383795728995699049761188247948786788261295821952010 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap43 : WheelWeightedCover.commonBound
    case_0_4_5_weights (43,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 43 15 512
    3705974361711656146774277710356097561118847319144525383377902967403219906256672344377779429040828658478887048841742 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap47 : WheelWeightedCover.commonBound
    case_0_4_5_weights (47,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 47 13 512
    423159262127120914192482964451424864817293948666546961678973719780068043023821707857685298602688213013075539871222057514045952 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap53 : WheelWeightedCover.commonBound
    case_0_4_5_weights (53,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 53 12 512
    6859336945696987682705712806671083122470142382426636632438223528369608518096601731583254364654001327137826344919212836363616549091937281378826 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap59 : WheelWeightedCover.commonBound
    case_0_4_5_weights (59,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 59 10 512
    109837234953275766496708869751017324611463664732788072451472620206811091935163668177690555643328731801566636306119997795532325242639231993432692047991647242752 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap61 : WheelWeightedCover.commonBound
    case_0_4_5_weights (61,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 61 12 512
    109837234953275766496708869751017324611463664732788072451472483504162017091727608492700407048792312943261286909439204438286321411929927386078823317032762087424 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap67 : WheelWeightedCover.commonBound
    case_0_4_5_weights (67,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 67 10 512
    1139698496592499936498330218234530534908064685514013618664236976867219511172213611610719003121734880322427030420932081956187967506174530275559265489298997058163607479898631309831 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap71 : WheelWeightedCover.commonBound
    case_0_4_5_weights (71,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 71 10 512
    22277542310607386646853543907589792431753476307781506106293193879680529227039544709932430811005807998022586117234191571187623963063942229833416655046539901265223833187981423922594627902245385 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap73 : WheelWeightedCover.commonBound
    case_0_4_5_weights (73,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 73 10 512
    20553260321610485870532125769558900754451281758926301193712659524426418781666087783986540081739177107001912979198409024469286794788005852693488732515867406820934629054051787058523845708470553096 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_checked : WheelWeightedCover.valid
    case_0_4_5_weights case_0_4_5_fixed case_0_4_5_bounds := by
  have caps : case_0_4_5_bounds.all (WheelWeightedCover.commonBound case_0_4_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_5 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_5_weights case_0_4_5_fixed case_0_4_5_bounds a case_0_4_5_checked
  intro z membership
  simp only [case_0_4_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_5

private def case_0_4_6_weights : WheelWeightedCover.Points := [(1,3),(2,4),(5,5),(7,4),(8,4),(10,4),(11,5),(16,4),(17,4),(22,5),(23,6),(25,5),(26,6),(28,6),(31,6),(32,7),(35,7),(37,7),(38,7),(40,7),(43,7),(46,6),(47,7),(50,6),(52,5),(53,6),(56,5),(58,5),(61,5),(65,5),(67,5),(68,4),(70,4),(71,4),(73,3),(77,3),(80,3),(82,2),(85,3),(86,3),(88,3),(91,2),(92,2),(95,1)]
private def case_0_4_6_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,6)]
private def case_0_4_6_bounds : List (Nat × Nat) := [(11,23),(13,19),(17,18),(19,16),(23,14),(29,12),(31,11),(37,11),(41,11),(43,10),(47,10),(53,10),(59,9),(61,8),(67,7),(71,7),(73,7)]
private theorem case_0_4_6_small : WheelWeightedCover.mass case_0_4_6_weights < 256 := by decide
private theorem case_0_4_6_cap11 : WheelWeightedCover.commonBound
    case_0_4_6_weights (11,23) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 11 23 256
    27876351796107556521579280 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap13 : WheelWeightedCover.commonBound
    case_0_4_6_weights (13,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 13 19 256
    1194008964521170392253042135570 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap17 : WheelWeightedCover.commonBound
    case_0_4_6_weights (17,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 17 18 256
    5113607742337069504101100903429426778635 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap19 : WheelWeightedCover.commonBound
    case_0_4_6_weights (19,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 19 16 256
    267962846724744189434596876605395357296954120 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap23 : WheelWeightedCover.commonBound
    case_0_4_6_weights (23,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 23 14 256
    1055471682625691598734544552905676871383950097052929550 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap29 : WheelWeightedCover.commonBound
    case_0_4_6_weights (29,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 29 12 256
    243484494679717720340541164552700657379405760839065702099610306741765 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap31 : WheelWeightedCover.commonBound
    case_0_4_6_weights (31,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 31 11 256
    12381895236102206368737985414705587462895130118692517387048613951993874950 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap37 : WheelWeightedCover.commonBound
    case_0_4_6_weights (37,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 37 11 256
    1505598865062557023670032021549304322421380101469064425395053833878844170685655269247495 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap41 : WheelWeightedCover.commonBound
    case_0_4_6_weights (41,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 41 11 256
    14977169390261726243208125306752804263945999784507742775624670569481338712364556102285284264837890 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap43 : WheelWeightedCover.commonBound
    case_0_4_6_weights (43,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 43 10 256
    419967107984409644438327416860293587035913689588607258261101064444022944794504216182656853974408692490 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap47 : WheelWeightedCover.commonBound
    case_0_4_6_weights (47,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 47 10 256
    3612077091148149964290939386311993241439619412346574905752382471327543010367351819208413578833915648826849625095 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap53 : WheelWeightedCover.commonBound
    case_0_4_6_weights (53,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 53 10 256
    846167133551867734078580323355916933355452297444389000538705060643939277948239265986273479575156649864809406037236866038891270 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap59 : WheelWeightedCover.commonBound
    case_0_4_6_weights (59,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 59 9 256
    238174147371066727880612550248600320749619755227815643870414589369965859036429953820769848685346175365407221065023659243452432095698441798400 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap61 : WheelWeightedCover.commonBound
    case_0_4_6_weights (61,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 61 8 256
    238174147371066727880612550248600320749619755227815643373098881994313744340762356991429102948312918336487222840696803631851305001652467270405 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap67 : WheelWeightedCover.commonBound
    case_0_4_6_weights (67,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 67 7 256
    17161994154322362670033369424938655377921391370316789895717076948879222239905909399041027317334624676244091778106057690664345825164540131061355503779162883845 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap71 : WheelWeightedCover.commonBound
    case_0_4_6_weights (71,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 71 7 256
    15096081168418056650574436288829329376859262382960419738485915024752424605561000178635340724752976142640848538342847735607969628845613260963101676199806940749722913538820 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap73 : WheelWeightedCover.commonBound
    case_0_4_6_weights (73,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 73 7 256
    3879633604185676401345926327220816673675786592089395418395721166476271566895121424714829107306675554105104464569838747906267432533976429846152005604267533405668997962400515 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_checked : WheelWeightedCover.valid
    case_0_4_6_weights case_0_4_6_fixed case_0_4_6_bounds := by
  have caps : case_0_4_6_bounds.all (WheelWeightedCover.commonBound case_0_4_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_6 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_6_weights case_0_4_6_fixed case_0_4_6_bounds a case_0_4_6_checked
  intro z membership
  simp only [case_0_4_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_6

end WheelWeighted73
