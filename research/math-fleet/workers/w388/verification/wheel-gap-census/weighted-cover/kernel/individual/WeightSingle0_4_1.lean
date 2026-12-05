prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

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

end WheelWeighted73
