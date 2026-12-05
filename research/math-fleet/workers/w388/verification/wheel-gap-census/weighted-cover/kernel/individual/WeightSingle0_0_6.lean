prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_0_6_weights : WheelWeightedCover.Points := [(1,2),(2,2),(4,2),(7,3),(8,2),(11,3),(14,3),(16,3),(17,3),(19,3),(22,3),(23,4),(26,3),(28,3),(29,4),(31,5),(32,4),(37,5),(38,4),(43,3),(44,5),(46,5),(47,5),(49,5),(52,5),(53,5),(56,3),(58,5),(59,4),(61,5),(64,4),(67,4),(68,3),(71,2),(73,4),(74,2),(77,2),(79,4),(82,2),(86,2),(88,3),(89,2),(91,3),(92,1),(94,2)]
private def case_0_0_6_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,6)]
private def case_0_0_6_bounds : List (Nat × Nat) := [(11,16),(13,15),(17,10),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,7),(47,8),(53,7),(59,7),(61,6),(67,5),(71,6),(73,5)]
private theorem case_0_0_6_small : WheelWeightedCover.mass case_0_0_6_weights < 256 := by decide
private theorem case_0_0_6_cap11 : WheelWeightedCover.commonBound
    case_0_0_6_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 11 16 256
    8538260758267569055338256 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap13 : WheelWeightedCover.commonBound
    case_0_0_6_weights (13,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 13 15 256
    795391029815033346656741953291 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap17 : WheelWeightedCover.commonBound
    case_0_0_6_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 17 10 256
    2393991726635065717560860627163830421766 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap19 : WheelWeightedCover.commonBound
    case_0_0_6_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 19 11 256
    223445746359769666720357567886424741872273671 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap23 : WheelWeightedCover.commonBound
    case_0_0_6_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 23 10 256
    865403383361243737683334141532312987551442449599956746 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap29 : WheelWeightedCover.commonBound
    case_0_0_6_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 29 9 256
    135116904383337541790379653411342061019776243101117489070489557600521 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap31 : WheelWeightedCover.commonBound
    case_0_0_6_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 31 8 256
    10649584072383641961556590705633838665631122921167114545668538745059936261 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap37 : WheelWeightedCover.commonBound
    case_0_0_6_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 37 8 256
    1989308123206661036944373287712302835155933955268643607872047343937916507253719093609991 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap41 : WheelWeightedCover.commonBound
    case_0_0_6_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 41 8 256
    261378173359951779669133277810077268254088226000558113720962284817622035181678173552107651586 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap43 : WheelWeightedCover.commonBound
    case_0_0_6_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 43 7 256
    16818407583668244861342970642074124334409461020879585409678104542307430480559042415486161979141 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap47 : WheelWeightedCover.commonBound
    case_0_0_6_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 47 8 256
    3008556548278348219383616681021439896064618094137976904591702298077587278367817413253941839358705024293142987271 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap53 : WheelWeightedCover.commonBound
    case_0_0_6_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 53 7 256
    846151690486858714657391747338824682412095254987857018813561956417681891311205555019077633666965222625761823089166207934398981 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap59 : WheelWeightedCover.commonBound
    case_0_0_6_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 59 7 256
    238172693693574813687417748859784210830486685599311958100506808865259383556006849258320332678584493315378988272764787518403773088524233277956 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap61 : WheelWeightedCover.commonBound
    case_0_0_6_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 61 6 256
    49015493792380953429024874464378007738152332664739486190270948994523093980558437395228723793762973426322814548832626373058280394184726541369861 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap67 : WheelWeightedCover.commonBound
    case_0_0_6_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 67 5 256
    53631235715657548296558537114696863519634712648313348454722058360798235389705250683185099689189030573041219825688687545630428733918333030095579726238319876 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap71 : WheelWeightedCover.commonBound
    case_0_0_6_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 71 6 256
    173658072522998616092144334693237436867067172286088694686002513557538988974717667184020221166795286564549768665878839280684324994765156255618978781945192890537214466 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_cap73 : WheelWeightedCover.commonBound
    case_0_0_6_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_6_weights 73 5 256
    1932268935166701695346292037610328365386900531920389785417312311728273128683769186985764067311182455776518372565519705428034277951678600622805641905324844793715814884836356 (by decide) case_0_0_6_small (by decide) (by decide)
private theorem case_0_0_6_checked : WheelWeightedCover.valid
    case_0_0_6_weights case_0_0_6_fixed case_0_0_6_bounds := by
  have caps : case_0_0_6_bounds.all (WheelWeightedCover.commonBound case_0_0_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_6 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_6_weights case_0_0_6_fixed case_0_0_6_bounds a case_0_0_6_checked
  intro z membership
  simp only [case_0_0_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_0_6

end WheelWeighted73
