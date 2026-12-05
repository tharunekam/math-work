prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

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

end WheelWeighted73
