prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_2_2_weights : WheelWeightedCover.Points := [(1,4),(4,3),(5,2),(8,2),(10,4),(11,3),(13,4),(14,2),(19,4),(20,2),(25,5),(26,3),(28,5),(29,4),(31,6),(34,5),(35,4),(38,2),(40,6),(41,4),(43,6),(46,6),(49,6),(50,2),(53,2),(55,5),(56,4),(59,2),(61,5),(64,4),(68,2),(70,4),(71,2),(73,4),(74,2),(76,3),(80,2),(83,2),(85,4),(88,3),(89,1),(91,4),(94,3),(95,1)]
private def case_0_2_2_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,2)]
private def case_0_2_2_bounds : List (Nat × Nat) := [(11,17),(13,14),(17,12),(19,11),(23,10),(29,9),(31,9),(37,8),(41,8),(43,8),(47,7),(53,7),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_0_2_2_small : WheelWeightedCover.mass case_0_2_2_weights < 256 := by decide
private theorem case_0_2_2_cap11 : WheelWeightedCover.commonBound
    case_0_2_2_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 11 17 256
    15782445019317764728294923 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap13 : WheelWeightedCover.commonBound
    case_0_2_2_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 13 14 256
    874310920930910816323599273483 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap17 : WheelWeightedCover.commonBound
    case_0_2_2_weights (17,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 17 12 256
    691240259395527338142360607297104381963 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap19 : WheelWeightedCover.commonBound
    case_0_2_2_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 19 11 256
    156717739292632608903467700713390182156994058 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap23 : WheelWeightedCover.commonBound
    case_0_2_2_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 23 10 256
    574699021481309701536311040746254530525523636057147398 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap29 : WheelWeightedCover.commonBound
    case_0_2_2_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 29 9 256
    135645533939337004484654382953194198868653703117995850624864761612548 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap31 : WheelWeightedCover.commonBound
    case_0_2_2_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 31 9 256
    8889638122087958643412559631051657936318041559481125248195498616910317318 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap37 : WheelWeightedCover.commonBound
    case_0_2_2_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 37 8 256
    1997116859635289191727147650953943874080443786494791319746648150333477153071781686478338 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap41 : WheelWeightedCover.commonBound
    case_0_2_2_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 41 8 256
    12832674799408471992692418834215912410769180970197800160310273031418285609290654593292121001035268 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap43 : WheelWeightedCover.commonBound
    case_0_2_2_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 43 8 256
    562140524230961220392844850718584151537914329250807761054187012433649883334867563248482929887590679558 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap47 : WheelWeightedCover.commonBound
    case_0_2_2_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 47 7 256
    3607398318277783479523887198988452926396842658001000551442352730145185749317327569030711088614936569774462076163 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap53 : WheelWeightedCover.commonBound
    case_0_2_2_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 53 7 256
    5225021241298840721681826587979545273822853602696397354342194430115681498522917360150293244209684520997678496192955483138 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap59 : WheelWeightedCover.commonBound
    case_0_2_2_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 59 7 256
    2921551052662259300575042372840995520649629152438804261812075593857495750415900586102064040452751912023717231786042647723489059963995138 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap61 : WheelWeightedCover.commonBound
    case_0_2_2_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 61 6 256
    24388663470894741969928028932801484604656443639199239554388281993077868451584014804810942983456870583219461006689655196061520978576523567039493 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap67 : WheelWeightedCover.commonBound
    case_0_2_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 67 6 256
    53631235715632921466237050903237766674103136125179852565696518114162352715085612773100673680986248666569415793257322568758891669504178763559633363866224128 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap71 : WheelWeightedCover.commonBound
    case_0_2_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 71 6 256
    15095964871479359346029333906660338561854175183678664345706757760177721209128774760786702153764972430418221640786120013477272879497059381787119766254786505673694823842818 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap73 : WheelWeightedCover.commonBound
    case_0_2_2_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 73 6 256
    1947364726380108531693705279372654010711317840036896163674324383485937292353908987028883585444726261411650029656530858037536022588269622683560835633293465298682893511427588 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_checked : WheelWeightedCover.valid
    case_0_2_2_weights case_0_2_2_fixed case_0_2_2_bounds := by
  have caps : case_0_2_2_bounds.all (WheelWeightedCover.commonBound case_0_2_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_2 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_2_weights case_0_2_2_fixed case_0_2_2_bounds a case_0_2_2_checked
  intro z membership
  simp only [case_0_2_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_2

end WheelWeighted73
