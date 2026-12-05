prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_0_1_weights : WheelWeightedCover.Points := [(2,3),(3,2),(6,2),(9,2),(11,2),(12,3),(14,3),(17,3),(18,3),(21,3),(23,4),(24,3),(26,4),(27,3),(32,5),(33,4),(38,3),(39,4),(41,5),(42,5),(44,5),(47,5),(48,5),(51,4),(53,5),(54,4),(56,5),(59,4),(62,4),(63,3),(66,2),(68,4),(69,2),(72,4),(74,4),(77,3),(81,2),(83,2),(84,2),(86,3),(87,2),(89,1),(93,1)]
private def case_1_0_1_fixed : List (Nat × Nat) := [(3,1),(5,0),(7,1)]
private def case_1_0_1_bounds : List (Nat × Nat) := [(11,16),(13,13),(17,11),(19,10),(23,10),(29,8),(31,9),(37,7),(41,8),(43,7),(47,7),(53,7),(59,6),(61,6),(67,5),(71,6),(73,5)]
private theorem case_1_0_1_small : WheelWeightedCover.mass case_1_0_1_weights < 256 := by decide
private theorem case_1_0_1_cap11 : WheelWeightedCover.commonBound
    case_1_0_1_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 11 16 256
    16996019273755345990323472 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap13 : WheelWeightedCover.commonBound
    case_1_0_1_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 13 13 256
    1032761210774931108925715320072 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap17 : WheelWeightedCover.commonBound
    case_1_0_1_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 17 11 256
    2053698934316666127056519204750458750987 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap19 : WheelWeightedCover.commonBound
    case_1_0_1_weights (19,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 19 10 256
    179104233004768013655742407530455364400711427 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap23 : WheelWeightedCover.commonBound
    case_1_0_1_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 23 10 256
    386121453843385942083830566314446504924509361578445062 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap29 : WheelWeightedCover.commonBound
    case_1_0_1_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 29 8 256
    81724816283628941941970171166344241831897729888808746277279547786242 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap31 : WheelWeightedCover.commonBound
    case_1_0_1_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 31 9 256
    108262692626259861129363451320250837793995609181241928465014988408837 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap37 : WheelWeightedCover.commonBound
    case_1_0_1_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 37 7 256
    7770794952356185154819911418263420967831979217929503645642925808453238420100054713092 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap41 : WheelWeightedCover.commonBound
    case_1_0_1_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 41 8 256
    4305446648496918387111934894016334873846339077639370852497138169705145982706419325942993005119237 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap43 : WheelWeightedCover.commonBound
    case_1_0_1_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 43 7 256
    703752226210766242880881108892071289930406106435176189912022242163580997201999740957760787486001530627 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap47 : WheelWeightedCover.commonBound
    case_1_0_1_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 47 7 256
    601272772005063779970595299365898872536933920184561529092540169921523786362554999906905914614737665291918181637 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap53 : WheelWeightedCover.commonBound
    case_1_0_1_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 53 7 256
    2644224072940595857174061941907336048366117266122869719175006829559913201444784340064243939774127196563595648802052615898117 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap59 : WheelWeightedCover.commonBound
    case_1_0_1_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 59 6 256
    3634238200810604463045973794487751159225647466413390704478162128957496645756485505395160474943175016616256468160668031602289672401911812 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap61 : WheelWeightedCover.commonBound
    case_1_0_1_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 61 6 256
    48777324732925579425941919761492018015073005204787640645565024383873992442164276649561011357764702952726071882527779039469256296119580452324352 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap67 : WheelWeightedCover.commonBound
    case_1_0_1_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 67 5 256
    1757388358934532966801536565626818961494554292781682921455863942907948211153280009627122894027114412072350572491106387814552662767124458726639813811879299843072 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap71 : WheelWeightedCover.commonBound
    case_1_0_1_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 71 6 256
    29714427587587262403720011537100938608281537021514791759986791861850607760767254239163209550701872360417798326763520994765506907450678832323667630513714191782977405952 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_cap73 : WheelWeightedCover.commonBound
    case_1_0_1_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_1_weights 73 5 256
    989321635606845723829272487798600297241464004686384381171043984358380762276735229448519843408181730660263046121862884120830675392909130478346361645417713112262933983831196672 (by decide) case_1_0_1_small (by decide) (by decide)
private theorem case_1_0_1_checked : WheelWeightedCover.valid
    case_1_0_1_weights case_1_0_1_fixed case_1_0_1_bounds := by
  have caps : case_1_0_1_bounds.all (WheelWeightedCover.commonBound case_1_0_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_0_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_0_1 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_0_1_weights case_1_0_1_fixed case_1_0_1_bounds a case_1_0_1_checked
  intro z membership
  simp only [case_1_0_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_0_1

end WheelWeighted73
