prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_0_0_weights : WheelWeightedCover.Points := [(2,2),(3,4),(6,4),(8,3),(9,4),(11,3),(12,4),(17,4),(18,4),(23,5),(24,4),(26,4),(27,6),(29,5),(32,5),(33,6),(36,6),(38,6),(39,6),(41,6),(44,6),(47,6),(48,6),(51,6),(53,5),(54,5),(57,4),(59,4),(62,4),(66,4),(68,4),(69,4),(71,4),(72,4),(74,2),(78,3),(81,3),(83,2),(86,2),(87,2),(89,2),(92,2),(93,2)]
private def case_1_0_0_fixed : List (Nat × Nat) := [(3,1),(5,0),(7,0)]
private def case_1_0_0_bounds : List (Nat × Nat) := [(11,20),(13,17),(17,15),(19,14),(23,12),(29,10),(31,10),(37,9),(41,10),(43,9),(47,9),(53,8),(59,8),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_0_0_small : WheelWeightedCover.mass case_1_0_0_weights < 256 := by decide
private theorem case_1_0_0_cap11 : WheelWeightedCover.commonBound
    case_1_0_0_weights (11,20) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 11 20 256
    14559260155615586403880467 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap13 : WheelWeightedCover.commonBound
    case_1_0_0_weights (13,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 13 17 256
    1270454165520973154656728322317 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap17 : WheelWeightedCover.commonBound
    case_1_0_0_weights (17,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 17 15 256
    2056347046517340526743238673540001499662 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap19 : WheelWeightedCover.commonBound
    case_1_0_0_weights (19,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 19 14 256
    90424946788974821189325973189386560583829002 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap23 : WheelWeightedCover.commonBound
    case_1_0_0_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 23 12 256
    385377521009371493797040036656013249972050410500525067 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap29 : WheelWeightedCover.commonBound
    case_1_0_0_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 29 10 256
    162393210562729462645121450021058209760815830623299718571110477071367 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap31 : WheelWeightedCover.commonBound
    case_1_0_0_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 31 10 256
    3568311546869984328140731887275391502789819445242235145367700880226780422 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap37 : WheelWeightedCover.commonBound
    case_1_0_0_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 37 9 256
    2991740627129650981396910094893804686765353497163128266150556405088849648732584769226242 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap41 : WheelWeightedCover.commonBound
    case_1_0_0_weights (41,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 41 10 256
    6458219244299039906803316796409320266614597060241407207855203842784164970114236316869793281081862 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap43 : WheelWeightedCover.commonBound
    case_1_0_0_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 43 9 256
    3285198416778684462823167851308959299721197661722213650701816555231719491808089487127449904580003842 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap47 : WheelWeightedCover.commonBound
    case_1_0_0_weights (47,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 47 9 256
    1207205931795787348630097877342996416079418622692538759407561115447140823266381842293248090559200757393882482182 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap53 : WheelWeightedCover.commonBound
    case_1_0_0_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 53 8 256
    3966336050077013347350332797385379521503492944453452617890652891384820941048229813117086393756549658525896899568789377647877 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap59 : WheelWeightedCover.commonBound
    case_1_0_0_weights (59,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 59 8 256
    744282909348714124528043508763511284508774333121576796652509962430574095141276017634265518781633592546633157016582923925627750653725114372 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap61 : WheelWeightedCover.commonBound
    case_1_0_0_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 61 7 256
    48778065381596727329461984759026987038606354753473295808970964767955079060617180043458418529939159927505229507183986599159636910991682742387712 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap67 : WheelWeightedCover.commonBound
    case_1_0_0_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 67 6 256
    3514776402805219874822834058229698080910835420754519919727086241947116760894598115510509431130943481730080382730779493774997547594121461616078463884214489449472 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap71 : WheelWeightedCover.commonBound
    case_1_0_0_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 71 6 256
    59198510788893598088794064722369281921449103472299360579512901853741845568624466887404180474538868585664175074405755701521550513258580974907222042920362620604951692292 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_cap73 : WheelWeightedCover.commonBound
    case_1_0_0_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_0_weights 73 6 256
    993186202613946183480303524763585469854106245183657266954270039135942273310262597730268685415734577075221734984271133940146219440368666266926411989336736353102109814395372032 (by decide) case_1_0_0_small (by decide) (by decide)
private theorem case_1_0_0_checked : WheelWeightedCover.valid
    case_1_0_0_weights case_1_0_0_fixed case_1_0_0_bounds := by
  have caps : case_1_0_0_bounds.all (WheelWeightedCover.commonBound case_1_0_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_0_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_0_0 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_0_0_weights case_1_0_0_fixed case_1_0_0_bounds a case_1_0_0_checked
  intro z membership
  simp only [case_1_0_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_0_0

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

private def case_1_0_2_weights : WheelWeightedCover.Points := [(3,1),(6,3),(8,3),(11,3),(12,3),(14,1),(17,3),(18,3),(21,4),(24,4),(26,4),(27,4),(29,4),(32,5),(33,5),(36,4),(38,6),(39,6),(41,5),(42,5),(47,6),(48,6),(53,5),(54,5),(56,6),(57,6),(59,4),(62,5),(63,5),(66,4),(68,4),(69,4),(71,4),(74,4),(77,3),(78,3),(81,1),(83,3),(84,3),(87,3),(89,3),(92,1)]
private def case_1_0_2_fixed : List (Nat × Nat) := [(3,1),(5,0),(7,2)]
private def case_1_0_2_bounds : List (Nat × Nat) := [(11,17),(13,15),(17,13),(19,12),(23,11),(29,10),(31,10),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_0_2_small : WheelWeightedCover.mass case_1_0_2_weights < 256 := by decide
private theorem case_1_0_2_cap11 : WheelWeightedCover.commonBound
    case_1_0_2_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 11 17 256
    20599277278028142855720719 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap13 : WheelWeightedCover.commonBound
    case_1_0_2_weights (13,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 13 15 256
    955391167282093462800801861389 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap17 : WheelWeightedCover.commonBound
    case_1_0_2_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 17 13 256
    2738246160325025993546065896696372266759 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap19 : WheelWeightedCover.commonBound
    case_1_0_2_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 19 12 256
    201666990324452261108596326662635088272623884 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap23 : WheelWeightedCover.commonBound
    case_1_0_2_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 23 11 256
    384630722195523080178763172355553853688991259740998149 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap29 : WheelWeightedCover.commonBound
    case_1_0_2_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 29 10 256
    162815695464587513865624990852156031783949498036806665432248478794759 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap31 : WheelWeightedCover.commonBound
    case_1_0_2_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 31 10 256
    1794562631266505934669319698683754599638501724589084859556697569728203269 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap37 : WheelWeightedCover.commonBound
    case_1_0_2_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 37 9 256
    1989323449098399929147566809652307964528412628763475336460639113603401961297953547486724 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap41 : WheelWeightedCover.commonBound
    case_1_0_2_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 41 9 256
    2186245172954543008064025612682254277062664700536059105180970647511667240147470278565225245640709 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap43 : WheelWeightedCover.commonBound
    case_1_0_2_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 43 8 256
    704301191631583781267852161540854901481913458688616488577952103617364738761899441748609394552388715264 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap47 : WheelWeightedCover.commonBound
    case_1_0_2_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 47 8 256
    2348543705386725942015147151618939780569202919321919279238052537536727121676810355685090117964397455125513734 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap53 : WheelWeightedCover.commonBound
    case_1_0_2_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 53 8 256
    237335521698595573534565968600237979510419008395394843672030783754137295211651936036002433782525161872104162500543749 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap59 : WheelWeightedCover.commonBound
    case_1_0_2_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 59 7 256
    1120785368533834527496780499757848878544702018864456989905135231111382499337202845341208363362589565211514129302394562233588573785062113284 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap61 : WheelWeightedCover.commonBound
    case_1_0_2_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 61 7 256
    48778441884055912449864953496017981376200390681159038689164232599735216969112619149315182785044757413120832583966290255871748521858406918980864 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap67 : WheelWeightedCover.commonBound
    case_1_0_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 67 6 256
    3514776664881055419508069028619883303573461282090418068643996877638874799284578022171940381264448832476357367685011298953932301469950669785479644742014453679104 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap71 : WheelWeightedCover.commonBound
    case_1_0_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 71 6 256
    59198510788893860164629609407604252311634326134925221915411050770652481260382505277384087135969818719170350179899157799256315591491054102656397461752343304620390481924 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_cap73 : WheelWeightedCover.commonBound
    case_1_0_2_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_2_weights 73 6 256
    3864596721528047238555516520541394948551238964032569923879150662502289794770820807041471150669058547781182786381682076334790196199566302806548883155469072033306652631368704 (by decide) case_1_0_2_small (by decide) (by decide)
private theorem case_1_0_2_checked : WheelWeightedCover.valid
    case_1_0_2_weights case_1_0_2_fixed case_1_0_2_bounds := by
  have caps : case_1_0_2_bounds.all (WheelWeightedCover.commonBound case_1_0_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_0_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_0_2 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_0_2_weights case_1_0_2_fixed case_1_0_2_bounds a case_1_0_2_checked
  intro z membership
  simp only [case_1_0_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_0_2

private def case_1_0_3_weights : WheelWeightedCover.Points := [(2,1),(6,1),(8,2),(9,3),(11,2),(12,2),(14,2),(18,3),(21,4),(23,4),(26,2),(27,4),(29,2),(32,3),(33,4),(36,4),(39,5),(41,4),(42,5),(44,4),(47,5),(48,5),(51,5),(53,5),(54,5),(56,4),(57,3),(62,4),(63,5),(68,3),(69,4),(71,3),(72,4),(74,3),(77,3),(78,3),(81,3),(83,3),(84,2),(86,2),(89,2),(92,2),(93,3)]
private def case_1_0_3_fixed : List (Nat × Nat) := [(3,1),(5,0),(7,3)]
private def case_1_0_3_bounds : List (Nat × Nat) := [(11,16),(13,13),(17,11),(19,10),(23,10),(29,8),(31,9),(37,7),(41,8),(43,7),(47,7),(53,7),(59,6),(61,6),(67,5),(71,6),(73,5)]
private theorem case_1_0_3_small : WheelWeightedCover.mass case_1_0_3_weights < 256 := by decide
private theorem case_1_0_3_cap11 : WheelWeightedCover.commonBound
    case_1_0_3_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 11 16 256
    14578204743627352920493837 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap13 : WheelWeightedCover.commonBound
    case_1_0_3_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 13 13 256
    795081549527288849983704206602 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap17 : WheelWeightedCover.commonBound
    case_1_0_3_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 17 11 256
    2049706078552550557859591217101689981192 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap19 : WheelWeightedCover.commonBound
    case_1_0_3_weights (19,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 19 10 256
    156978733235586345840871725959301931098179587 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap23 : WheelWeightedCover.commonBound
    case_1_0_3_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 23 10 256
    290339020970554433660743218025790510429454628217751562 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap29 : WheelWeightedCover.commonBound
    case_1_0_3_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 29 8 256
    135643890060720960328257714795021803158694776269301249154500832460802 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap31 : WheelWeightedCover.commonBound
    case_1_0_3_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 31 9 256
    3547498256187421022469050007329382630158978597596784816494077267874744327 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap37 : WheelWeightedCover.commonBound
    case_1_0_3_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 37 7 256
    1997086506242131211190420787334230914556840947723117226405129356862892807979865282576387 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap41 : WheelWeightedCover.commonBound
    case_1_0_3_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 41 8 256
    6449679989983568947665105303458691397392786111324524772348671814079681428573314679127029173127172 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap43 : WheelWeightedCover.commonBound
    case_1_0_3_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 43 7 256
    703207557795122613754173916739239727386460583963428234319955263625859871690632429278441010173826892802 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap47 : WheelWeightedCover.commonBound
    case_1_0_3_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 47 7 256
    1808414485695783060452811810950334160120963599660665492596358040180768385062991514606156650294482813035013539077 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap53 : WheelWeightedCover.commonBound
    case_1_0_3_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 53 7 256
    3305280041730844446951982243464047240677012524313071038151877523896139323914917379619247698383412160083149990340120360846597 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap59 : WheelWeightedCover.commonBound
    case_1_0_3_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 59 6 256
    561119550826220527053605563006833743501100652909055898093837547008144750607853799734887462071489664156310915158863143970404170568980037632 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap61 : WheelWeightedCover.commonBound
    case_1_0_3_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 61 6 256
    561119550826220527053605563006833743501100652909055898071012958655044750860790498152311524571236658091368785092246019703969689392803873792 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap67 : WheelWeightedCover.commonBound
    case_1_0_3_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 67 5 256
    262689596283665946188109299390941885570948531028699450456687041345612808174085507180670251921398568895209329026528636652195421718672121165622076416262912 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap71 : WheelWeightedCover.commonBound
    case_1_0_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 71 6 256
    59140921177547305059470498672583031233256881380235246240620321154776628787516456560874155328754488322000684379098924594997274676266570221002515725161035400985794642947 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap73 : WheelWeightedCover.commonBound
    case_1_0_3_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 73 5 256
    992220068175602257547836657467286423231780825159008566140491391430498694559473426516124310444063950646350855416772563088924992136625088485811552476682656615242993148224406272 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_checked : WheelWeightedCover.valid
    case_1_0_3_weights case_1_0_3_fixed case_1_0_3_bounds := by
  have caps : case_1_0_3_bounds.all (WheelWeightedCover.commonBound case_1_0_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_0_3 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_0_3_weights case_1_0_3_fixed case_1_0_3_bounds a case_1_0_3_checked
  intro z membership
  simp only [case_1_0_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_0_3

private def case_1_0_4_weights : WheelWeightedCover.Points := [(2,2),(3,2),(6,2),(8,2),(9,2),(12,2),(14,3),(17,3),(21,2),(23,4),(24,4),(26,4),(27,4),(29,4),(33,4),(36,4),(38,4),(41,5),(42,5),(44,6),(47,6),(48,6),(51,6),(54,6),(56,6),(57,6),(59,6),(62,6),(63,5),(66,5),(68,6),(69,4),(71,4),(72,5),(77,4),(78,4),(83,4),(84,3),(86,4),(87,3),(89,4),(92,4),(93,2)]
private def case_1_0_4_fixed : List (Nat × Nat) := [(3,1),(5,0),(7,4)]
private def case_1_0_4_bounds : List (Nat × Nat) := [(11,20),(13,17),(17,15),(19,14),(23,12),(29,10),(31,10),(37,9),(41,10),(43,9),(47,9),(53,8),(59,8),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_0_4_small : WheelWeightedCover.mass case_1_0_4_weights < 256 := by decide
private theorem case_1_0_4_cap11 : WheelWeightedCover.commonBound
    case_1_0_4_weights (11,20) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 11 20 256
    13350352781051787310404627 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap13 : WheelWeightedCover.commonBound
    case_1_0_4_weights (13,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 13 17 256
    1271690882522750635630268452872 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap17 : WheelWeightedCover.commonBound
    case_1_0_4_weights (17,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 17 15 256
    2393986473648201592637052345351154501647 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap19 : WheelWeightedCover.commonBound
    case_1_0_4_weights (19,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 19 14 256
    134591891291697337089494236432438432109560842 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap23 : WheelWeightedCover.commonBound
    case_1_0_4_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 23 12 256
    577692165417105203361095402696353061886239852961991692 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap29 : WheelWeightedCover.commonBound
    case_1_0_4_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 29 10 256
    270655485315754786610307891249593596374084007848253396775809474496007 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap31 : WheelWeightedCover.commonBound
    case_1_0_4_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 31 10 256
    7095157850807310123783302811149060223114323058074736836617094331827094792 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap37 : WheelWeightedCover.commonBound
    case_1_0_4_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 37 9 256
    1999036763338697916161549994808745222336487830230935080307823662036696409727509217805312 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap41 : WheelWeightedCover.commonBound
    case_1_0_4_weights (41,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 41 10 256
    130883540065500582703923237377797249285672375152162171775193980024975340283697139477998012677 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap43 : WheelWeightedCover.commonBound
    case_1_0_4_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 43 9 256
    704303277458645822867776387329832439615907339856070075413425645602119780514199933405701447903569119492 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap47 : WheelWeightedCover.commonBound
    case_1_0_4_weights (47,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 47 9 256
    1211903017940678629654905705300258966174629415969490626067555314086183080064961915199781035632469409388474533382 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap53 : WheelWeightedCover.commonBound
    case_1_0_4_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 53 8 256
    3966336050077013347351032170771188906978811716421150948725941063639194994056954544153395630287015696122802916907891162220032 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap59 : WheelWeightedCover.commonBound
    case_1_0_4_weights (59,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 59 8 256
    1120785379407902450462664018658590762439490326494369969400453094049614104798370288933934353658810219914063122505666106129377327636581318662 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap61 : WheelWeightedCover.commonBound
    case_1_0_4_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 61 7 256
    73167102433410475825456647737295993881745208459036755718230876398875266212680150695899887432914184057330100147192660362264552353069503269504512 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap67 : WheelWeightedCover.commonBound
    case_1_0_4_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 67 6 256
    4393470765582360400407921747132689367027368188800313794468997527635047066332130158026028301469509627334452987287379657992139969528103640015116208085608966784512 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap71 : WheelWeightedCover.commonBound
    case_1_0_4_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 71 6 256
    59313683860728266693334540093253731960027453835060657691114155938311994298619962414416390431621998530173355440214299059929672576346218603224440749981188129749819589892 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_cap73 : WheelWeightedCover.commonBound
    case_1_0_4_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_4_weights 73 6 256
    1240516604202223789375474650323708030773687632863219469629630206830093582986943194896080613489187579147949350919467639088040194605332547531117166763501939632133944688897032192 (by decide) case_1_0_4_small (by decide) (by decide)
private theorem case_1_0_4_checked : WheelWeightedCover.valid
    case_1_0_4_weights case_1_0_4_fixed case_1_0_4_bounds := by
  have caps : case_1_0_4_bounds.all (WheelWeightedCover.commonBound case_1_0_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_0_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_0_4 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_0_4_weights case_1_0_4_fixed case_1_0_4_bounds a case_1_0_4_checked
  intro z membership
  simp only [case_1_0_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_0_4

private def case_1_0_5_weights : WheelWeightedCover.Points := [(2,4),(3,24),(6,15),(8,16),(9,33),(11,22),(14,16),(17,23),(18,15),(21,36),(23,32),(24,24),(27,24),(29,33),(32,29),(36,34),(38,36),(39,42),(41,42),(42,33),(44,36),(48,42),(51,42),(53,40),(56,27),(57,42),(59,33),(62,18),(63,42),(66,30),(69,35),(71,36),(72,29),(74,15),(77,27),(78,20),(81,26),(83,18),(84,19),(86,18),(87,26),(92,6),(93,22)]
private def case_1_0_5_fixed : List (Nat × Nat) := [(3,1),(5,0),(7,5)]
private def case_1_0_5_bounds : List (Nat × Nat) := [(11,127),(13,116),(17,104),(19,94),(23,83),(29,69),(31,71),(37,64),(41,61),(43,62),(47,60),(53,51),(59,42),(61,51),(67,42),(71,42),(73,42)]
private theorem case_1_0_5_small : WheelWeightedCover.mass case_1_0_5_weights < 2048 := by decide
private theorem case_1_0_5_cap11 : WheelWeightedCover.commonBound
    case_1_0_5_weights (11,127) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 11 127 2048
    118203383478858680812297521780127859 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap13 : WheelWeightedCover.commonBound
    case_1_0_5_weights (13,116) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 13 116 2048
    571908429666214201183889422469389093150782 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap17 : WheelWeightedCover.commonBound
    case_1_0_5_weights (17,104) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 17 104 2048
    1823440919588803328085087484933607374999455754161889345 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap19 : WheelWeightedCover.commonBound
    case_1_0_5_weights (19,94) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 19 94 2048
    16891289028981107969816796887369085265676256855745621636819022 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap23 : WheelWeightedCover.commonBound
    case_1_0_5_weights (23,83) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 23 83 2048
    248513445568646650997597412971726634600645463468080014129563066572042313 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap29 : WheelWeightedCover.commonBound
    case_1_0_5_weights (29,69) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 29 69 2048
    31301861064226860809626475686851491036637321555830063792712158244745044305440620046339136358459 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap31 : WheelWeightedCover.commonBound
    case_1_0_5_weights (31,71) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 31 71 2048
    13158765349787027678109561913097342001924700855435087192567430892230448801754047575800269870540666920 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap37 : WheelWeightedCover.commonBound
    case_1_0_5_weights (37,64) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 37 64 2048
    5489567692521439110452310973421932292958483949808458655237255997507880334104105283895299524614298531178797623960133509135 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap41 : WheelWeightedCover.commonBound
    case_1_0_5_weights (41,61) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 41 61 2048
    73877808375636749932754172119701353156476540952074966233782391458247358236815625339100479512678465864719699951652553161737783029635114 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap43 : WheelWeightedCover.commonBound
    case_1_0_5_weights (43,62) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 43 62 2048
    393336095203926459627904089090302620903930762935030203523961140064701620022343812657393006033510641643959060201172668957758823770453457367058 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap47 : WheelWeightedCover.commonBound
    case_1_0_5_weights (47,60) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 47 60 2048
    4609549534784306487229180322096613307368061595362151130493532768745167938771197298886886761021348246781905090581897788562910027321895822962641982344744960 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap53 : WheelWeightedCover.commonBound
    case_1_0_5_weights (53,51) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 53 51 2048
    317012843721914625809154540758315493171491217254653487074550186995985830020933788035246890696465347310945122269066902224446051461657648285762365155841271020501578360553512 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap59 : WheelWeightedCover.commonBound
    case_1_0_5_weights (59,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 59 42 2048
    23398761633759009165917253023810062146592707616207843342755501656383567042887372906525674393758037998327795741745944759982634044541502314819135334277537954912529147519719081628829627443052577 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap61 : WheelWeightedCover.commonBound
    case_1_0_5_weights (61,51) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 61 51 2048
    77087020074106244173170401367165146035458135451179284794909379537927809608724856008930169380627820289395556173853062807777641111685313683677753244970289058186093137893739485792631426739045855694848 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap67 : WheelWeightedCover.commonBound
    case_1_0_5_weights (67,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 67 42 2048
    10590052346882158891123523446894069690246187098313250345615015766452016281720432862223262562914276705066799497614153110599976458000087499084712453178444634033143690943531065331493895566314061378550034176411668121405882368 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap71 : WheelWeightedCover.commonBound
    case_1_0_5_weights (71,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 71 42 2048
    106129166476458827210581928610239909060157762266582869500396885757552092610247311245745324090744017891560898920690993955067288465178137598040221588884930024152896321124620376244475781072866457553696953004988383800708949178748823588 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap73 : WheelWeightedCover.commonBound
    case_1_0_5_weights (73,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 73 42 2048
    755818866296436745135549693717125866996620481529086652792455689853930067842639370492586164764030557379071881063608610509013213240461967778829858643492180374856272157777603333848186591463249354497775445327292317951979001720834922648086542336 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_checked : WheelWeightedCover.valid
    case_1_0_5_weights case_1_0_5_fixed case_1_0_5_bounds := by
  have caps : case_1_0_5_bounds.all (WheelWeightedCover.commonBound case_1_0_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_0_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_0_5_weights case_1_0_5_fixed case_1_0_5_bounds a case_1_0_5_checked
  intro z membership
  simp only [case_1_0_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_0_5

private def case_1_0_6_weights : WheelWeightedCover.Points := [(2,22),(3,6),(8,26),(9,18),(11,19),(12,18),(14,26),(17,20),(18,27),(21,15),(23,29),(24,36),(26,35),(29,30),(32,42),(33,18),(36,33),(38,42),(39,27),(42,40),(44,42),(47,42),(51,36),(53,33),(54,42),(56,42),(57,36),(59,34),(63,29),(66,33),(68,24),(71,24),(72,32),(74,36),(77,15),(78,23),(81,16),(84,22),(86,33),(87,16),(89,15),(92,24),(93,4)]
private def case_1_0_6_fixed : List (Nat × Nat) := [(3,1),(5,0),(7,6)]
private def case_1_0_6_bounds : List (Nat × Nat) := [(11,127),(13,116),(17,104),(19,94),(23,83),(29,69),(31,71),(37,64),(41,61),(43,62),(47,60),(53,51),(59,42),(61,51),(67,42),(71,42),(73,42)]
private theorem case_1_0_6_small : WheelWeightedCover.mass case_1_0_6_weights < 2048 := by decide
private theorem case_1_0_6_cap11 : WheelWeightedCover.commonBound
    case_1_0_6_weights (11,127) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 11 127 2048
    149357157200610478637567664848107647 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap13 : WheelWeightedCover.commonBound
    case_1_0_6_weights (13,116) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 13 116 2048
    604604751319757115712961947882756981891157 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap17 : WheelWeightedCover.commonBound
    case_1_0_6_weights (17,104) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 17 104 2048
    3834747050476497367807383395106695335854516790221725776 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap19 : WheelWeightedCover.commonBound
    case_1_0_6_weights (19,94) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 19 94 2048
    27737930414971633154081036722380340150610075938408032070881358 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap23 : WheelWeightedCover.commonBound
    case_1_0_6_weights (23,83) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 23 83 2048
    169814098902375809977920016506417992403962305947753572254993186746685100085 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap29 : WheelWeightedCover.commonBound
    case_1_0_6_weights (29,69) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 29 69 2048
    35992905014256036043353921792078776747032738531999174550733951136357728147388199179134655598638 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap31 : WheelWeightedCover.commonBound
    case_1_0_6_weights (31,71) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 31 71 2048
    52526074934520511317750055448590375186716229057904261888967342034345489871297017461350547862436591620 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap37 : WheelWeightedCover.commonBound
    case_1_0_6_weights (37,64) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 37 64 2048
    5328413025773913988025258913568900925650242167064546338074872773107628051918344129682451523764959401438782600038492229668 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap41 : WheelWeightedCover.commonBound
    case_1_0_6_weights (41,61) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 41 61 2048
    45464879747651057781671924878022698672251781999425947843812774255470461006070017169222157192484166305479345107192595276461668929978368 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap43 : WheelWeightedCover.commonBound
    case_1_0_6_weights (43,62) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 43 62 2048
    476468950007315260915198626220124167927609913549476297081010561813889174568145945429788507136907573387920451305057204613480449983800389259297 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap47 : WheelWeightedCover.commonBound
    case_1_0_6_weights (47,60) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 47 60 2048
    840445136393015206429413829172307412392958464927802298121615844394072759129457355111141760583872065961643361337160226659574669946201544071246754869149738 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap53 : WheelWeightedCover.commonBound
    case_1_0_6_weights (53,51) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 53 51 2048
    271725294587168997455251870497159341020177360467329659894259728951257480284899488388389876087717084780847866686628743407275116982638296183486775683749595331549120935579681 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap59 : WheelWeightedCover.commonBound
    case_1_0_6_weights (59,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 59 42 2048
    20061209464531733657575131379819120867360654524478035802641062934220236609348572103815712487767791547870155053803363803487648695185177502744175636440919999901433727916778556798833623478304802 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap61 : WheelWeightedCover.commonBound
    case_1_0_6_weights (61,51) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 61 51 2048
    79422986332776638897839172887162051202862189214837455749558385992653516331005265292712669065048183379439710575254058398656166961410526080692108202143688606363468302024434596499222314823790610087936 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap67 : WheelWeightedCover.commonBound
    case_1_0_6_weights (67,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 67 42 2048
    11649057580863146715109706769814709483303261876349393312947361154540406154797202999205654951381782317395637541330563059464012443231922060304474410151853074329734212738198058302190911189261614199444425771533956558580924416 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap71 : WheelWeightedCover.commonBound
    case_1_0_6_weights (71,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 71 42 2048
    35534330778254715304117620149589488212007594656946033403662387304036515090784043736050619036632882853427391798190285010513886033625666827917143050612090574261600218019812387221924014953435254660073866115825652201237423616753688 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap73 : WheelWeightedCover.commonBound
    case_1_0_6_weights (73,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 73 42 2048
    833807041587108376373081499114728977965628325623753807131511999247000542940213808642137550494883319488639761198789483993575209473784747846506918251801842195353923497469086560051246084102445283338425290611125707602828728888044966036618944512 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_checked : WheelWeightedCover.valid
    case_1_0_6_weights case_1_0_6_fixed case_1_0_6_bounds := by
  have caps : case_1_0_6_bounds.all (WheelWeightedCover.commonBound case_1_0_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_0_6 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_0_6_weights case_1_0_6_fixed case_1_0_6_bounds a case_1_0_6_checked
  intro z membership
  simp only [case_1_0_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_0_6

end WheelWeighted73
