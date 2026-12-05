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

end WheelWeighted73
