prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_4_3_weights : WheelWeightedCover.Points := [(5,2),(6,2),(8,1),(11,2),(12,2),(15,2),(18,2),(20,2),(21,3),(23,3),(26,3),(27,3),(30,3),(32,3),(33,4),(35,4),(36,3),(41,4),(42,3),(47,4),(48,4),(50,4),(51,4),(53,4),(56,4),(57,4),(60,2),(62,3),(63,3),(65,4),(68,3),(71,3),(72,2),(75,2),(77,3),(78,2),(81,2),(83,3),(86,1),(90,1),(92,2),(93,1),(95,2)]
private def case_1_4_3_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,3)]
private def case_1_4_3_bounds : List (Nat × Nat) := [(11,13),(13,11),(17,9),(19,8),(23,8),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,6),(59,6),(61,4),(67,4),(71,5),(73,4)]
private theorem case_1_4_3_small : WheelWeightedCover.mass case_1_4_3_weights < 128 := by decide
private theorem case_1_4_3_cap11 : WheelWeightedCover.commonBound
    case_1_4_3_weights (11,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 11 13 128
    11917395546360248468873 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap13 : WheelWeightedCover.commonBound
    case_1_4_3_weights (13,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 13 11 128
    194801233777384010943677577 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap17 : WheelWeightedCover.commonBound
    case_1_4_3_weights (17,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 17 9 128
    41865451103536193850257256279556999 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap19 : WheelWeightedCover.commonBound
    case_1_4_3_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 19 8 128
    683254670685901258816442993408907231878 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap23 : WheelWeightedCover.commonBound
    case_1_4_3_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 23 8 128
    69224377425736726834773472520849904198182093445 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap29 : WheelWeightedCover.commonBound
    case_1_4_3_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 29 7 128
    507679137978630444964739460114275022953509863838016132383104 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap31 : WheelWeightedCover.commonBound
    case_1_4_3_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 31 7 128
    8253336625956911104785846344414891820784810524967403717795087108 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap37 : WheelWeightedCover.commonBound
    case_1_4_3_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 37 6 128
    22051590388742164471834889068795151657465283731275830597015758472607675973888 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap41 : WheelWeightedCover.commonBound
    case_1_4_3_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 41 6 128
    3885339680773973135519302042297239049398810370191879399589596313954165332363960124164 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap43 : WheelWeightedCover.commonBound
    case_1_4_3_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 43 6 128
    96486536107339536113822512963343772349964609537224008175214781751623158601889929234481153 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap47 : WheelWeightedCover.commonBound
    case_1_4_3_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 47 6 128
    8677451503981372919344926397054326234759227142126110235517974588477841242603606207716631540400900 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap53 : WheelWeightedCover.commonBound
    case_1_4_3_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 53 6 128
    1183445850161563894168400125229444697231850605573754777518728603155309431377941980155290896106120328274509828 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap59 : WheelWeightedCover.commonBound
    case_1_4_3_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 59 6 128
    5204847429759369409958615447833300598872007153411017376711503509278939739760170875816265314582374115464893071450452263168 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap61 : WheelWeightedCover.commonBound
    case_1_4_3_weights (61,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 61 4 128
    5415375701177146281983500162019908191574890034850530685820902168298924300500156975459496915059243660984248290230334059123360128 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap67 : WheelWeightedCover.commonBound
    case_1_4_3_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 67 4 128
    372158595215512099748041445461270035725375963281852463955206968274987932503898912856786984208558712517467447969238174218606337355457495424 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap71 : WheelWeightedCover.commonBound
    case_1_4_3_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 71 5 128
    585328225342843758896149228627664143597897877125645372638555885136725476016638557671269377630838833626877601654979254845484421607731187620512003 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap73 : WheelWeightedCover.commonBound
    case_1_4_3_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 73 4 128
    105976021515965818384520775330942751180677929838542099685166930680668216795326814730984426910320524717850523667749783053873573028091006585706463923044352 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_checked : WheelWeightedCover.valid
    case_1_4_3_weights case_1_4_3_fixed case_1_4_3_bounds := by
  have caps : case_1_4_3_bounds.all (WheelWeightedCover.commonBound case_1_4_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_3 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_3_weights case_1_4_3_fixed case_1_4_3_bounds a case_1_4_3_checked
  intro z membership
  simp only [case_1_4_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_3

end WheelWeighted73
