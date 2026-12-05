prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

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

end WheelWeighted73
