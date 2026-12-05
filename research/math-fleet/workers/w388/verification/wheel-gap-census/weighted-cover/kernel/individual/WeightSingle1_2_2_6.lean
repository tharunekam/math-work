prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_2_6_weights : WheelWeightedCover.Points := [(3,1),(5,3),(8,3),(11,3),(14,3),(15,1),(18,2),(20,4),(21,2),(24,4),(26,4),(29,4),(33,3),(35,5),(36,4),(38,5),(41,4),(45,5),(48,5),(53,5),(54,5),(56,5),(59,5),(60,5),(63,4),(66,4),(68,4),(69,4),(71,2),(74,4),(75,3),(78,3),(80,3),(81,3),(84,3),(89,2),(90,3),(95,1)]
private def case_1_2_2_6_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,6)]
private def case_1_2_2_6_bounds : List (Nat × Nat) := [(13,14),(17,12),(19,11),(23,10),(29,9),(31,9),(37,8),(41,7),(43,8),(47,6),(53,6),(59,5),(61,7),(67,6),(71,5),(73,6)]
private theorem case_1_2_2_6_small : WheelWeightedCover.mass case_1_2_2_6_weights < 256 := by decide
private theorem case_1_2_2_6_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 13 14 256
    637857134020995201377057442823 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (17,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 17 12 256
    2048381941600642995809229198284171053828 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 19 11 256
    223707761128953646835694911325452602922632198 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 23 10 256
    863914078983372279930737250352903962946475631730689028 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 29 9 256
    529449182576082844918280532666411636950337858355804085200871687428 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 31 9 256
    62331608972600095635731266760807555499550439513376251889982850528969728 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 37 8 256
    1999021556594297925300902858326698165532431969394655225308532529833425422084654965458948 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (41,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 41 7 256
    6433155552661309997066957889035146079990839397250180557892008582239466803407859107078625585987588 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 43 8 256
    3827689029494824918414868543474433985348136747834413124286416319892369554179387963303183394567159808 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 47 6 256
    11742820703772134334404869366784152125046897743642542867356891393051255194943851408607936845569235720802928128 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 53 6 256
    197010042724685452101858614191712142358181168525897026661636989916603788488745267622465621826030238364623721660941573 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 59 5 256
    3634249291486736722429481555011998981738502090846251745193537049402779597524215789746951709680913142551635186160704742094792679906870533 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 61 7 256
    15669714406587569671663894692289710863164142002537283062931757137040217998438549325997673758970506723604002787651671147092835551944945524785020928 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 67 6 256
    3514776611483886749138219477543485588102988905249326480508114355316708599809292320253560209610894372493085399683786890013629733169850638870702639255384385389568 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 71 5 256
    59198510788893806767460939037754701235236610664452845074319462634769958938216305802098385217589647038655945142618231623008779749668007869414144025533703677313240006658 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_6_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_6_weights 73 6 256
    1932327960019418066154443406405031426850698901463881952173691945188394341103718428573898981676178878628270463960887429814351115562313594247602807341604209441943011339731968 (by decide) case_1_2_2_6_small (by decide) (by decide)
private theorem case_1_2_2_6_checked : WheelWeightedCover.valid
    case_1_2_2_6_weights case_1_2_2_6_fixed case_1_2_2_6_bounds := by
  have caps : case_1_2_2_6_bounds.all (WheelWeightedCover.commonBound case_1_2_2_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_6 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_6_weights case_1_2_2_6_fixed case_1_2_2_6_bounds a case_1_2_2_6_checked
  intro z membership
  simp only [case_1_2_2_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_6

end WheelWeighted73
