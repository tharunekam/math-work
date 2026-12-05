prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_1_6_weights : WheelWeightedCover.Points := [(2,2),(4,1),(5,3),(7,2),(8,3),(10,2),(14,2),(17,4),(19,2),(22,2),(23,4),(25,2),(28,3),(29,4),(32,4),(35,5),(37,4),(38,5),(40,3),(43,5),(44,5),(47,5),(49,5),(50,5),(52,5),(53,3),(58,4),(59,5),(64,4),(65,5),(67,4),(68,3),(70,3),(73,4),(74,3),(77,3),(79,3),(80,3),(82,3),(85,3),(88,2),(89,3),(92,2),(94,2),(95,2)]
private def case_0_1_6_fixed : List (Nat × Nat) := [(3,0),(5,1),(7,6)]
private def case_0_1_6_bounds : List (Nat × Nat) := [(11,16),(13,15),(17,10),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,7),(47,8),(53,7),(59,7),(61,6),(67,5),(71,6),(73,5)]
private theorem case_0_1_6_small : WheelWeightedCover.mass case_0_1_6_weights < 256 := by decide
private theorem case_0_1_6_cap11 : WheelWeightedCover.commonBound
    case_0_1_6_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 11 16 256
    19376165911941550787332876 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap13 : WheelWeightedCover.commonBound
    case_0_1_6_weights (13,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 13 15 256
    1112923858798961017743901199626 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap17 : WheelWeightedCover.commonBound
    case_0_1_6_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 17 10 256
    3074556460317247170567691371016698333706 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap19 : WheelWeightedCover.commonBound
    case_0_1_6_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 19 11 256
    134418004322975637444525733526167071438276361 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap23 : WheelWeightedCover.commonBound
    case_0_1_6_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 23 10 256
    482283899776830047518628393864665028019042527285217286 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap29 : WheelWeightedCover.commonBound
    case_0_1_6_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 29 9 256
    81195780128217451137628161844326456643779281046818437827367163725576 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap31 : WheelWeightedCover.commonBound
    case_0_1_6_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 31 8 256
    3561517532529276126204399828353194393249100160585499496568513893910447616 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap37 : WheelWeightedCover.commonBound
    case_0_1_6_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 37 8 256
    1999006379493132138941324294700749025103022353062968112863042876722621614755055940011271 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap41 : WheelWeightedCover.commonBound
    case_0_1_6_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 41 8 256
    6433253457205576453598845575658902841226352715468736888885614613834839654987210410916203920293891 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap43 : WheelWeightedCover.commonBound
    case_0_1_6_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 43 7 256
    419958572314399712460157671404313184788778451808154217747442881498638535536894637602579304904070006021 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap47 : WheelWeightedCover.commonBound
    case_0_1_6_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 47 8 256
    4743134738499014853435459885159742298618043938867889259478887898313488001515445808337421424153375963160707591 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap53 : WheelWeightedCover.commonBound
    case_0_1_6_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 53 7 256
    846164601736246143065906028234411700391728069929461919599210922392313026160225054018181144794306286764732127133278797547307011 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap59 : WheelWeightedCover.commonBound
    case_0_1_6_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 59 7 256
    190536410541878387772675589737678864724229840581493264062671983611386572837258053651519243643132436113463678131331763214324106231993707134981 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap61 : WheelWeightedCover.commonBound
    case_0_1_6_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 61 6 256
    61162187783901101656944496484135458273876537314506711053282064717792023429150137194332865271656283814107151175871877968785478885039646246567936 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap67 : WheelWeightedCover.commonBound
    case_0_1_6_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 67 5 256
    17215625382046355838040831998797963372179989849098906973534367400449798296663915723062207010598406920675671538053783168199130387791573544850859176326827475716 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap71 : WheelWeightedCover.commonBound
    case_0_1_6_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 71 6 256
    11322060932554309049487086585589244183649313994930267728959755496875509671507510273986838406226522119767958997841206133648374033374911166927762865684743677288193552941056 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_cap73 : WheelWeightedCover.commonBound
    case_0_1_6_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_6_weights 73 5 256
    11322060932554309049487086585589244183649313994930267728959755496875509671507510273986838406226522119767958997828603081882246922545984385973616230784775348863762255971076 (by decide) case_0_1_6_small (by decide) (by decide)
private theorem case_0_1_6_checked : WheelWeightedCover.valid
    case_0_1_6_weights case_0_1_6_fixed case_0_1_6_bounds := by
  have caps : case_0_1_6_bounds.all (WheelWeightedCover.commonBound case_0_1_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_1_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_1_6 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_1_6_weights case_0_1_6_fixed case_0_1_6_bounds a case_0_1_6_checked
  intro z membership
  simp only [case_0_1_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_1_6

end WheelWeighted73
