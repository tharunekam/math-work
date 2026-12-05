prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_2_2_weights : WheelWeightedCover.Points := [(3,2),(5,2),(6,2),(8,2),(11,2),(14,2),(15,3),(18,3),(20,2),(21,3),(26,3),(29,4),(33,5),(36,4),(38,4),(39,5),(41,4),(45,5),(48,5),(50,3),(53,5),(54,3),(56,4),(59,4),(60,4),(63,5),(66,4),(69,4),(71,3),(74,2),(75,4),(78,3),(80,2),(81,3),(83,3),(84,3),(89,2),(95,1)]
private def case_1_2_2_2_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,2)]
private def case_1_2_2_2_bounds : List (Nat × Nat) := [(13,13),(17,11),(19,11),(23,10),(29,7),(31,8),(37,8),(41,7),(43,7),(47,7),(53,6),(59,5),(61,6),(67,6),(71,5),(73,5)]
private theorem case_1_2_2_2_small : WheelWeightedCover.mass case_1_2_2_2_weights < 128 := by decide
private theorem case_1_2_2_2_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 13 13 128
    79194151136096455963641227 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 17 11 128
    57523139665980314147340472612438912 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 19 11 128
    939780097603278758366155319211907515269 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 23 10 128
    114726184272684372857299385266047104537369640964 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 29 7 128
    3175619983125889061842670174132343203405053721911022944772 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 31 8 128
    103247357200591357643482208341071713766804942644435565357924992 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 37 8 128
    28949364806833389133235833935324666728121179863228955210907161005111646438402 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (41,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 41 7 128
    5934723474078252826560468250596261754743388368205085858206512907299478409255403438468 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 43 7 128
    1746536051494019740168151696935615301990423467477112296447718975972267812275890967101440 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 47 7 128
    333748039014739296264156235406611272214959010590555802916592053710262753395234768926410115384064 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 53 6 128
    6881195768535893105834314049870501119378794425995905120075314342617680932966538794215364625788235275043205 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 59 5 128
    40349525363231331504407602123907071518029563371740077641749916524205638453150495469690553482691027321524760677491671556 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 61 6 128
    10915356197014110229125357070644717533553689643135767628004332979962478810777207895525548243191523032192864223105157108808630272 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 67 6 128
    47634131027585476332381661266938636145648008120653281936612607206840844500735606015006390237456725145984522715832292916489782648055324016640 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 71 5 128
    99896001244242778989687443735042588722591286213287197480774959320619102483077000579455709870794588445694617120465064019748380418839745893266096131 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_2_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_2_weights 73 5 128
    1227621373962297444033935823754084724669963358552362583253715037995370792754236035081805740332084853145906617971157509191555597607846068225928243249408 (by decide) case_1_2_2_2_small (by decide) (by decide)
private theorem case_1_2_2_2_checked : WheelWeightedCover.valid
    case_1_2_2_2_weights case_1_2_2_2_fixed case_1_2_2_2_bounds := by
  have caps : case_1_2_2_2_bounds.all (WheelWeightedCover.commonBound case_1_2_2_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_2 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_2_weights case_1_2_2_2_fixed case_1_2_2_2_bounds a case_1_2_2_2_checked
  intro z membership
  simp only [case_1_2_2_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_2

end WheelWeighted73
