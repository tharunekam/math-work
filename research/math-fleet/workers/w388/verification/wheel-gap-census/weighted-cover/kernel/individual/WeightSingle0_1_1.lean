prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_1_1_weights : WheelWeightedCover.Points := [(2,10),(4,10),(5,18),(7,16),(10,13),(13,11),(14,9),(17,25),(19,26),(20,22),(23,21),(25,22),(28,19),(32,29),(34,23),(35,29),(37,29),(38,25),(40,26),(44,29),(47,29),(49,28),(52,29),(53,29),(55,24),(58,16),(59,29),(62,15),(65,26),(67,25),(68,19),(70,9),(73,12),(74,16),(77,19),(79,15),(80,9),(82,14),(83,16),(88,2),(89,16),(94,8),(95,13)]
private def case_0_1_1_fixed : List (Nat × Nat) := [(3,0),(5,1),(7,1)]
private def case_0_1_1_bounds : List (Nat × Nat) := [(11,85),(13,79),(17,75),(19,65),(23,54),(29,50),(31,49),(37,45),(41,41),(43,42),(47,47),(53,34),(59,37),(61,36),(67,32),(71,29),(73,29)]
private theorem case_0_1_1_small : WheelWeightedCover.mass case_0_1_1_weights < 1024 := by decide
private theorem case_0_1_1_cap11 : WheelWeightedCover.commonBound
    case_0_1_1_weights (11,85) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 11 85 1024
    86263461688143353681853903098954 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap13 : WheelWeightedCover.commonBound
    case_0_1_1_weights (13,79) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 13 79 1024
    87787561261645134654469548850885508162 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap17 : WheelWeightedCover.commonBound
    case_0_1_1_weights (17,75) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 17 75 1024
    36641798365329483961145751182130342046260655089731 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap19 : WheelWeightedCover.commonBound
    case_0_1_1_weights (19,65) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 19 65 1024
    56799672556855695991205460816930711633031968825325708352 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap23 : WheelWeightedCover.commonBound
    case_0_1_1_weights (23,54) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 23 54 1024
    32103855061723361499213898717967660698534853550014629947435670083605 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap29 : WheelWeightedCover.commonBound
    case_0_1_1_weights (29,50) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 29 50 1024
    36910753485278733172349848308065939894567053419842788217141568467234343838837653928976 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap31 : WheelWeightedCover.commonBound
    case_0_1_1_weights (31,49) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 31 49 1024
    93308818974909876319708111247528577775827793799129767243423034369933059909097903657999 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap37 : WheelWeightedCover.commonBound
    case_0_1_1_weights (37,45) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 37 45 1024
    28249073987026020728594079892573897293283717752233265873224758471660143508448112584725725256574419913439994925 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap41 : WheelWeightedCover.commonBound
    case_0_1_1_weights (41,41) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 41 41 1024
    67161290960631246947411732632740510192067525131819908309254331732851984747863907658695520469815477482529755507056982376462 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap43 : WheelWeightedCover.commonBound
    case_0_1_1_weights (43,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 43 42 1024
    108489860734258595810462787352675092233951033782265331135017616508701479715747497602547688814051377957379599755409956566016 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap47 : WheelWeightedCover.commonBound
    case_0_1_1_weights (47,47) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 47 47 1024
    82337242564931275016560431617738741553601756443471537018923902618818575561495351123662111999489569669831021734707049258952841419043877 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap53 : WheelWeightedCover.commonBound
    case_0_1_1_weights (53,34) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 53 34 1024
    99539566161400703710792264552961555463050545998895921580956340707721099729456028384960921886218456324821400917615186996955838118237142681554268353692541386781 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap59 : WheelWeightedCover.commonBound
    case_0_1_1_weights (59,37) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 59 37 1024
    63316582865567107079298744604884867902961506814228396539119202981184475144860145396076594160394122139314784824499149163216385824815300736032092359754298575802974077871695331357 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap61 : WheelWeightedCover.commonBound
    case_0_1_1_weights (61,36) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 61 36 1024
    117578894217190563002450224571795972152435130193367617165947383422735969873989554577133072594970365105679039369292502002662002832737302157060037789448684682123707319114463616973824 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap67 : WheelWeightedCover.commonBound
    case_0_1_1_weights (67,32) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 67 32 1024
    121470419068839562176005788134331718057574885275042034050473234512665614919776799596770916150262404823536910349212405059672441969892181903051554180160599922321417394586941335338872795708658754276377 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap71 : WheelWeightedCover.commonBound
    case_0_1_1_weights (71,29) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 71 29 1024
    47341318549081257951275991966557003701082328254723979566940593957820981418445296277353253417654340237793323831294627931466631844256840364685251574387036966043968301566802331789058125203721674486817100951357227008 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_cap73 : WheelWeightedCover.commonBound
    case_0_1_1_weights (73,29) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_1_weights 73 29 1024
    47341318549081257951275991966557003701082328254723979566940593957820981418445296277353253417654340237793323831294627931466631844256840364662268780970345092125752147627282565931967435453585217729668156046769668108 (by decide) case_0_1_1_small (by decide) (by decide)
private theorem case_0_1_1_checked : WheelWeightedCover.valid
    case_0_1_1_weights case_0_1_1_fixed case_0_1_1_bounds := by
  have caps : case_0_1_1_bounds.all (WheelWeightedCover.commonBound case_0_1_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_1_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_1_1 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_1_1_weights case_0_1_1_fixed case_0_1_1_bounds a case_0_1_1_checked
  intro z membership
  simp only [case_0_1_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_1_1

end WheelWeighted73
