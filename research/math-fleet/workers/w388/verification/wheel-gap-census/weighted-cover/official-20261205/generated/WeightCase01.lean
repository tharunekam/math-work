prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_1_0_weights : WheelWeightedCover.Points := [(2,2),(4,1),(5,1),(8,2),(10,2),(13,1),(17,2),(19,2),(20,3),(22,2),(23,2),(25,2),(29,2),(32,3),(34,3),(37,3),(38,4),(40,2),(43,3),(44,4),(47,3),(50,4),(52,4),(53,4),(55,3),(58,4),(59,4),(62,4),(64,3),(65,3),(67,2),(68,3),(73,2),(74,3),(79,2),(80,3),(82,2),(83,2),(85,1),(88,2),(89,2),(92,2),(94,2),(95,1)]
private def case_0_1_0_fixed : List (Nat × Nat) := [(3,0),(5,1),(7,0)]
private def case_0_1_0_bounds : List (Nat × Nat) := [(11,12),(13,10),(17,10),(19,8),(23,8),(29,6),(31,6),(37,6),(41,6),(43,6),(47,5),(53,5),(59,5),(61,5),(67,4),(71,4),(73,4)]
private theorem case_0_1_0_small : WheelWeightedCover.mass case_0_1_0_weights < 128 := by decide
private theorem case_0_1_0_cap11 : WheelWeightedCover.commonBound
    case_0_1_0_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 11 12 128
    13079612476061707797643 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap13 : WheelWeightedCover.commonBound
    case_0_1_0_weights (13,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 13 10 128
    175457212329759782746572040 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap17 : WheelWeightedCover.commonBound
    case_0_1_0_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 17 10 128
    31358207239285388529454094814937609 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap19 : WheelWeightedCover.commonBound
    case_0_1_0_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 19 8 128
    430690925058103731301059220092584330119 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap23 : WheelWeightedCover.commonBound
    case_0_1_0_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 23 8 128
    115261478039752072525059051942894966478574027140 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap29 : WheelWeightedCover.commonBound
    case_0_1_0_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 29 6 128
    803221487876123040735145307155827887519780465605466981126 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap31 : WheelWeightedCover.commonBound
    case_0_1_0_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 31 6 128
    3317126578044798854889840009606591084117087935781746258680578692 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap37 : WheelWeightedCover.commonBound
    case_0_1_0_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 37 6 128
    14475336371478138991435257457557333361001355278253892288186539352201472541190 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap41 : WheelWeightedCover.commonBound
    case_0_1_0_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 41 6 128
    3931583292220750055949834311144793400276618880903076874411905693179567730394788872450 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap43 : WheelWeightedCover.commonBound
    case_0_1_0_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 43 6 128
    31836488639853582177054666819582064249407376352089510798982804326243614927264684401820163 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap47 : WheelWeightedCover.commonBound
    case_0_1_0_weights (47,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 47 5 128
    135597400959264831114569113624845064319495089366025803393948044599895461992086436006531602350213 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap53 : WheelWeightedCover.commonBound
    case_0_1_0_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 53 5 128
    150315899295270165056327104915713900317279971595147382020889876355967788551951361409507739150897687315915816964 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap59 : WheelWeightedCover.commonBound
    case_0_1_0_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 59 5 128
    661056205221675354056169093674938560517860755426485947670455798498452428911470938466332378452558018019147964029476070785028 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap61 : WheelWeightedCover.commonBound
    case_0_1_0_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 61 5 128
    85276220210373496019901328521869631658553660174847132374028207642056390864175582858432999145883561266582069741966172725740032 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap67 : WheelWeightedCover.commonBound
    case_0_1_0_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 67 4 128
    281286763753345566594949700167185441280738096149623467041372365125525978109500098524195621484719513364705141103403074961535264290569748866 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap71 : WheelWeightedCover.commonBound
    case_0_1_0_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 71 4 128
    588376717039680257893074666580638738483761047861474501299069866770506478643375340635952651950198110577316252109675356415701574259210762873536512 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_cap73 : WheelWeightedCover.commonBound
    case_0_1_0_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_0_weights 73 4 128
    588376717039680257893074666580638738483761047861474501299069866770506478643375340635952651949818142987594907257837385522476415379907798775136642 (by decide) case_0_1_0_small (by decide) (by decide)
private theorem case_0_1_0_checked : WheelWeightedCover.valid
    case_0_1_0_weights case_0_1_0_fixed case_0_1_0_bounds := by
  have caps : case_0_1_0_bounds.all (WheelWeightedCover.commonBound case_0_1_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_1_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_1_0 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_1_0_weights case_0_1_0_fixed case_0_1_0_bounds a case_0_1_0_checked
  intro z membership
  simp only [case_0_1_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_1_0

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

private def case_0_1_2_weights : WheelWeightedCover.Points := [(4,5),(5,3),(7,2),(8,6),(10,4),(13,2),(14,6),(17,3),(19,5),(20,7),(22,6),(25,5),(28,7),(29,5),(32,8),(34,8),(35,6),(38,9),(40,8),(43,7),(47,8),(49,8),(50,9),(52,9),(53,8),(55,8),(59,7),(62,8),(64,9),(67,6),(68,8),(70,8),(73,2),(74,7),(77,4),(80,6),(82,7),(83,5),(85,3),(88,6),(92,4),(94,6),(95,2)]
private def case_0_1_2_fixed : List (Nat × Nat) := [(3,0),(5,1),(7,2)]
private def case_0_1_2_bounds : List (Nat × Nat) := [(11,30),(13,27),(17,22),(19,18),(23,17),(29,15),(31,14),(37,13),(41,14),(43,13),(47,14),(53,12),(59,12),(61,11),(67,9),(71,9),(73,9)]
private theorem case_0_1_2_small : WheelWeightedCover.mass case_0_1_2_weights < 512 := by decide
private theorem case_0_1_2_cap11 : WheelWeightedCover.commonBound
    case_0_1_2_weights (11,30) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 11 30 512
    23579031106330642093862558744 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap13 : WheelWeightedCover.commonBound
    case_0_1_2_weights (13,27) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 13 27 512
    8767737608972263495104358934918155 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap17 : WheelWeightedCover.commonBound
    case_0_1_2_weights (17,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 17 22 512
    335426966058431031690579956650351313846279702 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap19 : WheelWeightedCover.commonBound
    case_0_1_2_weights (19,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 19 18 512
    35281831270811052598202658393731189362488420079120 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap23 : WheelWeightedCover.commonBound
    case_0_1_2_weights (23,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 23 17 512
    5629012469123026885646353660388122341598115639985754117775364 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap29 : WheelWeightedCover.commonBound
    case_0_1_2_weights (29,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 29 15 512
    50701664767544087758330529691707351724906271643908285479792511866226452994565 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap31 : WheelWeightedCover.commonBound
    case_0_1_2_weights (31,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 31 14 512
    7607178412778719781128592940071837074493595341687778992190355451723297092694449160 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap37 : WheelWeightedCover.commonBound
    case_0_1_2_weights (37,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 37 13 512
    68753127722146520836702273849330163216806096703293345798020632225533607734538355153416620206985735 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap41 : WheelWeightedCover.commonBound
    case_0_1_2_weights (41,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 41 14 512
    18815943276530369794824727703856021824810314464763387235321992368198602312266031497719842890358068084486179335 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap43 : WheelWeightedCover.commonBound
    case_0_1_2_weights (43,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 43 13 512
    1846999603699283695923796283496305065948141922655540233825312653590289078634070135928495182685318251790010968178695 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap47 : WheelWeightedCover.commonBound
    case_0_1_2_weights (47,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 47 14 512
    330530190914704808829244867356817431492579132180736100458453881268009754732919984776643725600118031069991836704317789701134 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap53 : WheelWeightedCover.commonBound
    case_0_1_2_weights (53,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 53 12 512
    6859336991124580819961205044289189016891390170532497927361671620561028010993716892813372615701256721467962676255690551307075667853702391136264 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap59 : WheelWeightedCover.commonBound
    case_0_1_2_weights (59,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 59 12 512
    818350780581922774620109625765334624271127842200701482245689214628404363121395896922814382030619012181612819735723963299832274773339188279002311688199 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap61 : WheelWeightedCover.commonBound
    case_0_1_2_weights (61,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 61 11 512
    49206869628634561217572187702435536207152646855698341016740215488935841284386359881039161212426270987141186915458172692506567658219970025169504625279593544159232 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap67 : WheelWeightedCover.commonBound
    case_0_1_2_weights (67,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 67 9 512
    2225981161182839656496855806847204259041666411289554544754279955589692257422600524409567782326115945800617397848410085574962115326417860239770966939488803156259839721309474822 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap71 : WheelWeightedCover.commonBound
    case_0_1_2_weights (71,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 71 9 512
    35644203495676310770280240895549637361728486184519190767125663093133563126560406997763433513804006718496538731161484585358821921923606089376345899983132228473463153319120891350127805167304704 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_cap73 : WheelWeightedCover.commonBound
    case_0_1_2_weights (73,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_2_weights 73 9 512
    35644203495676310770280240895549637361728486184519190767125663093133563126560406997763433513804006718496538731161484585358821710065699372580603867244198502673328937705421300279113772011884034 (by decide) case_0_1_2_small (by decide) (by decide)
private theorem case_0_1_2_checked : WheelWeightedCover.valid
    case_0_1_2_weights case_0_1_2_fixed case_0_1_2_bounds := by
  have caps : case_0_1_2_bounds.all (WheelWeightedCover.commonBound case_0_1_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_1_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_1_2 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_1_2_weights case_0_1_2_fixed case_0_1_2_bounds a case_0_1_2_checked
  intro z membership
  simp only [case_0_1_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_1_2

private def case_0_1_3_weights : WheelWeightedCover.Points := [(2,8),(4,7),(5,7),(7,7),(8,7),(13,8),(14,6),(19,10),(20,10),(22,11),(23,10),(25,11),(28,12),(29,12),(32,13),(34,14),(35,14),(37,14),(40,14),(43,14),(44,14),(47,14),(49,14),(50,14),(53,5),(55,13),(58,13),(62,11),(64,11),(65,10),(67,12),(68,10),(70,10),(74,8),(77,7),(79,7),(82,8),(83,6),(85,8),(88,2),(89,3),(92,4),(95,3)]
private def case_0_1_3_fixed : List (Nat × Nat) := [(3,0),(5,1),(7,3)]
private def case_0_1_3_bounds : List (Nat × Nat) := [(11,47),(13,37),(17,33),(19,34),(23,27),(29,25),(31,24),(37,22),(41,22),(43,21),(47,22),(53,21),(59,19),(61,17),(67,15),(71,14),(73,14)]
private theorem case_0_1_3_small : WheelWeightedCover.mass case_0_1_3_weights < 512 := by decide
private theorem case_0_1_3_cap11 : WheelWeightedCover.commonBound
    case_0_1_3_weights (11,47) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 11 47 512
    45866801868348934829012438575 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap13 : WheelWeightedCover.commonBound
    case_0_1_3_weights (13,37) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 13 37 512
    9430732524133984347094151084394514 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap17 : WheelWeightedCover.commonBound
    case_0_1_3_weights (17,33) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 17 33 512
    581258775060850512491902046378913516939910176 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap19 : WheelWeightedCover.commonBound
    case_0_1_3_weights (19,34) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 19 34 512
    82084271544401532559264985634457371329093848022029 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap23 : WheelWeightedCover.commonBound
    case_0_1_3_weights (23,27) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 23 27 512
    8456866756293193157158620928972826711487464406256751381065742 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap29 : WheelWeightedCover.commonBound
    case_0_1_3_weights (29,25) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 29 25 512
    86957504948952304065192008983251809209084529323882001069662408056780492637209 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap31 : WheelWeightedCover.commonBound
    case_0_1_3_weights (31,24) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 31 24 512
    7633101592803044343471172453924819775232094429390207153038531139465078256394836491 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap37 : WheelWeightedCover.commonBound
    case_0_1_3_weights (37,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 37 22 512
    936322065220102506751693996538889761427341423043991815409417978179166782138549304679695799812118 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap41 : WheelWeightedCover.commonBound
    case_0_1_3_weights (41,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 41 22 512
    32879659116898694214247052794733065215673819270584064012702317023578497774720588987306974844451344471849176072 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap43 : WheelWeightedCover.commonBound
    case_0_1_3_weights (43,21) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 43 21 512
    4925297782097188446289537819421045289495817974501175577797137233948380443233184817194725752729376169617290024197134 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap47 : WheelWeightedCover.commonBound
    case_0_1_3_weights (47,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 47 22 512
    332791867912551168402405820866445818800321448968761047523250429865214518921889727326172641880747107340694189721331456017934 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap53 : WheelWeightedCover.commonBound
    case_0_1_3_weights (53,21) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 53 21 512
    40782466849284567932763605821584653815153493494211254110445990897042522134339081531682350616002530033827128324460753101454955896464736261 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap59 : WheelWeightedCover.commonBound
    case_0_1_3_weights (59,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 59 19 512
    178484740493212738140221785430968436051418855879530390572925298637224466498144246633220930599309433837367164866801921186356693484141332776274637926135679156224 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap61 : WheelWeightedCover.commonBound
    case_0_1_3_weights (61,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 61 17 512
    178484740493212738140221785430968436051418855879530390572925196110236834687807984740426061627462411158045226533461043914545975450693085919559586904749776049664 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap67 : WheelWeightedCover.commonBound
    case_0_1_3_weights (67,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 67 15 512
    1269052300336896032702161894509297567928220187690819742795687574726753378270006653139148520858552983707570055401176348666960702867793575813068477281078777413105054061036402906124 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap71 : WheelWeightedCover.commonBound
    case_0_1_3_weights (71,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 71 14 512
    44555254518979215212389933043366861335867159905659657237739483974060232521788792224331933391046945796777540653665751456497098870384363771246125005163021624480703210802196041168105696634339328 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap73 : WheelWeightedCover.commonBound
    case_0_1_3_weights (73,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 73 14 512
    44555254518979215212389933043366861335867159905659657237739483974060232521788792224331933391046945796777540653665751456497098554448690830568846521399605497036932328980829909262179329896353792 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_checked : WheelWeightedCover.valid
    case_0_1_3_weights case_0_1_3_fixed case_0_1_3_bounds := by
  have caps : case_0_1_3_bounds.all (WheelWeightedCover.commonBound case_0_1_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_1_3 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_1_3_weights case_0_1_3_fixed case_0_1_3_bounds a case_0_1_3_checked
  intro z membership
  simp only [case_0_1_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_1_3

private def case_0_1_4_weights : WheelWeightedCover.Points := [(2,3),(5,2),(7,2),(8,3),(10,3),(13,3),(14,4),(17,2),(19,3),(20,4),(22,4),(23,3),(28,5),(29,4),(34,4),(35,4),(37,5),(38,6),(40,5),(43,5),(44,6),(47,5),(49,5),(50,6),(52,6),(55,5),(58,5),(59,4),(62,4),(64,5),(65,4),(68,4),(70,5),(73,3),(77,3),(79,3),(80,3),(82,4),(83,2),(85,2),(89,2),(92,3),(94,3)]
private def case_0_1_4_fixed : List (Nat × Nat) := [(3,0),(5,1),(7,4)]
private def case_0_1_4_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,11),(29,9),(31,9),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_0_1_4_small : WheelWeightedCover.mass case_0_1_4_weights < 256 := by decide
private theorem case_0_1_4_cap11 : WheelWeightedCover.commonBound
    case_0_1_4_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 11 18 256
    14549870690260416099059986 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap13 : WheelWeightedCover.commonBound
    case_0_1_4_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 13 16 256
    1113235752271172415171920072461 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap17 : WheelWeightedCover.commonBound
    case_0_1_4_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 17 13 256
    2051061369288074347419796564698714540556 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap19 : WheelWeightedCover.commonBound
    case_0_1_4_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 19 12 256
    179019155782474770227354484720333367634824201 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap23 : WheelWeightedCover.commonBound
    case_0_1_4_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 23 11 256
    768508753540946293481595308594513049551344536958405126 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap29 : WheelWeightedCover.commonBound
    case_0_1_4_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 29 9 256
    135012418038992813518982348932156134247627968718572310109484344476681 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap31 : WheelWeightedCover.commonBound
    case_0_1_4_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 31 9 256
    5328391556428392788052539401057353176118567058945835279873877444307452676 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap37 : WheelWeightedCover.commonBound
    case_0_1_4_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 37 9 256
    1499770887215387372775772391437185019947316353705456544972286082331006294963920664987141 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap41 : WheelWeightedCover.commonBound
    case_0_1_4_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 41 9 256
    10705260248935854086873580006264787988815959929504143062024853751779741401753973433620093681009156 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap43 : WheelWeightedCover.commonBound
    case_0_1_4_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 43 8 256
    279983078252849880464259645760086202074334330732403557936440364289712894642740729140277759451198588421 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap47 : WheelWeightedCover.commonBound
    case_0_1_4_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 47 8 256
    7100851174663408593067265889016147294428883478581306462938080728597326418526912153748839564523369517139099656 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap53 : WheelWeightedCover.commonBound
    case_0_1_4_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 53 8 256
    1015397511996427871315359718056933635106932078671177754391550187148272336611104661744531832921006202924290865736272678065012736 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap59 : WheelWeightedCover.commonBound
    case_0_1_4_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 59 7 256
    238170527373254315191286502838093263989306179135138628524338422667228958469745870495216691711509057625928750327470526233495272131813236211716 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap61 : WheelWeightedCover.commonBound
    case_0_1_4_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 61 7 256
    49015491626060632930528743218356316791311152158275312860692837910138338595221364612132914532447630147320864067804576206307595586840809663824896 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap67 : WheelWeightedCover.commonBound
    case_0_1_4_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 67 6 256
    13796635178258633404988765287084170400819273839866875607595900371725397903816950148954889736804042722811475144904282874568091900435550922127788738647890789376 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap71 : WheelWeightedCover.commonBound
    case_0_1_4_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 71 6 256
    18870042468507784008040831437917926742142864400975478473852513135521034438416600038513410910920377246655716052131508700922975145477018283773140556973980890028043602886656 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_cap73 : WheelWeightedCover.commonBound
    case_0_1_4_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_4_weights 73 6 256
    18870042468507784008040831437917926742142864400975478473852513135521034438416600038513410910920377246655716052131435141137030665183319711922410682833115127621390214299651 (by decide) case_0_1_4_small (by decide) (by decide)
private theorem case_0_1_4_checked : WheelWeightedCover.valid
    case_0_1_4_weights case_0_1_4_fixed case_0_1_4_bounds := by
  have caps : case_0_1_4_bounds.all (WheelWeightedCover.commonBound case_0_1_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_1_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_1_4 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_1_4_weights case_0_1_4_fixed case_0_1_4_bounds a case_0_1_4_checked
  intro z membership
  simp only [case_0_1_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_1_4

private def case_0_1_5_weights : WheelWeightedCover.Points := [(2,2),(4,1),(7,2),(8,2),(10,2),(13,2),(14,2),(17,2),(20,3),(22,2),(23,3),(25,2),(28,3),(29,3),(32,3),(34,3),(35,3),(37,3),(38,4),(43,4),(44,4),(49,3),(50,4),(52,4),(53,4),(55,3),(58,3),(59,4),(62,3),(64,3),(65,3),(67,3),(70,2),(73,2),(74,3),(77,2),(79,2),(80,2),(83,2),(85,2),(88,1),(92,2),(94,1),(95,2)]
private def case_0_1_5_fixed : List (Nat × Nat) := [(3,0),(5,1),(7,5)]
private def case_0_1_5_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,8),(19,8),(23,7),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,5),(59,5),(61,5),(67,5),(71,4),(73,4)]
private theorem case_0_1_5_small : WheelWeightedCover.mass case_0_1_5_weights < 128 := by decide
private theorem case_0_1_5_cap11 : WheelWeightedCover.commonBound
    case_0_1_5_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 11 12 128
    14260132610931658212492 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap13 : WheelWeightedCover.commonBound
    case_0_1_5_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 13 12 128
    213842995741384712390870281 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap17 : WheelWeightedCover.commonBound
    case_0_1_5_weights (17,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 17 8 128
    36672193603985399532834140478112647 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap19 : WheelWeightedCover.commonBound
    case_0_1_5_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 19 8 128
    345635910854726559668080517496115921926 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap23 : WheelWeightedCover.commonBound
    case_0_1_5_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 23 7 128
    46930568286442883280957811362431627849881436421 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap29 : WheelWeightedCover.commonBound
    case_0_1_5_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 29 7 128
    302888741757971467979623240607302964302091786169460109378182 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap31 : WheelWeightedCover.commonBound
    case_0_1_5_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 31 7 128
    3330281023239042250305738074899274424086637787289403859434324483 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap37 : WheelWeightedCover.commonBound
    case_0_1_5_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 37 6 128
    14644960590812995588990209021159393418501747649471915694726427774251385782790 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap41 : WheelWeightedCover.commonBound
    case_0_1_5_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 41 6 128
    31068421692406878627640390403228880334542845671491880602846828195866568879098659072 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap43 : WheelWeightedCover.commonBound
    case_0_1_5_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 43 6 128
    63661260077167868576683780224430268138189627348057816674257148653665533010077699220226564 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap47 : WheelWeightedCover.commonBound
    case_0_1_5_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 47 6 128
    135601411121296402215862590074751225201565502071312095047920299517593477557672894685151263539457 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap53 : WheelWeightedCover.commonBound
    case_0_1_5_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 53 5 128
    150315953045863101240559288500613075431188915218488108614040367324713571373271095698994526078273629670007193604 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap59 : WheelWeightedCover.commonBound
    case_0_1_5_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 59 5 128
    495792213024113204371940859602930001164318971860788791631177744905270183713647909576450678691682750080623763257571477061636 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap61 : WheelWeightedCover.commonBound
    case_0_1_5_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 61 5 128
    85110956218175933870217100287797623099200118391274255189778566559411543573674274041755328470980495257738015734682268408512896 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap67 : WheelWeightedCover.commonBound
    case_0_1_5_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 67 5 128
    281286719390630295397919749350408810763164769158070907486523589520230177741455629287275968909821745087404993149774052943283409873174298627 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap71 : WheelWeightedCover.commonBound
    case_0_1_5_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 71 4 128
    6393345604202291811201886609900891423356993493364086230508958627142487486851243204513887424813962406200810766274595522728869748605731555024492888064 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap73 : WheelWeightedCover.commonBound
    case_0_1_5_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 73 4 128
    6393345604202291811201886609900891423356993493364086230508958627142487486851243204513887424813961655034462720172904946116761710963804736670016766338 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_checked : WheelWeightedCover.valid
    case_0_1_5_weights case_0_1_5_fixed case_0_1_5_bounds := by
  have caps : case_0_1_5_bounds.all (WheelWeightedCover.commonBound case_0_1_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_1_5 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_1_5_weights case_0_1_5_fixed case_0_1_5_bounds a case_0_1_5_checked
  intro z membership
  simp only [case_0_1_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_1_5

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
