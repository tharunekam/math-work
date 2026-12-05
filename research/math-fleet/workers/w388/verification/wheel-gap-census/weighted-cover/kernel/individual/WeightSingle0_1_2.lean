prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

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

end WheelWeighted73
