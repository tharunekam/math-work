prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_2_9_weights : WheelWeightedCover.Points := [(3,2),(5,1),(6,3),(8,2),(11,2),(14,2),(15,1),(18,3),(21,3),(24,3),(26,3),(29,3),(33,3),(35,3),(36,4),(38,3),(39,3),(41,3),(45,4),(48,4),(50,3),(54,4),(56,4),(59,3),(60,3),(63,3),(66,3),(68,3),(69,3),(71,3),(74,2),(78,2),(80,3),(81,2),(83,2),(84,2),(89,1),(90,1),(95,1)]
private def case_1_2_2_9_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,9)]
private def case_1_2_2_9_bounds : List (Nat × Nat) := [(13,12),(17,9),(19,9),(23,7),(29,6),(31,6),(37,6),(41,6),(43,6),(47,6),(53,6),(59,6),(61,5),(67,4),(71,4),(73,4)]
private theorem case_1_2_2_9_small : WheelWeightedCover.mass case_1_2_2_9_weights < 128 := by decide
private theorem case_1_2_2_9_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 13 12 128
    79189447141480849190601352 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (17,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 17 9 128
    41783670386178550426954599980139651 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 19 9 128
    599518215596632561117869507670064628100 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 23 7 128
    160570941128153334165235661676608332624532980099 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 29 6 128
    3169489249773415689127007992046714383299472107344473686403 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 31 6 128
    77535563855855808963477271491704662867114556774661765552210304 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 37 6 128
    29118975196977668610151779397476697370233047444391182919253269021383559528834 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 41 6 128
    3976757983863760906368357689531665513099487548818657143292506234963298938036624064771 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 43 6 128
    1247239555774817369002637876487284052940581762629227480524542257501479573320926597545984 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 47 6 128
    267002486136784303024300971609024245052178306343059370836282629386213137585764141248177240015488 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 53 6 128
    6881055784422757397949933679594956754924862361405223327889183922254892276044239525033427255110763777360384 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 59 6 128
    40350116970502102424108927259919440758812912771604103135042128220363260691540174059970331718386669510686365141761524099 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 61 5 128
    8186517157848555619922621598786763817154404352642564154661328037395619691692736986868037007530006210807784263787215583086428160 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 67 4 128
    35725594011868457079724709610707868869255240837789602812325486681707545201854238053197713320029293791952653848286295149697846080129575469440 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 71 4 128
    75507328786362073964999462720331820728163086830949827501008671286425360640248282790897856631934137093409814415334685268431741153207706874930003971 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_9_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_9_weights 73 4 128
    1227596985289839563328911135773070013901968930352980245883735271707336599012393206364017182478845992694554333157649073084768013748493778613008752181504 (by decide) case_1_2_2_9_small (by decide) (by decide)
private theorem case_1_2_2_9_checked : WheelWeightedCover.valid
    case_1_2_2_9_weights case_1_2_2_9_fixed case_1_2_2_9_bounds := by
  have caps : case_1_2_2_9_bounds.all (WheelWeightedCover.commonBound case_1_2_2_9_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_9_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_9 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 9) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_9_weights case_1_2_2_9_fixed case_1_2_2_9_bounds a case_1_2_2_9_checked
  intro z membership
  simp only [case_1_2_2_9_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_9

end WheelWeighted73
