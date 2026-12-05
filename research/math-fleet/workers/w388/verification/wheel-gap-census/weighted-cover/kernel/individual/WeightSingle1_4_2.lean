prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_4_2_weights : WheelWeightedCover.Points := [(3,2),(5,2),(6,3),(8,3),(11,3),(12,4),(15,3),(17,3),(18,4),(20,4),(21,3),(26,4),(27,4),(32,4),(33,4),(35,5),(36,5),(38,6),(41,5),(42,6),(45,5),(47,5),(48,6),(50,6),(53,5),(56,5),(57,5),(60,3),(62,5),(63,5),(66,4),(68,5),(71,3),(75,3),(77,3),(78,3),(80,4),(81,2),(83,2),(87,2),(90,3),(92,3),(95,2)]
private def case_1_4_2_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,2)]
private def case_1_4_2_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,13),(23,12),(29,10),(31,9),(37,9),(41,9),(43,9),(47,8),(53,8),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_1_4_2_small : WheelWeightedCover.mass case_1_4_2_weights < 256 := by decide
private theorem case_1_4_2_cap11 : WheelWeightedCover.commonBound
    case_1_4_2_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 11 18 256
    10965575577490327289860366 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap13 : WheelWeightedCover.commonBound
    case_1_4_2_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 13 16 256
    1271999168050982614189250187271 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap17 : WheelWeightedCover.commonBound
    case_1_4_2_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 17 13 256
    3420134929946607321044930544710118541576 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap19 : WheelWeightedCover.commonBound
    case_1_4_2_weights (19,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 19 13 256
    268308573614585787066170610657081301517338381 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap23 : WheelWeightedCover.commonBound
    case_1_4_2_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 23 12 256
    960066306069170884394951801611360183977378749711189251 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap29 : WheelWeightedCover.commonBound
    case_1_4_2_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 29 10 256
    135749192710638558413347238491958893692001117195289139776729945145346 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap31 : WheelWeightedCover.commonBound
    case_1_4_2_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 31 9 256
    5321327738178326627023635559784474829410611970955526122510318197503559941 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap37 : WheelWeightedCover.commonBound
    case_1_4_2_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 37 9 256
    2496352411197671954205433961834228727044027434866124225724305637825118892886649871534336 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap41 : WheelWeightedCover.commonBound
    case_1_4_2_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 41 9 256
    4305544810664380178632664161981055183352135678090123556081700257525938407445369876021013672626181 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap43 : WheelWeightedCover.commonBound
    case_1_4_2_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 43 9 256
    842642613957979551829987333068221490762038319885760932783519293347508076163786784196898080612327686656 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap47 : WheelWeightedCover.commonBound
    case_1_4_2_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 47 8 256
    18788449012580904250004081935740137911585658143571493645703493744370949172265233042216633788925253814402942981 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap53 : WheelWeightedCover.commonBound
    case_1_4_2_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 53 8 256
    15493736450140806142176936446945040308275816872622865163100193552848870279847306206658849182350880642317394008223678201861 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap59 : WheelWeightedCover.commonBound
    case_1_4_2_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 59 7 256
    933987760936469689702806204181455576677575891955511109119244067756998790490217588141724792071939407795233809511108034176112878995225182976 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap61 : WheelWeightedCover.commonBound
    case_1_4_2_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 61 6 256
    9365246584935737630614481392185703098701371105570805408087585366735535796173677434524983554345489750271397621149826820768435276573782512171812096 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap67 : WheelWeightedCover.commonBound
    case_1_4_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 67 6 256
    3514776664881064735976212080301601468189899971775535393814711767285244197705696980870894426053292224626059404563758895172301575712268958205227250382398224860416 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap71 : WheelWeightedCover.commonBound
    case_1_4_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 71 6 256
    287933997627429449564610440703983140569128805471294440053842171358924890407172929397399474805075014229921421705182339081103731658063562828528817851546836477975461891 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap73 : WheelWeightedCover.commonBound
    case_1_4_2_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 73 6 256
    2898403430196941385950963482809431212207336066408631720287366492430810715642060725575074722335916738546861941945035784052331626089012857383582417267087219167168596099137536 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_checked : WheelWeightedCover.valid
    case_1_4_2_weights case_1_4_2_fixed case_1_4_2_bounds := by
  have caps : case_1_4_2_bounds.all (WheelWeightedCover.commonBound case_1_4_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_2 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_2_weights case_1_4_2_fixed case_1_4_2_bounds a case_1_4_2_checked
  intro z membership
  simp only [case_1_4_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_2

end WheelWeighted73
