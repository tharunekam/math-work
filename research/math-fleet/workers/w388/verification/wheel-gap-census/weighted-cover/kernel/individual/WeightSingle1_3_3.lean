prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_3_3_weights : WheelWeightedCover.Points := [(2,4),(5,4),(6,2),(9,2),(11,4),(12,2),(14,4),(15,2),(20,4),(21,3),(26,5),(27,3),(29,5),(30,4),(32,6),(35,6),(36,4),(39,2),(41,6),(42,4),(44,6),(47,6),(50,6),(51,2),(54,2),(56,6),(57,3),(60,1),(62,5),(65,5),(69,2),(71,4),(72,2),(74,4),(75,2),(77,4),(81,2),(84,2),(86,4),(89,3),(90,1),(92,3),(95,3)]
private def case_1_3_3_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,3)]
private def case_1_3_3_bounds : List (Nat × Nat) := [(11,17),(13,15),(17,13),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,8),(47,8),(53,7),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_1_3_3_small : WheelWeightedCover.mass case_1_3_3_weights < 256 := by decide
private theorem case_1_3_3_cap11 : WheelWeightedCover.commonBound
    case_1_3_3_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 11 17 256
    19418630460347057366240014 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap13 : WheelWeightedCover.commonBound
    case_1_3_3_weights (13,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 13 15 256
    717090122867160797196078418444 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap17 : WheelWeightedCover.commonBound
    case_1_3_3_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 17 13 256
    2732939733951826158499986973961761590274 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap19 : WheelWeightedCover.commonBound
    case_1_3_3_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 19 11 256
    179106608345601753569097460497078754640071174 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap23 : WheelWeightedCover.commonBound
    case_1_3_3_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 23 10 256
    3751726218100672860019194994986540202591798312830469 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap29 : WheelWeightedCover.commonBound
    case_1_3_3_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 29 9 256
    189670320141972128663923755720733658778073210179874653313978641941509 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap31 : WheelWeightedCover.commonBound
    case_1_3_3_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 31 8 256
    12409367526650526752338063965839492275888607816758774761392829865243641349 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap37 : WheelWeightedCover.commonBound
    case_1_3_3_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 37 8 256
    2004864651904737244136255950439041045090883793978205454803340997554141277319046745162244 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap41 : WheelWeightedCover.commonBound
    case_1_3_3_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 41 8 256
    4288661474550209475807893254067830837216103491934810349339823439425858477640324276024795524891654 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap43 : WheelWeightedCover.commonBound
    case_1_3_3_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 43 8 256
    564310703746602946842233270163094819023497520086361028759774649751380672431087109652404723343593571844 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap47 : WheelWeightedCover.commonBound
    case_1_3_3_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 47 8 256
    7100708534190387097231115273880156235451532157566860486567542474506811769181933950217406974530441639840973574 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap53 : WheelWeightedCover.commonBound
    case_1_3_3_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 53 7 256
    1337605437772503224714711690639575023372608059684052789792850095119293877539184850460047845302843912446690668689612863701504 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap59 : WheelWeightedCover.commonBound
    case_1_3_3_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 59 7 256
    562573194786158623857133276435853697026126516048940472846229695306948433755461966110241016331728518636823117504193250782786552096551600384 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap61 : WheelWeightedCover.commonBound
    case_1_3_3_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 61 6 256
    3121749112889187017540221086926442741602295168791487199798137858822561341409875117728436479198962920366662868190251482567449060217093662410278144 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap67 : WheelWeightedCover.commonBound
    case_1_3_3_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 67 6 256
    17161995173264211004111975563842803522885249760800505207112696848692208626372008415670891667747283668900863975907133647247463200804762700958186193536730660864 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap71 : WheelWeightedCover.commonBound
    case_1_3_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 71 6 256
    29484081461080286987651356168082826274131250557388690607489616927781635617380871533294873456121350708285160545369153410223192394173574084128834481843906618732361024004 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap73 : WheelWeightedCover.commonBound
    case_1_3_3_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 73 6 256
    498525369953307787545987381581582535497387899663380672215473954926862897136988912146040529183941468678508514753224307394014519702430699535165907646751457451414397317613487104 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_checked : WheelWeightedCover.valid
    case_1_3_3_weights case_1_3_3_fixed case_1_3_3_bounds := by
  have caps : case_1_3_3_bounds.all (WheelWeightedCover.commonBound case_1_3_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_3 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_3_weights case_1_3_3_fixed case_1_3_3_bounds a case_1_3_3_checked
  intro z membership
  simp only [case_1_3_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_3

end WheelWeighted73
