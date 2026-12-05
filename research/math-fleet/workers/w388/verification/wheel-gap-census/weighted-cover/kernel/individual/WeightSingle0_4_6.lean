prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_4_6_weights : WheelWeightedCover.Points := [(1,3),(2,4),(5,5),(7,4),(8,4),(10,4),(11,5),(16,4),(17,4),(22,5),(23,6),(25,5),(26,6),(28,6),(31,6),(32,7),(35,7),(37,7),(38,7),(40,7),(43,7),(46,6),(47,7),(50,6),(52,5),(53,6),(56,5),(58,5),(61,5),(65,5),(67,5),(68,4),(70,4),(71,4),(73,3),(77,3),(80,3),(82,2),(85,3),(86,3),(88,3),(91,2),(92,2),(95,1)]
private def case_0_4_6_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,6)]
private def case_0_4_6_bounds : List (Nat × Nat) := [(11,23),(13,19),(17,18),(19,16),(23,14),(29,12),(31,11),(37,11),(41,11),(43,10),(47,10),(53,10),(59,9),(61,8),(67,7),(71,7),(73,7)]
private theorem case_0_4_6_small : WheelWeightedCover.mass case_0_4_6_weights < 256 := by decide
private theorem case_0_4_6_cap11 : WheelWeightedCover.commonBound
    case_0_4_6_weights (11,23) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 11 23 256
    27876351796107556521579280 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap13 : WheelWeightedCover.commonBound
    case_0_4_6_weights (13,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 13 19 256
    1194008964521170392253042135570 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap17 : WheelWeightedCover.commonBound
    case_0_4_6_weights (17,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 17 18 256
    5113607742337069504101100903429426778635 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap19 : WheelWeightedCover.commonBound
    case_0_4_6_weights (19,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 19 16 256
    267962846724744189434596876605395357296954120 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap23 : WheelWeightedCover.commonBound
    case_0_4_6_weights (23,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 23 14 256
    1055471682625691598734544552905676871383950097052929550 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap29 : WheelWeightedCover.commonBound
    case_0_4_6_weights (29,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 29 12 256
    243484494679717720340541164552700657379405760839065702099610306741765 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap31 : WheelWeightedCover.commonBound
    case_0_4_6_weights (31,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 31 11 256
    12381895236102206368737985414705587462895130118692517387048613951993874950 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap37 : WheelWeightedCover.commonBound
    case_0_4_6_weights (37,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 37 11 256
    1505598865062557023670032021549304322421380101469064425395053833878844170685655269247495 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap41 : WheelWeightedCover.commonBound
    case_0_4_6_weights (41,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 41 11 256
    14977169390261726243208125306752804263945999784507742775624670569481338712364556102285284264837890 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap43 : WheelWeightedCover.commonBound
    case_0_4_6_weights (43,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 43 10 256
    419967107984409644438327416860293587035913689588607258261101064444022944794504216182656853974408692490 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap47 : WheelWeightedCover.commonBound
    case_0_4_6_weights (47,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 47 10 256
    3612077091148149964290939386311993241439619412346574905752382471327543010367351819208413578833915648826849625095 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap53 : WheelWeightedCover.commonBound
    case_0_4_6_weights (53,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 53 10 256
    846167133551867734078580323355916933355452297444389000538705060643939277948239265986273479575156649864809406037236866038891270 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap59 : WheelWeightedCover.commonBound
    case_0_4_6_weights (59,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 59 9 256
    238174147371066727880612550248600320749619755227815643870414589369965859036429953820769848685346175365407221065023659243452432095698441798400 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap61 : WheelWeightedCover.commonBound
    case_0_4_6_weights (61,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 61 8 256
    238174147371066727880612550248600320749619755227815643373098881994313744340762356991429102948312918336487222840696803631851305001652467270405 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap67 : WheelWeightedCover.commonBound
    case_0_4_6_weights (67,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 67 7 256
    17161994154322362670033369424938655377921391370316789895717076948879222239905909399041027317334624676244091778106057690664345825164540131061355503779162883845 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap71 : WheelWeightedCover.commonBound
    case_0_4_6_weights (71,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 71 7 256
    15096081168418056650574436288829329376859262382960419738485915024752424605561000178635340724752976142640848538342847735607969628845613260963101676199806940749722913538820 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_cap73 : WheelWeightedCover.commonBound
    case_0_4_6_weights (73,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_6_weights 73 7 256
    3879633604185676401345926327220816673675786592089395418395721166476271566895121424714829107306675554105104464569838747906267432533976429846152005604267533405668997962400515 (by decide) case_0_4_6_small (by decide) (by decide)
private theorem case_0_4_6_checked : WheelWeightedCover.valid
    case_0_4_6_weights case_0_4_6_fixed case_0_4_6_bounds := by
  have caps : case_0_4_6_bounds.all (WheelWeightedCover.commonBound case_0_4_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_6 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_6_weights case_0_4_6_fixed case_0_4_6_bounds a case_0_4_6_checked
  intro z membership
  simp only [case_0_4_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_6

end WheelWeighted73
