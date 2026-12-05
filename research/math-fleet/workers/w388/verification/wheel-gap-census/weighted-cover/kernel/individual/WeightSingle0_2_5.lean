prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_2_5_weights : WheelWeightedCover.Points := [(1,2),(4,1),(8,1),(10,1),(11,3),(13,2),(14,1),(16,1),(20,2),(23,3),(25,3),(28,2),(29,3),(31,2),(34,2),(35,3),(38,3),(41,4),(43,4),(44,3),(46,3),(49,4),(50,3),(53,3),(55,4),(56,3),(58,3),(59,2),(64,2),(65,3),(70,2),(71,3),(73,3),(74,2),(76,2),(79,2),(80,2),(83,3),(85,3),(86,1),(88,2),(91,2),(94,1),(95,2)]
private def case_0_2_5_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,5)]
private def case_0_2_5_bounds : List (Nat × Nat) := [(11,12),(13,10),(17,8),(19,7),(23,7),(29,6),(31,6),(37,6),(41,6),(43,5),(47,6),(53,5),(59,5),(61,4),(67,4),(71,4),(73,4)]
private theorem case_0_2_5_small : WheelWeightedCover.mass case_0_2_5_weights < 128 := by decide
private theorem case_0_2_5_cap11 : WheelWeightedCover.commonBound
    case_0_2_5_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 11 12 128
    11898875047044408575244 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap13 : WheelWeightedCover.commonBound
    case_0_2_5_weights (13,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 13 10 128
    155963283273413914303529991 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap17 : WheelWeightedCover.commonBound
    case_0_2_5_weights (17,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 17 8 128
    21055052703818535777053911338271493 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap19 : WheelWeightedCover.commonBound
    case_0_2_5_weights (19,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 19 7 128
    344306682217727989992855330519127196551 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap23 : WheelWeightedCover.commonBound
    case_0_2_5_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 23 7 128
    46215561787092664021957394999217141819920990726 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap29 : WheelWeightedCover.commonBound
    case_0_2_5_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 29 6 128
    306033518002917293425934401050961695208906815283952420422406 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap31 : WheelWeightedCover.commonBound
    case_0_2_5_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 31 6 128
    64681622743770698596674873682994259146306681825035793429758338 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap37 : WheelWeightedCover.commonBound
    case_0_2_5_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 37 6 128
    21882849511214119545460171713444044412263681373825737617325098503433541943938 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap41 : WheelWeightedCover.commonBound
    case_0_2_5_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 41 6 128
    30947057221508012603052911386551098038818256855873981984833910537211997226757325444 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap43 : WheelWeightedCover.commonBound
    case_0_2_5_weights (43,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 43 5 128
    96486536227755901848988335453414501233078895855419549271836334310081801007344459471422085 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap47 : WheelWeightedCover.commonBound
    case_0_2_5_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 47 6 128
    25634468134880425404597932470556350093961870511741866750649503385649858151463418980845363595903489 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap53 : WheelWeightedCover.commonBound
    case_0_2_5_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 53 5 128
    6952167705353329505439540333160593106000798796476285363222052746005659193617729950472889564756807258276099 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap59 : WheelWeightedCover.commonBound
    case_0_2_5_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 59 5 128
    495822552563924303910535346265178401635794158172309288811958909017067158358586759118357146586223681508418138937214564827394 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap61 : WheelWeightedCover.commonBound
    case_0_2_5_weights (61,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 61 4 128
    42803404555139834636833115060362524950653693867871777659589233308404562394542424048546890843440105134599615460686454757261568 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap67 : WheelWeightedCover.commonBound
    case_0_2_5_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 67 4 128
    280559747578147063156594129679406583375565927750255424962523088660499480036226606487546060539175790458700972889303842144297333222830768384 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap71 : WheelWeightedCover.commonBound
    case_0_2_5_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 71 4 128
    6393341031327711837447658189772998723852535579553426844709808878275284409763379470042613303909684371100031046359451854752994838047426845023018205443 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap73 : WheelWeightedCover.commonBound
    case_0_2_5_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 73 4 128
    1233914818992380913092393794500122680805093302845702722900944071914325458061516337551268897926123742551516543550814219666447808227981466278578102469123 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_checked : WheelWeightedCover.valid
    case_0_2_5_weights case_0_2_5_fixed case_0_2_5_bounds := by
  have caps : case_0_2_5_bounds.all (WheelWeightedCover.commonBound case_0_2_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_5 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_5_weights case_0_2_5_fixed case_0_2_5_bounds a case_0_2_5_checked
  intro z membership
  simp only [case_0_2_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_5

end WheelWeighted73
