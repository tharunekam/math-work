prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_2_2_0_weights : WheelWeightedCover.Points := [(1,2),(3,2),(4,2),(6,3),(9,2),(10,3),(13,2),(15,2),(16,3),(18,3),(19,3),(24,3),(25,3),(30,4),(31,4),(33,4),(34,5),(36,4),(39,4),(40,5),(43,4),(45,5),(46,5),(48,5),(51,4),(54,4),(55,4),(58,2),(60,4),(61,4),(64,3),(66,4),(69,3),(73,2),(75,3),(76,3),(78,3),(79,2),(81,2),(85,2),(88,2),(90,2),(93,1),(94,1)]
private def case_2_2_0_fixed : List (Nat × Nat) := [(3,2),(5,2),(7,0)]
private def case_2_2_0_bounds : List (Nat × Nat) := [(11,15),(13,13),(17,11),(19,9),(23,9),(29,8),(31,8),(37,7),(41,8),(43,7),(47,7),(53,6),(59,6),(61,5),(67,5),(71,5),(73,5)]
private theorem case_2_2_0_small : WheelWeightedCover.mass case_2_2_0_weights < 256 := by decide
private theorem case_2_2_0_cap11 : WheelWeightedCover.commonBound
    case_2_2_0_weights (11,15) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 11 15 256
    16981796905288767399399182 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap13 : WheelWeightedCover.commonBound
    case_2_2_0_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 13 13 256
    952609419489677293923607186697 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap17 : WheelWeightedCover.commonBound
    case_2_2_0_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 17 11 256
    2389998890597830542072081023467505780747 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap19 : WheelWeightedCover.commonBound
    case_2_2_0_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 19 9 256
    156892298840274653061094745460982793435088902 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap23 : WheelWeightedCover.commonBound
    case_2_2_0_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 23 9 256
    479664866051199295032050986864076621424359757268452872 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap29 : WheelWeightedCover.commonBound
    case_2_2_0_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 29 8 256
    212281355341474332442036681152638450547348758666087155985908500482 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap31 : WheelWeightedCover.commonBound
    case_2_2_0_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 31 8 256
    14162437634959771709835187255672490615883285550999150510041254007608378117 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap37 : WheelWeightedCover.commonBound
    case_2_2_0_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 37 7 256
    2983977480130813129816836092621618667897810894255237132421662013582612252782586726122752 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap41 : WheelWeightedCover.commonBound
    case_2_2_0_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 41 8 256
    14985349617973304842596681609159001877305065253824395403666028898515897139893400789982155821548032 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap43 : WheelWeightedCover.commonBound
    case_2_2_0_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 43 7 256
    279978806147390708182591588180748178716161071811489047144088292367245966517479277245304489862469452292 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap47 : WheelWeightedCover.commonBound
    case_2_2_0_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 47 7 256
    3619104335071076591984449500532533409686673088607427573973209116862526470279248920896150660084505121769824192257 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap53 : WheelWeightedCover.commonBound
    case_2_2_0_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 53 6 256
    2644224072174043255142265892385480577411657555616148616335439074130542524241854495180992091707069181347033643802242708669952 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap59 : WheelWeightedCover.commonBound
    case_2_2_0_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 59 6 256
    95268216672091571227095744907978910665426012395449497848907498200281124119127434962946418191454938355416230664944962074448468831527074268672 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap61 : WheelWeightedCover.commonBound
    case_2_2_0_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 61 5 256
    12487089469480641017097616014917573201905057996672280052934474795772002312725649810668057070588473568472423157334225380154895018096061038634992132 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap67 : WheelWeightedCover.commonBound
    case_2_2_0_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 67 5 256
    3514816625413871159467024987890619797959656431641122616346184064525861986393142242231978159492513275998361273924457653537175204528961616194909042346778178028032 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap71 : WheelWeightedCover.commonBound
    case_2_2_0_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 71 5 256
    44226125680694063135451877212981263956052468511411592911156283927187472678894980753526539792653848174534134850420725347708368443001268127810756453000397637481679421952 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_cap73 : WheelWeightedCover.commonBound
    case_2_2_0_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_0_weights 73 5 256
    44226125680694063135451877212981263956052468511411592911156283927187472678894980753526539792653848174534134850396110013677712915716937549541997001334886120026852753922 (by decide) case_2_2_0_small (by decide) (by decide)
private theorem case_2_2_0_checked : WheelWeightedCover.valid
    case_2_2_0_weights case_2_2_0_fixed case_2_2_0_bounds := by
  have caps : case_2_2_0_bounds.all (WheelWeightedCover.commonBound case_2_2_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_2_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_2_0 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_2_0_weights case_2_2_0_fixed case_2_2_0_bounds a case_2_2_0_checked
  intro z membership
  simp only [case_2_2_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_2_0

private def case_2_2_1_weights : WheelWeightedCover.Points := [(3,2),(4,2),(6,2),(9,3),(10,2),(13,3),(16,2),(18,3),(19,3),(21,3),(24,3),(25,3),(28,3),(30,3),(31,4),(33,5),(34,4),(39,5),(40,4),(45,4),(46,5),(48,5),(49,5),(51,5),(54,5),(55,5),(58,3),(60,5),(61,4),(63,5),(66,4),(69,4),(70,3),(73,2),(75,4),(76,2),(79,3),(81,3),(84,2),(88,2),(90,2),(91,2),(93,3),(94,1)]
private def case_2_2_1_fixed : List (Nat × Nat) := [(3,2),(5,2),(7,1)]
private def case_2_2_1_bounds : List (Nat × Nat) := [(11,16),(13,14),(17,10),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,7),(47,8),(53,7),(59,7),(61,6),(67,5),(71,6),(73,5)]
private theorem case_2_2_1_small : WheelWeightedCover.mass case_2_2_1_weights < 256 := by decide
private theorem case_2_2_1_cap11 : WheelWeightedCover.commonBound
    case_2_2_1_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 11 16 256
    14559259938032105001322512 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap13 : WheelWeightedCover.commonBound
    case_2_2_1_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 13 14 256
    795392248203888555893677820682 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap17 : WheelWeightedCover.commonBound
    case_2_2_1_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 17 10 256
    3074551268259307431785565970913779123977 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap19 : WheelWeightedCover.commonBound
    case_2_2_1_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 19 11 256
    179105930428939309542524161980421145815877637 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap23 : WheelWeightedCover.commonBound
    case_2_2_1_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 23 10 256
    576562424539683691497488228735986712738752083693996297 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap29 : WheelWeightedCover.commonBound
    case_2_2_1_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 29 9 256
    80882732508836931715694953682670818449602889926596276542499424109827 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap31 : WheelWeightedCover.commonBound
    case_2_2_1_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 31 8 256
    12416376794374058444865257297494157837974527375712084600722017208043374087 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap37 : WheelWeightedCover.commonBound
    case_2_2_1_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 37 8 256
    994677064628196005923725311669359249489564982128694837637590761655275205532855625516032 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap41 : WheelWeightedCover.commonBound
    case_2_2_1_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 41 8 256
    14993725525972511101778677083522686286140860236051232150307650483139970383931276373079977225224192 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap43 : WheelWeightedCover.commonBound
    case_2_2_1_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 43 7 256
    1102211126811203797117605330345994180076347743436711676628939294449144954737306249017306858658332672 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap47 : WheelWeightedCover.commonBound
    case_2_2_1_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 47 8 256
    4819227799513767664920328423500136079386433289700923566337490585356433960174966195277153963840084219559732905217 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap53 : WheelWeightedCover.commonBound
    case_2_2_1_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 53 7 256
    3305330475532220890341646482401368360551377981535012771741337964197136157498181308648057185195859891692482062465714379621632 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap59 : WheelWeightedCover.commonBound
    case_2_2_1_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 59 7 256
    142902322157832910623440308986514592327296885485959413880527414306080906915026980903096217912230176346636666906718411770577454705045613577472 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap61 : WheelWeightedCover.commonBound
    case_2_2_1_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 61 6 256
    15608885653902118989818609589274818043335318010210341713709663360136379134348397094152301732872230478930571811278639306591163287341308710935134212 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap67 : WheelWeightedCover.commonBound
    case_2_2_1_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 67 5 256
    3514776663861333085163260288348773647622780528119865952871247590566501043980320098110246055109748520766609950730149504881373873759561816513651554973326789312512 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap71 : WheelWeightedCover.commonBound
    case_2_2_1_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 71 6 256
    11380855440867237304214771118456008662520114202941108694941863077049457955280324926052546003724123275976882542786092185612922919448957011746755876769701019236038648922112 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_cap73 : WheelWeightedCover.commonBound
    case_2_2_1_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_1_weights 73 5 256
    11380855440867237304214771118456008662520114202941108694941863077049457955280324926052546003724123275976882542786067378716949700287055793780226065899241527738389659648002 (by decide) case_2_2_1_small (by decide) (by decide)
private theorem case_2_2_1_checked : WheelWeightedCover.valid
    case_2_2_1_weights case_2_2_1_fixed case_2_2_1_bounds := by
  have caps : case_2_2_1_bounds.all (WheelWeightedCover.commonBound case_2_2_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_2_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_2_1 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_2_1_weights case_2_2_1_fixed case_2_2_1_bounds a case_2_2_1_checked
  intro z membership
  simp only [case_2_2_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_2_1

private def case_2_2_2_weights : WheelWeightedCover.Points := [(1,2),(3,1),(4,2),(6,1),(10,1),(13,3),(15,2),(18,2),(19,3),(21,2),(24,2),(25,3),(28,3),(31,4),(33,3),(34,3),(36,2),(39,4),(40,4),(43,4),(45,4),(46,4),(48,4),(49,4),(54,3),(55,4),(60,3),(61,4),(63,4),(64,3),(66,3),(69,3),(70,3),(73,3),(75,3),(76,2),(78,2),(81,2),(84,2),(85,2),(88,1),(90,2),(91,2)]
private def case_2_2_2_fixed : List (Nat × Nat) := [(3,2),(5,2),(7,2)]
private def case_2_2_2_bounds : List (Nat × Nat) := [(11,13),(13,11),(17,9),(19,8),(23,8),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,6),(59,6),(61,4),(67,4),(71,5),(73,4)]
private theorem case_2_2_2_small : WheelWeightedCover.mass case_2_2_2_weights < 128 := by decide
private theorem case_2_2_2_cap11 : WheelWeightedCover.commonBound
    case_2_2_2_weights (11,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 11 13 128
    14259987932793901598091 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap13 : WheelWeightedCover.commonBound
    case_2_2_2_weights (13,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 13 11 128
    155964491822835726031127691 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap17 : WheelWeightedCover.commonBound
    case_2_2_2_weights (17,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 17 9 128
    26329122929589597306089356392530821 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap19 : WheelWeightedCover.commonBound
    case_2_2_2_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 19 8 128
    429372081972987370738799995285328233221 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap23 : WheelWeightedCover.commonBound
    case_2_2_2_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 23 8 128
    137739202908993801447046445769549908586866525063 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap29 : WheelWeightedCover.commonBound
    case_2_2_2_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 29 7 128
    302907226722437250655855119749027488002564400333855679168896 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap31 : WheelWeightedCover.commonBound
    case_2_2_2_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 31 7 128
    6646797925469927862082501214931480962795801066961433139901203204 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap37 : WheelWeightedCover.commonBound
    case_2_2_2_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 37 6 128
    36186373808921312434797383989036491672455428507647380372224570113856674824832 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap41 : WheelWeightedCover.commonBound
    case_2_2_2_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 41 6 128
    11716723623499606327791537693960362599747807574706521477496843340030841818886434816256 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap43 : WheelWeightedCover.commonBound
    case_2_2_2_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 43 6 128
    64162529117991048998223224386166990012890277316032429780613095253832774006982221685145860 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap47 : WheelWeightedCover.commonBound
    case_2_2_2_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 47 6 128
    34443858361332767590514956384807595712668662909770289501733873343944264604130844881990295073391360 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap53 : WheelWeightedCover.commonBound
    case_2_2_2_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 53 6 128
    72231802378041436310794891037936529460568803379189902911588497276289397160300774638661828799982758593152 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap59 : WheelWeightedCover.commonBound
    case_2_2_2_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 59 6 128
    317063018611684056713685942242153936989794034746560509709631203025247521795082950325595005013072572220905360585720448 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap61 : WheelWeightedCover.commonBound
    case_2_2_2_weights (61,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 61 4 128
    8123055744811637802532819361820376479653590681254881657316270568202893981507914934386566209456589715155572867857246030689009924 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap67 : WheelWeightedCover.commonBound
    case_2_2_2_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 67 4 128
    35727780207855148845472560510695599297728301864075512860195197706535604663064025291760357494907878552812745595307201256129786088896640106752 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap71 : WheelWeightedCover.commonBound
    case_2_2_2_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 71 5 128
    9664933547506092156212573868912203393293259147419052547135462807195348609921599022956492986844927883483682272057541963519546345705471095080591868160 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_cap73 : WheelWeightedCover.commonBound
    case_2_2_2_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_2_weights 73 4 128
    9664933547506092156212573868912203393293259147419052547135462807195348609921599022956492986844927883483679462857126501636034814281578291338246406403 (by decide) case_2_2_2_small (by decide) (by decide)
private theorem case_2_2_2_checked : WheelWeightedCover.valid
    case_2_2_2_weights case_2_2_2_fixed case_2_2_2_bounds := by
  have caps : case_2_2_2_bounds.all (WheelWeightedCover.commonBound case_2_2_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_2_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_2_2 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_2_2_weights case_2_2_2_fixed case_2_2_2_bounds a case_2_2_2_checked
  intro z membership
  simp only [case_2_2_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_2_2

private def case_2_2_3_weights : WheelWeightedCover.Points := [(1,2),(4,3),(6,3),(9,2),(13,2),(15,2),(16,4),(18,3),(19,3),(21,3),(25,3),(28,5),(30,4),(33,5),(34,5),(36,3),(39,5),(40,5),(43,5),(46,6),(48,6),(49,5),(51,5),(54,6),(55,5),(58,6),(60,5),(61,5),(63,4),(64,4),(69,4),(70,4),(75,3),(76,4),(78,4),(79,3),(81,3),(84,4),(85,3),(88,3),(90,3),(91,2),(93,2)]
private def case_2_2_3_fixed : List (Nat × Nat) := [(3,2),(5,2),(7,3)]
private def case_2_2_3_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,13),(23,12),(29,10),(31,9),(37,9),(41,9),(43,9),(47,8),(53,8),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_2_2_3_small : WheelWeightedCover.mass case_2_2_3_weights < 256 := by decide
private theorem case_2_2_3_cap11 : WheelWeightedCover.commonBound
    case_2_2_3_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 11 18 256
    21803425535889501909289741 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap13 : WheelWeightedCover.commonBound
    case_2_2_3_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 13 16 256
    1190915304385595697206676883981 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap17 : WheelWeightedCover.commonBound
    case_2_2_3_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 17 13 256
    4433006784189938934960343741513727609101 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap19 : WheelWeightedCover.commonBound
    case_2_2_3_weights (19,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 19 13 256
    134679008878984551528280479497640684693490951 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap23 : WheelWeightedCover.commonBound
    case_2_2_3_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 23 12 256
    193814151042200978633857222177377050142133179734624266 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap29 : WheelWeightedCover.commonBound
    case_2_2_3_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 29 10 256
    135119387058529282526825808815711387621650755614323449682696828422406 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap31 : WheelWeightedCover.commonBound
    case_2_2_3_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 31 9 256
    15950152120119060967919168302301001967990276667057211181971171291341325826 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap37 : WheelWeightedCover.commonBound
    case_2_2_3_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 37 9 256
    1492007919229310237486323924179288893787379009460054587046845018666021916729229298959616 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap41 : WheelWeightedCover.commonBound
    case_2_2_3_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 41 9 256
    17129713072648270314575640085345411727004288464746075144120611942883809723566081840505322503471616 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap43 : WheelWeightedCover.commonBound
    case_2_2_3_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 43 9 256
    422150111634578419896939195641875861773770395715940612640619234502447900719117167476251209670942982661 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap47 : WheelWeightedCover.commonBound
    case_2_2_3_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 47 8 256
    4809833844198716529844240236857008109049699680678031690502266101303214073042045736973091703582182804713413871616 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap53 : WheelWeightedCover.commonBound
    case_2_2_3_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 53 8 256
    3305330514934818919646163733215379879705665476789369190038371572942323658348866337095024324225343865687828165445572192700416 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap59 : WheelWeightedCover.commonBound
    case_2_2_3_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 59 7 256
    285804630075234268937045063048671073858587740704397014887391128874184177934149463181999070674442567923878651840579302714621726643966311728896 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap61 : WheelWeightedCover.commonBound
    case_2_2_3_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 61 6 256
    15609028556210036391176923194028880199816849301065560151310672174078630804358402577960357671124704710961122714181199279991699153763771698915836421 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap67 : WheelWeightedCover.commonBound
    case_2_2_3_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 67 6 256
    53840732730122914438657036693041728184941079931338801569649809673476789177818311984645548494426524648081792266722302055719546348450513696557851990106046976 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap71 : WheelWeightedCover.commonBound
    case_2_2_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 71 6 256
    15154817862174055833327722737195455922124954817462953536278134763225404176915646210947530449103520633957202547242652913050601388552733656307696480589397470975439944024576 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_cap73 : WheelWeightedCover.commonBound
    case_2_2_3_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_3_weights 73 6 256
    15154817862174055833327722737195455922124954817462953536278134763225404176915646210947530449103520633957202547242652721488641697945808259083197729969886146285242905985536 (by decide) case_2_2_3_small (by decide) (by decide)
private theorem case_2_2_3_checked : WheelWeightedCover.valid
    case_2_2_3_weights case_2_2_3_fixed case_2_2_3_bounds := by
  have caps : case_2_2_3_bounds.all (WheelWeightedCover.commonBound case_2_2_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_2_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_2_3 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_2_3_weights case_2_2_3_fixed case_2_2_3_bounds a case_2_2_3_checked
  intro z membership
  simp only [case_2_2_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_2_3

private def case_2_2_4_weights : WheelWeightedCover.Points := [(1,6),(3,5),(6,2),(9,7),(10,4),(13,8),(15,10),(16,7),(19,8),(21,8),(24,6),(28,7),(30,9),(31,11),(33,11),(34,8),(36,8),(40,10),(43,11),(45,10),(48,11),(49,11),(51,11),(54,8),(55,11),(58,8),(61,11),(63,10),(64,9),(66,5),(69,9),(70,6),(73,9),(75,7),(76,4),(78,6),(79,9),(84,3),(85,6),(90,3),(91,5),(93,5),(94,3)]
private def case_2_2_4_fixed : List (Nat × Nat) := [(3,2),(5,2),(7,4)]
private def case_2_2_4_bounds : List (Nat × Nat) := [(11,35),(13,31),(17,26),(19,25),(23,24),(29,19),(31,20),(37,17),(41,16),(43,18),(47,17),(53,16),(59,14),(61,14),(67,11),(71,11),(73,11)]
private theorem case_2_2_4_small : WheelWeightedCover.mass case_2_2_4_weights < 512 := by decide
private theorem case_2_2_4_cap11 : WheelWeightedCover.commonBound
    case_2_2_4_weights (11,35) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 11 35 512
    43410264473602458586255473691 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap13 : WheelWeightedCover.commonBound
    case_2_2_4_weights (13,31) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 13 31 512
    7476640448583189627527146755341331 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap17 : WheelWeightedCover.commonBound
    case_2_2_4_weights (17,26) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 17 26 512
    469449984762526711683127468879540447740435993 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap19 : WheelWeightedCover.commonBound
    case_2_2_4_weights (19,25) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 19 25 512
    58734633271106862600285138724463298617952192961548 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap23 : WheelWeightedCover.commonBound
    case_2_2_4_weights (23,24) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 23 24 512
    6034673224784109609113662333910643154586943065567573019471369 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap29 : WheelWeightedCover.commonBound
    case_2_2_4_weights (29,19) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 29 19 512
    50744234630221643074070552620055375149898219169338420974199490033004084731400 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap31 : WheelWeightedCover.commonBound
    case_2_2_4_weights (31,20) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 31 20 512
    37961351018695728769292051388745588982943138869244747258019021493722341439410546192 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap37 : WheelWeightedCover.commonBound
    case_2_2_4_weights (37,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 37 17 512
    580989521066095486278516159515815363622909138737420615016272491574059967418808417387443760636369408 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap41 : WheelWeightedCover.commonBound
    case_2_2_4_weights (41,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 41 16 512
    23485506563810760766768273369472182486916668633086912001396590506632088973291471489593469666334687814030461952 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap43 : WheelWeightedCover.commonBound
    case_2_2_4_weights (43,18) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 43 18 512
    3697568927744951353711495271468133527506213463915339568557662108519419158178171276941552387039214571909639284722699 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap47 : WheelWeightedCover.commonBound
    case_2_2_4_weights (47,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 47 17 512
    212365041339978982053898366335090766056029290218214097618213141076804806448246208651612133749240940614804586580970132030104067 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap53 : WheelWeightedCover.commonBound
    case_2_2_4_weights (53,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 53 16 512
    16374285365631768551651605516064551622398879742108004189824332422479527651473065134704847728058374097595950332289305798132667655467167390720 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap59 : WheelWeightedCover.commonBound
    case_2_2_4_weights (59,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 59 14 512
    109836763688916112178145253990435396094103880037752319584156416038970060806263977439169907293200518598974958110603949676510564366617096215902070773069671828480 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap61 : WheelWeightedCover.commonBound
    case_2_2_4_weights (61,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 61 14 512
    109836763688916112178145253990435396094103880037752319584156415838070188561838240564965198702312314935688318745976518715140364154553131692278518511532423777291 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap67 : WheelWeightedCover.commonBound
    case_2_2_4_weights (67,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 67 11 512
    324183134623133006902263870332062312687020233663595214555194028766751002364950451897473719594779474249568699706173763388991731645529731690157860854494895205532990971734288496856064 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap71 : WheelWeightedCover.commonBound
    case_2_2_4_weights (71,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 71 11 512
    26811369978073022453153119802637809166039835580114108296168348608963738168952936892228379276644218414720353501876072351553594329642129007958212962563063664500172261815454516042989679973501952 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_cap73 : WheelWeightedCover.commonBound
    case_2_2_4_weights (73,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_4_weights 73 11 512
    26811369978073022453153119802637809166039835580114108296168348608963738168952936892228379276644218414720353501876072351553594329023058480311637527142738871398668984522760299474554569294089225 (by decide) case_2_2_4_small (by decide) (by decide)
private theorem case_2_2_4_checked : WheelWeightedCover.valid
    case_2_2_4_weights case_2_2_4_fixed case_2_2_4_bounds := by
  have caps : case_2_2_4_bounds.all (WheelWeightedCover.commonBound case_2_2_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_2_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_2_4 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_2_4_weights case_2_2_4_fixed case_2_2_4_bounds a case_2_2_4_checked
  intro z membership
  simp only [case_2_2_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_2_4

private def case_2_2_5_weights : WheelWeightedCover.Points := [(1,2),(3,2),(4,4),(6,3),(10,4),(13,2),(15,3),(16,5),(18,4),(21,3),(24,4),(25,1),(28,6),(30,5),(31,4),(34,6),(36,5),(39,6),(43,5),(45,5),(46,6),(48,6),(49,5),(51,5),(55,6),(58,5),(60,6),(63,4),(64,5),(66,6),(69,3),(70,4),(73,3),(76,4),(78,5),(79,3),(81,2),(84,4),(88,3),(90,4),(91,2),(93,2),(94,3)]
private def case_2_2_5_fixed : List (Nat × Nat) := [(3,2),(5,2),(7,5)]
private def case_2_2_5_bounds : List (Nat × Nat) := [(11,19),(13,18),(17,14),(19,13),(23,12),(29,10),(31,10),(37,10),(41,9),(43,8),(47,9),(53,8),(59,8),(61,7),(67,6),(71,6),(73,6)]
private theorem case_2_2_5_small : WheelWeightedCover.mass case_2_2_5_weights < 256 := by decide
private theorem case_2_2_5_cap11 : WheelWeightedCover.commonBound
    case_2_2_5_weights (11,19) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 11 19 256
    19385481590884484292743695 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap13 : WheelWeightedCover.commonBound
    case_2_2_5_weights (13,18) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 13 18 256
    1192156838237432087874758183695 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap17 : WheelWeightedCover.commonBound
    case_2_2_5_weights (17,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 17 14 256
    3081202701948380154646122653276602697995 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap19 : WheelWeightedCover.commonBound
    case_2_2_5_weights (19,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 19 13 256
    157240413008263655667339279070641916918369540 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap23 : WheelWeightedCover.commonBound
    case_2_2_5_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 23 12 256
    673101903908965214337247705389993214458305541669784585 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap29 : WheelWeightedCover.commonBound
    case_2_2_5_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 29 10 256
    161763795396393114005324669766362114995533207540914159078140407319045 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap31 : WheelWeightedCover.commonBound
    case_2_2_5_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 31 10 256
    8889719421930174134836616736654829280707203949271092965743914190624852230 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap37 : WheelWeightedCover.commonBound
    case_2_2_5_weights (37,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 37 10 256
    3978631541500748451694313286886930958364850098801678476845832753234605532498992235676160 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap41 : WheelWeightedCover.commonBound
    case_2_2_5_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 41 9 256
    4322134684791255543974411626636693610409917960065488899576905312606508703125498508283621193351680 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap43 : WheelWeightedCover.commonBound
    case_2_2_5_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 43 8 256
    2187300852168305908291727627117589315871848719163112974742985217915477428615373124632106746637713925 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap47 : WheelWeightedCover.commonBound
    case_2_2_5_weights (47,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 47 9 256
    4821576592948490899139298031057943593350215424386293082349934525508092235569939792955878285462273940987434043395 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap53 : WheelWeightedCover.commonBound
    case_2_2_5_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 53 8 256
    3305330514934830662359079232147971562431510779601297888966626784295164031894344771365908177216884801661187878761832290583040 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap59 : WheelWeightedCover.commonBound
    case_2_2_5_weights (59,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 59 8 256
    238170530212467069878819437553348735551185062421377982022581471905545118897595744885503207029106342666735167447514300677046153021489772759040 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap61 : WheelWeightedCover.commonBound
    case_2_2_5_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 61 7 256
    18730729472426165855359462198196551183227140041052248283136958496129285099160230888376461101499256173249137131811695741057146689138341787451261440 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap67 : WheelWeightedCover.commonBound
    case_2_2_5_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 67 6 256
    5272231851516975610174149790829496976522107645755435690278024133640646468780609225789368212125077620742929666390459908959099959338050827600647742146414075118080 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap71 : WheelWeightedCover.commonBound
    case_2_2_5_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 71 6 256
    15140075826724274698204774651873181630562614528739624520530294558841524191362274871485500424060678970972760943746013944676874576616990117232889669168975277969407192793600 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_cap73 : WheelWeightedCover.commonBound
    case_2_2_5_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_5_weights 73 6 256
    15140075826724274698204774651873181630562614528739624520530294558841524191362274871485500424060678970972760943745940194451380871911338438200406561063349107811870845174275 (by decide) case_2_2_5_small (by decide) (by decide)
private theorem case_2_2_5_checked : WheelWeightedCover.valid
    case_2_2_5_weights case_2_2_5_fixed case_2_2_5_bounds := by
  have caps : case_2_2_5_bounds.all (WheelWeightedCover.commonBound case_2_2_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_2_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_2_5 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_2_5_weights case_2_2_5_fixed case_2_2_5_bounds a case_2_2_5_checked
  intro z membership
  simp only [case_2_2_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_2_5

private def case_2_2_6_weights : WheelWeightedCover.Points := [(1,7),(3,7),(4,5),(9,8),(10,4),(15,14),(16,9),(18,6),(19,13),(21,11),(24,7),(25,13),(28,9),(30,13),(31,17),(33,14),(36,11),(39,17),(40,12),(43,17),(45,17),(46,16),(49,17),(51,17),(54,15),(58,13),(60,11),(61,17),(63,17),(64,15),(66,11),(70,10),(73,14),(75,12),(78,9),(79,16),(81,13),(84,4),(85,9),(88,3),(91,9),(93,10),(94,6)]
private def case_2_2_6_fixed : List (Nat × Nat) := [(3,2),(5,2),(7,6)]
private def case_2_2_6_bounds : List (Nat × Nat) := [(11,53),(13,48),(17,42),(19,38),(23,35),(29,28),(31,30),(37,25),(41,25),(43,27),(47,26),(53,22),(59,22),(61,22),(67,17),(71,17),(73,17)]
private theorem case_2_2_6_small : WheelWeightedCover.mass case_2_2_6_weights < 512 := by decide
private theorem case_2_2_6_cap11 : WheelWeightedCover.commonBound
    case_2_2_6_weights (11,53) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 11 53 512
    58309156184432983615077106204 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap13 : WheelWeightedCover.commonBound
    case_2_2_6_weights (13,48) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 13 48 512
    14618604965630444604397329038990371 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap17 : WheelWeightedCover.commonBound
    case_2_2_6_weights (17,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 17 42 512
    603950931387982452560399795391869760915905050 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap19 : WheelWeightedCover.commonBound
    case_2_2_6_weights (19,38) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 19 38 512
    140544783227445594724593682977661540448679495748109 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap23 : WheelWeightedCover.commonBound
    case_2_2_6_weights (23,35) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 23 35 512
    10453771260458321415072076860923752894548895189086156350047248 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap29 : WheelWeightedCover.commonBound
    case_2_2_6_weights (29,28) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 29 28 512
    65260375123092832444242441499708155483880317111424265804877996291183264935437 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap31 : WheelWeightedCover.commonBound
    case_2_2_6_weights (31,30) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 31 30 512
    56988299955923352123875595646355177640015096315134866897192610932099118208075971611 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap37 : WheelWeightedCover.commonBound
    case_2_2_6_weights (37,25) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 37 25 512
    854394820479488499350663691758113126660489732814474366238656229662432267185043754422577270425396736 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap41 : WheelWeightedCover.commonBound
    case_2_2_6_weights (41,25) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 41 25 512
    58791687023810979978815619081967230302832756101539843137012857720602237013651169418582075295727724214659321344 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap43 : WheelWeightedCover.commonBound
    case_2_2_6_weights (43,27) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 43 27 512
    5545745197183908329279019000312292050431439755113154762072053089090867712601531523451329379914092253247676234075665 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap47 : WheelWeightedCover.commonBound
    case_2_2_6_weights (47,26) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 47 26 512
    1101403333874885849146468534936760569075312823050771534697343697268157739116656874493507564955874923299033521816030380978081286 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap53 : WheelWeightedCover.commonBound
    case_2_2_6_weights (53,22) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 53 22 512
    25305713558344598337716742351449778987613292055212820645917833715157356065278063214027814480578308040549423290757120433796078593461333273600 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap59 : WheelWeightedCover.commonBound
    case_2_2_6_weights (59,22) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 59 22 512
    178484739166392731223138486876587155327323499801456165528087949773657890954678653678027966900353460189448960156765452955482000602339004124574789737278326711296 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap61 : WheelWeightedCover.commonBound
    case_2_2_6_weights (61,22) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 61 22 512
    39590619876719294561463962006123516945208661964556667827452177126933542568056062235300088450816048684780164325946620349035399058352870145155367095856492783341932049 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap67 : WheelWeightedCover.commonBound
    case_2_2_6_weights (67,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 67 17 512
    713201706569616364151159031491703733574286554924522562674162811095614689387828700686757404150861746430537564305303495122717154838684970283639484848978604410659872286306173013986816 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap71 : WheelWeightedCover.commonBound
    case_2_2_6_weights (71,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 71 17 512
    44555084157179951888612307826068066501152138374673504626986949495284271865867854791984633498707962480114165550860170363114017967360847201010829044186502087107234748292041858164674417110027776 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_cap73 : WheelWeightedCover.commonBound
    case_2_2_6_weights (73,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_2_6_weights 73 17 512
    44555084157179951888612307826068066501152138374673504626986949495284271865867854791984633498707962480114165550860170363114017966122706147268126697563011219852682839760780974514319989620608526 (by decide) case_2_2_6_small (by decide) (by decide)
private theorem case_2_2_6_checked : WheelWeightedCover.valid
    case_2_2_6_weights case_2_2_6_fixed case_2_2_6_bounds := by
  have caps : case_2_2_6_bounds.all (WheelWeightedCover.commonBound case_2_2_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_2_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_2_6 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_2_6_weights case_2_2_6_fixed case_2_2_6_bounds a case_2_2_6_checked
  intro z membership
  simp only [case_2_2_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_2_6

end WheelWeighted73
