prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_3_0_weights : WheelWeightedCover.Points := [(1,3),(2,2),(4,2),(5,2),(10,2),(11,1),(16,4),(17,3),(19,3),(20,3),(22,3),(25,3),(26,3),(29,3),(31,5),(32,4),(34,4),(37,3),(40,5),(41,4),(44,5),(46,5),(47,5),(50,5),(52,5),(55,5),(59,4),(61,4),(62,4),(64,4),(65,5),(67,4),(71,3),(74,2),(76,3),(79,3),(80,4),(82,3),(85,1),(86,2),(89,1),(92,2),(94,2),(95,2)]
private def case_0_3_0_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,0)]
private def case_0_3_0_bounds : List (Nat × Nat) := [(11,15),(13,14),(17,13),(19,11),(23,10),(29,8),(31,9),(37,7),(41,7),(43,8),(47,7),(53,7),(59,6),(61,7),(67,5),(71,5),(73,5)]
private theorem case_0_3_0_small : WheelWeightedCover.mass case_0_3_0_weights < 256 := by decide
private theorem case_0_3_0_cap11 : WheelWeightedCover.commonBound
    case_0_3_0_weights (11,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 11 15 256
    16991352319286309798153230 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap13 : WheelWeightedCover.commonBound
    case_0_3_0_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 13 14 256
    558627738987597644170475212045 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap17 : WheelWeightedCover.commonBound
    case_0_3_0_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 17 13 256
    4429055365309416644221821815189701724680 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap19 : WheelWeightedCover.commonBound
    case_0_3_0_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 19 11 256
    112376895904724806465322837255829576022165000 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap23 : WheelWeightedCover.commonBound
    case_0_3_0_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 23 10 256
    290716105542520203789616095468612178503864277292156935 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap29 : WheelWeightedCover.commonBound
    case_0_3_0_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 29 8 256
    54028501474853190278872691235428464168778312181603193497713002415875 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap31 : WheelWeightedCover.commonBound
    case_0_3_0_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 31 9 256
    10621895574048631136623434951864755883368484813221693032920510480603678985 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap37 : WheelWeightedCover.commonBound
    case_0_3_0_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 37 7 256
    53120317958806700184449486195768526626403218968838924395081567496475812337121821445 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap41 : WheelWeightedCover.commonBound
    case_0_3_0_weights (41,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 41 7 256
    10713408136717782670689915951907270984541538531390663773675302571635501774940242266540588503532295 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap43 : WheelWeightedCover.commonBound
    case_0_3_0_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 43 8 256
    142182002078066152072588811060634717857359068131487903192155909199344230628213136148695821631795365890 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap47 : WheelWeightedCover.commonBound
    case_0_3_0_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 47 7 256
    3010877461230555993350994964993965504962018295634791421815936278229019951646363180051778692927483641666853799175 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap53 : WheelWeightedCover.commonBound
    case_0_3_0_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 53 7 256
    846164551301681217815299409635920382169874368912037722104880788480819132786059533931492112978790511040843658479933389149766400 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap59 : WheelWeightedCover.commonBound
    case_0_3_0_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 59 6 256
    14196069680063123382722698438111717135780117980549344374434129593404271335830651908819753405211354442300605990364574204115040466240260 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap61 : WheelWeightedCover.commonBound
    case_0_3_0_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 61 7 256
    48777321112883448295400580098240921965433563114920292211725155235078161642395722956719464000145616402483063396788323049571285089355542909028100 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap67 : WheelWeightedCover.commonBound
    case_0_3_0_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 67 5 256
    17215626203590665942733204529376781598471594305809674539415295643333575490444262770920499026135400554603771698872599867391383136658221225872598543489256522500 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap71 : WheelWeightedCover.commonBound
    case_0_3_0_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 71 5 256
    899799974534842867228050434741725748555537895254689136294690529818010849709788018326579057719750176309419874564217728393380678528220048668018637525091870690116355 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_cap73 : WheelWeightedCover.commonBound
    case_0_3_0_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_0_weights 73 5 256
    2898403143162743733056356785427040942965921245835364144247615574883329886535181168111933343263020991191597888333033904395475410323109021586777025377940453513698396726232320 (by decide) case_0_3_0_small (by decide) (by decide)
private theorem case_0_3_0_checked : WheelWeightedCover.valid
    case_0_3_0_weights case_0_3_0_fixed case_0_3_0_bounds := by
  have caps : case_0_3_0_bounds.all (WheelWeightedCover.commonBound case_0_3_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_0 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_0_weights case_0_3_0_fixed case_0_3_0_bounds a case_0_3_0_checked
  intro z membership
  simp only [case_0_3_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_0

private def case_0_3_1_weights : WheelWeightedCover.Points := [(2,2),(4,2),(5,2),(7,3),(10,2),(11,3),(14,2),(16,2),(17,3),(19,3),(20,3),(25,3),(26,3),(31,4),(32,4),(34,4),(35,5),(37,4),(40,4),(41,5),(44,4),(46,5),(47,5),(49,5),(52,4),(55,4),(56,4),(59,2),(61,4),(62,4),(65,3),(67,4),(70,3),(74,2),(76,3),(77,3),(79,3),(80,2),(82,2),(86,2),(89,2),(91,2),(94,1),(95,1)]
private def case_0_3_1_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,1)]
private def case_0_3_1_bounds : List (Nat × Nat) := [(11,15),(13,13),(17,11),(19,9),(23,9),(29,8),(31,8),(37,7),(41,8),(43,7),(47,7),(53,6),(59,6),(61,5),(67,5),(71,5),(73,5)]
private theorem case_0_3_1_small : WheelWeightedCover.mass case_0_3_1_weights < 256 := by decide
private theorem case_0_3_1_cap11 : WheelWeightedCover.commonBound
    case_0_3_1_weights (11,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 11 15 256
    14549870255093492099255822 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap13 : WheelWeightedCover.commonBound
    case_0_3_1_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 13 13 256
    479096145537342157076424362252 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap17 : WheelWeightedCover.commonBound
    case_0_3_1_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 17 11 256
    2053714470722892244085445489952844942087 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap19 : WheelWeightedCover.commonBound
    case_0_3_1_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 19 9 256
    201493107343434514008247693425731300665853447 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap23 : WheelWeightedCover.commonBound
    case_0_3_1_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 23 9 256
    194562439835910859537290465178880395136968086035761157 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap29 : WheelWeightedCover.commonBound
    case_0_3_1_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 29 8 256
    54344026967417429105161390375075443340121282218518311932392576123392 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap31 : WheelWeightedCover.commonBound
    case_0_3_1_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 31 8 256
    7081245883570450731214655930660477251434080254514904337511525700459496712 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap37 : WheelWeightedCover.commonBound
    case_0_3_1_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 37 7 256
    9743788055878882442906557617568587538941304614611911392806969255749301090937068650502 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap41 : WheelWeightedCover.commonBound
    case_0_3_1_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 41 8 256
    8560733830895172052871594488867091222050200915923459593404836802651919213802736594283830525952007 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap43 : WheelWeightedCover.commonBound
    case_0_3_1_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 43 7 256
    2742624042286556905293596081316851444578472232410952086951615173627550709544722609869620100752081922 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap47 : WheelWeightedCover.commonBound
    case_0_3_1_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 47 7 256
    3006189550200001010229069789212604323231921531967552657103407254797672372021850044392703632768100841669649694982 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap53 : WheelWeightedCover.commonBound
    case_0_3_1_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 53 6 256
    676921362476555073316420068450683027817384334237734045781872402977418886205914750766333975477009710424840612813374133419507712 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap59 : WheelWeightedCover.commonBound
    case_0_3_1_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 59 6 256
    2918711752926467782338683489366688136183664984333233155792198751064967204443324391626828933194300407150839921049688120710876491283824642 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap61 : WheelWeightedCover.commonBound
    case_0_3_1_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 61 5 256
    24388663468055442234136510696442601130349059173235071448821061251931506326356527829160533633455061277550809241315474714397537000421736916845572 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap67 : WheelWeightedCover.commonBound
    case_0_3_1_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 67 5 256
    10297197311740261450695362802296503732622839744063164472005996253152382346839947578271609305227225596303997956980280875199148315313808095011804602180804149252 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap71 : WheelWeightedCover.commonBound
    case_0_3_1_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 71 5 256
    11321888174257680162675680566523203572749431938921367785256008685359993005797115072902794186919385132680738521707705689013342321408324640719553651968101795195309932019712 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_cap73 : WheelWeightedCover.commonBound
    case_0_3_1_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_1_weights 73 5 256
    11321888174257680162675680566523203572749431938921367785256008685359993005797115072902794186919385132680738521701404163501494506423536012682751232341730846726874305004032 (by decide) case_0_3_1_small (by decide) (by decide)
private theorem case_0_3_1_checked : WheelWeightedCover.valid
    case_0_3_1_weights case_0_3_1_fixed case_0_3_1_bounds := by
  have caps : case_0_3_1_bounds.all (WheelWeightedCover.commonBound case_0_3_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_1 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_1_weights case_0_3_1_fixed case_0_3_1_bounds a case_0_3_1_checked
  intro z membership
  simp only [case_0_3_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_1

private def case_0_3_2_weights : WheelWeightedCover.Points := [(4,1),(5,1),(7,1),(10,1),(11,1),(14,1),(17,1),(19,1),(20,1),(22,1),(25,1),(26,1),(29,1),(31,2),(32,2),(34,2),(35,2),(40,2),(41,2),(46,2),(47,2),(49,2),(50,2),(52,2),(55,2),(56,2),(59,1),(61,2),(62,2),(64,2),(67,2),(70,2),(71,1),(74,1),(76,1),(77,1),(80,1),(82,1),(85,1),(89,1),(91,1),(92,1),(94,1),(95,1)]
private def case_0_3_2_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,2)]
private def case_0_3_2_bounds : List (Nat × Nat) := [(11,7),(13,6),(17,4),(19,5),(23,4),(29,4),(31,4),(37,3),(41,3),(43,3),(47,3),(53,3),(59,3),(61,3),(67,2),(71,2),(73,2)]
private theorem case_0_3_2_small : WheelWeightedCover.mass case_0_3_2_weights < 64 := by decide
private theorem case_0_3_2_cap11 : WheelWeightedCover.commonBound
    case_0_3_2_weights (11,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 11 7 64
    4703759539925172677 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap13 : WheelWeightedCover.commonBound
    case_0_3_2_weights (13,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 13 6 64
    19264274659435397271812 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap17 : WheelWeightedCover.commonBound
    case_0_3_2_weights (17,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 17 4 64
    321943009507967274243536204036 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap19 : WheelWeightedCover.commonBound
    case_0_3_2_weights (19,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 19 5 64
    994079547788117722951834210676867 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap23 : WheelWeightedCover.commonBound
    case_0_3_2_weights (23,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 23 4 64
    11061857463635706194702456389390560145667 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap29 : WheelWeightedCover.commonBound
    case_0_3_2_weights (29,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 29 4 64
    17813501461369778396333020986897814216460970504257 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap31 : WheelWeightedCover.commonBound
    case_0_3_2_weights (31,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 31 4 64
    4645757194345982604878369240109807420097171023926407364 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap37 : WheelWeightedCover.commonBound
    case_0_3_2_weights (37,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 37 3 64
    3368958363240821229110138823916855874764191819410681879524544513 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap41 : WheelWeightedCover.commonBound
    case_0_3_2_weights (41,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 41 3 64
    3561301225244572758731722834702894791531967080221125345928145268319191043 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap43 : WheelWeightedCover.commonBound
    case_0_3_2_weights (43,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 43 3 64
    7466723309482194562585569779986567546260234011175966405845484817982520295424 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap47 : WheelWeightedCover.commonBound
    case_0_3_2_weights (47,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 47 3 64
    244760399359821202474368160948570645461159345320682179716758361769334021108372348995 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap53 : WheelWeightedCover.commonBound
    case_0_3_2_weights (53,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 53 3 64
    16691536463243224200487690507327292790070217142724723936149387891897945862325783961025443799040 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap59 : WheelWeightedCover.commonBound
    case_0_3_2_weights (59,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 59 3 64
    284342610913328013411649482662869457002238074647771518006921305006846345692021170066418772695249854465 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap61 : WheelWeightedCover.commonBound
    case_0_3_2_weights (61,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 61 3 64
    36696262198452057513786545974316053922201935132675749559423814520550073299094771914548388427135171711991938 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap67 : WheelWeightedCover.commonBound
    case_0_3_2_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 67 2 64
    78823552303773898915466178192639060868543298141939745663783778197385505216103146515539217808675031779298577620664322 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap71 : WheelWeightedCover.commonBound
    case_0_3_2_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 71 2 64
    5415391154407564770186581349673302560561924861358277680309885321826568345185844193092999559161496264039804960238410769128226817 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_cap73 : WheelWeightedCover.commonBound
    case_0_3_2_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_2_weights 73 2 64
    178707247036958493493837467858616034025339242072346813628464859110240400083037445633068756189537374236872096632789523779438248000 (by decide) case_0_3_2_small (by decide) (by decide)
private theorem case_0_3_2_checked : WheelWeightedCover.valid
    case_0_3_2_weights case_0_3_2_fixed case_0_3_2_bounds := by
  have caps : case_0_3_2_bounds.all (WheelWeightedCover.commonBound case_0_3_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_2 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_2_weights case_0_3_2_fixed case_0_3_2_bounds a case_0_3_2_checked
  intro z membership
  simp only [case_0_3_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_2

private def case_0_3_3_weights : WheelWeightedCover.Points := [(1,1),(2,1),(4,1),(5,1),(7,1),(11,1),(14,1),(16,1),(19,1),(20,1),(22,1),(25,1),(26,2),(29,2),(32,2),(34,2),(35,2),(37,1),(40,2),(41,2),(44,2),(46,2),(47,2),(49,2),(50,2),(55,2),(56,2),(61,2),(62,2),(64,2),(65,2),(67,1),(70,1),(71,1),(74,1),(76,1),(77,1),(79,1),(82,1),(85,1),(86,1),(89,1),(91,1),(92,1)]
private def case_0_3_3_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,3)]
private def case_0_3_3_bounds : List (Nat × Nat) := [(11,7),(13,6),(17,4),(19,5),(23,4),(29,4),(31,4),(37,3),(41,3),(43,3),(47,3),(53,3),(59,3),(61,3),(67,2),(71,2),(73,2)]
private theorem case_0_3_3_small : WheelWeightedCover.mass case_0_3_3_weights < 64 := by decide
private theorem case_0_3_3_cap11 : WheelWeightedCover.commonBound
    case_0_3_3_weights (11,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 11 7 64
    5838103559703650759 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap13 : WheelWeightedCover.commonBound
    case_0_3_3_weights (13,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 13 6 64
    19336908991301451792773 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap17 : WheelWeightedCover.commonBound
    case_0_3_3_weights (17,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 17 4 64
    321943009581753969063397961987 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap19 : WheelWeightedCover.commonBound
    case_0_3_3_weights (19,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 19 5 64
    989088134552416654713396189475010 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap23 : WheelWeightedCover.commonBound
    case_0_3_3_weights (23,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 23 4 64
    11146969593820056292211464013908670427395 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap29 : WheelWeightedCover.commonBound
    case_0_3_3_weights (29,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 29 4 64
    392049263768156372150788416128728068927578365239362 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap31 : WheelWeightedCover.commonBound
    case_0_3_3_weights (31,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 31 4 64
    4669328384119008315381613380169570213285374118270611650 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap37 : WheelWeightedCover.commonBound
    case_0_3_3_weights (37,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 37 3 64
    3368556431062525332849780343136710473502492035761048108277702722 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap41 : WheelWeightedCover.commonBound
    case_0_3_3_weights (41,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 41 3 64
    3534132338990751505319217919459778379248921509044602089428690018107134019 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap43 : WheelWeightedCover.commonBound
    case_0_3_3_weights (43,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 43 3 64
    7466723309587506854057991476941792842740854838541199014699054911794031890625 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap47 : WheelWeightedCover.commonBound
    case_0_3_3_weights (47,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 47 3 64
    244819684909538322091798462682159968102630737281067349541488658270659042008594133058 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap53 : WheelWeightedCover.commonBound
    case_0_3_3_weights (53,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 53 3 64
    4137745111173459976189151031632020340430430694650087559666493048789275968645553801872814144 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap59 : WheelWeightedCover.commonBound
    case_0_3_3_weights (59,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 59 3 64
    284342594225929295279598749501451890077697918024112963180415846133007644308831381578298866505072783424 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap61 : WheelWeightedCover.commonBound
    case_0_3_3_weights (61,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 61 3 64
    284342594225929295279598749501451890077697510110580245870101038868485422695270659358230353350834524354 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap67 : WheelWeightedCover.commonBound
    case_0_3_3_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 67 2 64
    5122280345405571260231325479426530361543183372291205061752112438180488547672838056539958131280571484451184338392059969 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap71 : WheelWeightedCover.commonBound
    case_0_3_3_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 71 2 64
    2707695582286650954346974985610243670611173261788050563375177849833504721674907886088037785039134357957124322399511167300276289 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap73 : WheelWeightedCover.commonBound
    case_0_3_3_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 73 2 64
    175999551464837579677997861494552975135388490472776586511530151638247336459526509326086438080168807528429869121171163880131661952 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_checked : WheelWeightedCover.valid
    case_0_3_3_weights case_0_3_3_fixed case_0_3_3_bounds := by
  have caps : case_0_3_3_bounds.all (WheelWeightedCover.commonBound case_0_3_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_3 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_3_weights case_0_3_3_fixed case_0_3_3_bounds a case_0_3_3_checked
  intro z membership
  simp only [case_0_3_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_3

private def case_0_3_4_weights : WheelWeightedCover.Points := [(1,1),(2,1),(5,2),(7,2),(10,2),(14,2),(16,2),(17,3),(19,3),(20,3),(22,2),(26,3),(29,4),(31,3),(34,4),(35,4),(37,2),(40,4),(41,4),(44,4),(47,5),(49,5),(50,5),(52,4),(55,5),(56,4),(59,4),(61,5),(62,4),(64,4),(65,4),(70,3),(71,3),(76,3),(77,3),(79,3),(80,2),(82,2),(85,3),(86,2),(89,3),(91,2),(92,2),(94,2)]
private def case_0_3_4_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,4)]
private def case_0_3_4_bounds : List (Nat × Nat) := [(11,15),(13,13),(17,11),(19,9),(23,9),(29,8),(31,8),(37,7),(41,8),(43,7),(47,7),(53,6),(59,6),(61,5),(67,5),(71,5),(73,5)]
private theorem case_0_3_4_small : WheelWeightedCover.mass case_0_3_4_weights < 256 := by decide
private theorem case_0_3_4_cap11 : WheelWeightedCover.commonBound
    case_0_3_4_weights (11,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 11 15 256
    10937260041787024907701262 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap13 : WheelWeightedCover.commonBound
    case_0_3_4_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 13 13 256
    558633793061355499557382196237 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap17 : WheelWeightedCover.commonBound
    case_0_3_4_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 17 11 256
    2388680006710172845824077370177800833802 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap19 : WheelWeightedCover.commonBound
    case_0_3_4_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 19 9 256
    179105590156855410889531463623623320504174342 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap23 : WheelWeightedCover.commonBound
    case_0_3_4_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 23 9 256
    384629272045051481732177517192363499942044982145583362 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap29 : WheelWeightedCover.commonBound
    case_0_3_4_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 29 8 256
    54660370397748491622459560157956852713435347301987906726751598216452 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap31 : WheelWeightedCover.commonBound
    case_0_3_4_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 31 8 256
    12409448088493577481671369836856535729139023858537027402502350261224538887 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap37 : WheelWeightedCover.commonBound
    case_0_3_4_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 37 7 256
    7823884351106214082796349716533429349641679552386734628982794523245338691082440147202 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap41 : WheelWeightedCover.commonBound
    case_0_3_4_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 41 8 256
    8560733576263732282419442945084898676016353495602036287290669191724980153494667676305380085924102 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap43 : WheelWeightedCover.commonBound
    case_0_3_4_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 43 7 256
    422147950519174461964009730619340314471177089893439825256341184996381508348338098840340803823530476802 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap47 : WheelWeightedCover.commonBound
    case_0_3_4_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 47 7 256
    4752129554479378788753692118922784758278171843831180473886984677636474232896876559129669100629836458925359367 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap53 : WheelWeightedCover.commonBound
    case_0_3_4_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 53 6 256
    676934273725942501724862257555981645373412948210769882360135858303416064663433346745231456566672856552189691232198090755014912 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap59 : WheelWeightedCover.commonBound
    case_0_3_4_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 59 6 256
    2921550966693260408004279213899692982438499530971745948830218254008463788075893977318630570091274840246207300505483351952924403644629252 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap61 : WheelWeightedCover.commonBound
    case_0_3_4_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 61 5 256
    48777324020238345308597864719797437427014828417639705203916390986349554649836924314527743404158384533344085275780940209723808569131109854545157 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap67 : WheelWeightedCover.commonBound
    case_0_3_4_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 67 5 256
    13783227374324528714126055495966787077948548786525124540505599247773740271660458282107066352154044306664306404448993586910008673462072224191976567622451921152 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap71 : WheelWeightedCover.commonBound
    case_0_3_4_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 71 5 256
    11321887274478407284098988271678932728246730448327269833915144025277378086424220296530040633815083368976348541589237188007205218505570274906303491098607925476056799183107 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_cap73 : WheelWeightedCover.commonBound
    case_0_3_4_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_4_weights 73 5 256
    2909725029537422165805612906470669440952442227728153518826841582613916734803594538698675365570257016840824060565215821031170794898251496366029316696070580170287205014634752 (by decide) case_0_3_4_small (by decide) (by decide)
private theorem case_0_3_4_checked : WheelWeightedCover.valid
    case_0_3_4_weights case_0_3_4_fixed case_0_3_4_bounds := by
  have caps : case_0_3_4_bounds.all (WheelWeightedCover.commonBound case_0_3_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_4 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_4_weights case_0_3_4_fixed case_0_3_4_bounds a case_0_3_4_checked
  intro z membership
  simp only [case_0_3_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_4

private def case_0_3_5_weights : WheelWeightedCover.Points := [(1,2),(2,2),(4,2),(7,1),(10,2),(11,1),(14,3),(16,4),(17,3),(20,3),(22,2),(25,3),(29,4),(31,5),(32,4),(34,4),(35,4),(37,4),(41,5),(44,5),(46,5),(49,5),(50,5),(52,5),(55,4),(56,5),(59,3),(62,4),(64,4),(65,5),(67,3),(70,3),(71,3),(74,3),(76,3),(77,3),(79,3),(80,4),(85,1),(86,2),(91,2),(92,2),(94,2),(95,3)]
private def case_0_3_5_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,5)]
private def case_0_3_5_bounds : List (Nat × Nat) := [(11,15),(13,14),(17,13),(19,11),(23,10),(29,8),(31,9),(37,7),(41,7),(43,8),(47,7),(53,7),(59,6),(61,7),(67,5),(71,5),(73,5)]
private theorem case_0_3_5_small : WheelWeightedCover.mass case_0_3_5_weights < 256 := by decide
private theorem case_0_3_5_cap11 : WheelWeightedCover.commonBound
    case_0_3_5_weights (11,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 11 15 256
    16991333727301148106165775 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap13 : WheelWeightedCover.commonBound
    case_0_3_5_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 13 14 256
    796318271067254166415899232780 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap17 : WheelWeightedCover.commonBound
    case_0_3_5_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 17 13 256
    4095419037034579277583116427383961619720 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap19 : WheelWeightedCover.commonBound
    case_0_3_5_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 19 11 256
    246182730899449677580435969553552142370146310 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap23 : WheelWeightedCover.commonBound
    case_0_3_5_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 23 10 256
    386121453820737081388164078447120614543886755643917575 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap29 : WheelWeightedCover.commonBound
    case_0_3_5_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 29 8 256
    54553417409807254026496176678372063195585204553368125836538627425540 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap31 : WheelWeightedCover.commonBound
    case_0_3_5_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 31 9 256
    3575185487490406685488437511803016950625475918429590585898416895085316105 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap37 : WheelWeightedCover.commonBound
    case_0_3_5_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 37 7 256
    7823884815184497297380716668713945928899248738428729110859874233498957853762840232455 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap41 : WheelWeightedCover.commonBound
    case_0_3_5_weights (41,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 41 7 256
    33473085927721194061225527947120299273777476222363852444968961973650985120794589865696177553925 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap43 : WheelWeightedCover.commonBound
    case_0_3_5_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 43 8 256
    142718109793111545847067059258620730991212080863479991334821366913791333040157604419681335687023560450 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap47 : WheelWeightedCover.commonBound
    case_0_3_5_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 47 7 256
    3010895809080036000283118553523158727181693750172614803158024339206776166604363506863855272491654047017747285250 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap53 : WheelWeightedCover.commonBound
    case_0_3_5_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 53 7 256
    846164601735479578766709612201156082792632138641885765661715894865000784984404261781076542798243215230055540900634704124183040 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap59 : WheelWeightedCover.commonBound
    case_0_3_5_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 59 6 256
    3645550477391317912146931802704981933772857259177792823268112457561500605513973469851401061476225418834419313358688205246721600780370435 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap61 : WheelWeightedCover.commonBound
    case_0_3_5_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 61 7 256
    36582994469566011352821004683570470350473318257212389850427736607128875992365750709907358615649419518514260733418401414908935641621095946257920 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap67 : WheelWeightedCover.commonBound
    case_0_3_5_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 67 5 256
    17215626200393983232882985167005083455587977338271495081081507476951437466361665610719618606767017723084063860046840435139496169490806886302938640242587075075 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap71 : WheelWeightedCover.commonBound
    case_0_3_5_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 71 5 256
    11321887949318908864404515147778465810815047575159477007754385360931289886429035094447922388999798836733710247511173213656010220918906538665465608834147253241809865933315 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_cap73 : WheelWeightedCover.commonBound
    case_0_3_5_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_5_weights 73 5 256
    2909725030212262667385918433346768974035010544854985726000680823949570646603599353496593247325441732308581422271118926038956353837628700962584465894153306103615593065350400 (by decide) case_0_3_5_small (by decide) (by decide)
private theorem case_0_3_5_checked : WheelWeightedCover.valid
    case_0_3_5_weights case_0_3_5_fixed case_0_3_5_bounds := by
  have caps : case_0_3_5_bounds.all (WheelWeightedCover.commonBound case_0_3_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_5 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_5_weights case_0_3_5_fixed case_0_3_5_bounds a case_0_3_5_checked
  intro z membership
  simp only [case_0_3_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_5

private def case_0_3_6_weights : WheelWeightedCover.Points := [(1,2),(2,1),(4,1),(5,2),(7,2),(11,3),(14,1),(16,2),(17,3),(19,3),(22,2),(25,3),(26,2),(29,4),(31,4),(32,3),(35,4),(37,3),(40,4),(44,3),(46,4),(47,4),(49,4),(50,4),(52,3),(56,4),(59,3),(61,4),(64,3),(65,4),(67,4),(70,2),(71,3),(74,2),(77,3),(79,3),(80,2),(82,1),(85,3),(89,2),(91,2),(92,1),(94,1),(95,2)]
private def case_0_3_6_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,6)]
private def case_0_3_6_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,10),(19,8),(23,8),(29,7),(31,7),(37,7),(41,6),(43,6),(47,6),(53,6),(59,5),(61,5),(67,4),(71,4),(73,4)]
private theorem case_0_3_6_small : WheelWeightedCover.mass case_0_3_6_weights < 128 := by decide
private theorem case_0_3_6_cap11 : WheelWeightedCover.commonBound
    case_0_3_6_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 11 12 128
    8329504391405842400779 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap13 : WheelWeightedCover.commonBound
    case_0_3_6_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 13 12 128
    175903540095901595758347659 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap17 : WheelWeightedCover.commonBound
    case_0_3_6_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 17 10 128
    52210108971806026842008006976177286 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap19 : WheelWeightedCover.commonBound
    case_0_3_6_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 19 8 128
    683924233274862895783366755836441526917 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap23 : WheelWeightedCover.commonBound
    case_0_3_6_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 23 8 128
    92595558140589352098917622198854527300613047301 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap29 : WheelWeightedCover.commonBound
    case_0_3_6_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 29 7 128
    5504868037253256271929986970795216235881576927920004383364 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap31 : WheelWeightedCover.commonBound
    case_0_3_6_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 31 7 128
    8304958695484400693057677795732193982691624184134774096312500996 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap37 : WheelWeightedCover.commonBound
    case_0_3_6_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 37 7 128
    227488543065535952145544325412011922152433660708799924671201549976088887557 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap41 : WheelWeightedCover.commonBound
    case_0_3_6_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 41 6 128
    7801388284589402171114114203563179208302749155525415920811979095462651873491878428929 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap43 : WheelWeightedCover.commonBound
    case_0_3_6_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 43 6 128
    95493847248002280791491814509906609829022446008597913302982461932340846672617339317404288 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap47 : WheelWeightedCover.commonBound
    case_0_3_6_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 47 6 128
    34245149639321943195099799431010061037623704420356932701021121190897061452845101710342568292729349 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap53 : WheelWeightedCover.commonBound
    case_0_3_6_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 53 6 128
    112739289643848383721124551824542266023727312141765014756099135407154000444970998120260638609165857825511981312 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap59 : WheelWeightedCover.commonBound
    case_0_3_6_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 59 5 128
    40347654457847236357222120783607706309651018590437960965484609918668541132237226196441920119330168892267144360184856835 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap61 : WheelWeightedCover.commonBound
    case_0_3_6_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 61 5 128
    63461413351518323346620226793266803431233159215575057822396335518868431081719117317317124780555764548807885388574264381161732 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap67 : WheelWeightedCover.commonBound
    case_0_3_6_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 67 4 128
    374321944398635857106660709174876047490460419275618571892091315220204545401751273733126003456505661159613278335004346465065302335044993284 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap71 : WheelWeightedCover.commonBound
    case_0_3_6_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 71 4 128
    6393347128586611370190473900905154743125945958899068728756951046995789404627261917762864768628073969369328332346552519808514056997184855028199866627 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap73 : WheelWeightedCover.commonBound
    case_0_3_6_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 73 4 128
    1233914825089639812625136610211254836824366713225048364784991214083045963056380219998989149390842132149785662441559966216550021532218582989336322523648 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_checked : WheelWeightedCover.valid
    case_0_3_6_weights case_0_3_6_fixed case_0_3_6_bounds := by
  have caps : case_0_3_6_bounds.all (WheelWeightedCover.commonBound case_0_3_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_6 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_6_weights case_0_3_6_fixed case_0_3_6_bounds a case_0_3_6_checked
  intro z membership
  simp only [case_0_3_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_6

end WheelWeighted73
