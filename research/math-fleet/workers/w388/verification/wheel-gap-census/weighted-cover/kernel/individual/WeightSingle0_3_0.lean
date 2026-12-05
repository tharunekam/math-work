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

end WheelWeighted73
