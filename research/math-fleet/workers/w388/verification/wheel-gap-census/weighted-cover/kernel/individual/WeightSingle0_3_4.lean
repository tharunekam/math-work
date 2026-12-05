prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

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

end WheelWeighted73
