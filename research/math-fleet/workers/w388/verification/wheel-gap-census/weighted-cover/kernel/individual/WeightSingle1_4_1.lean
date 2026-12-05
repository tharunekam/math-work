prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_4_1_weights : WheelWeightedCover.Points := [(2,3),(3,5),(5,5),(6,3),(11,6),(12,3),(17,9),(18,6),(20,4),(21,7),(23,9),(26,6),(27,9),(30,5),(32,9),(33,10),(35,11),(38,8),(41,11),(42,8),(45,11),(47,11),(48,11),(51,10),(53,11),(56,10),(60,8),(62,8),(63,11),(65,11),(66,9),(68,7),(72,6),(75,8),(77,8),(80,7),(81,10),(83,8),(86,4),(87,7),(90,2),(93,5),(95,6)]
private def case_1_4_1_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,1)]
private def case_1_4_1_bounds : List (Nat × Nat) := [(11,35),(13,31),(17,26),(19,25),(23,24),(29,19),(31,20),(37,17),(41,16),(43,18),(47,17),(53,16),(59,14),(61,14),(67,11),(71,11),(73,11)]
private theorem case_1_4_1_small : WheelWeightedCover.mass case_1_4_1_weights < 512 := by decide
private theorem case_1_4_1_cap11 : WheelWeightedCover.commonBound
    case_1_4_1_weights (11,35) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 11 35 512
    42174713924141759647652266529 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap13 : WheelWeightedCover.commonBound
    case_1_4_1_weights (13,31) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 13 31 512
    10070881212273704029274484083538449 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap17 : WheelWeightedCover.commonBound
    case_1_4_1_weights (17,26) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 17 26 512
    224141787582258919965973634616561519090215450 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap19 : WheelWeightedCover.commonBound
    case_1_4_1_weights (19,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 19 25 512
    140464254975025366917721640954567208738065838774286 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap23 : WheelWeightedCover.commonBound
    case_1_4_1_weights (23,24) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 23 24 512
    7238302918070327591669935783970614105619515376014343859085321 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap29 : WheelWeightedCover.commonBound
    case_1_4_1_weights (29,19) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 29 19 512
    29216749137609183038593648609988707405618516655620271747909517480910463437319 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap31 : WheelWeightedCover.commonBound
    case_1_4_1_weights (31,20) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 31 20 512
    9515345326556397977309915764983451489162570521551469134666159517286945281738024973 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap37 : WheelWeightedCover.commonBound
    case_1_4_1_weights (37,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 37 17 512
    1134745663610671887306639713485569956689767167819459541150571162459453845654640814092597567692800 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap41 : WheelWeightedCover.commonBound
    case_1_4_1_weights (41,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 41 16 512
    23517606480468084601446766202263000459135931892914333385360712280584732457304310637816616206664962813182353419 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap43 : WheelWeightedCover.commonBound
    case_1_4_1_weights (43,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 43 18 512
    4938496554877538429152857495678915333488610574607557829141084166659228388905954524449155846724341047311211402104324 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap47 : WheelWeightedCover.commonBound
    case_1_4_1_weights (47,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 47 17 512
    212446862605336736855076682096415539326055568941247916065333456333598690874859027543141137600045676820295510716613350140944907 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap53 : WheelWeightedCover.commonBound
    case_1_4_1_weights (53,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 53 16 512
    14885657195809772870556478653010990565786856907004745729570589087804707191260332709423366272236279159568833031974471085829245636063804522507 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap59 : WheelWeightedCover.commonBound
    case_1_4_1_weights (59,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 59 14 512
    523742501555801841543795479414982611795225458938153668252294553776755896218004628140238520786164327290335601081667919811023945918003170380299580664975360 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap61 : WheelWeightedCover.commonBound
    case_1_4_1_weights (61,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 61 14 512
    28793048285600199351543248290734079376181044168927491910782989332763000444998658057277569142401597626070470989812047884807946083778667411866520808776590765434867712 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap67 : WheelWeightedCover.commonBound
    case_1_4_1_weights (67,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 67 11 512
    584918597016273207318057698290743500572110538094169011112510488057606042906059597299291569944758603047153914498178377924109447460516247362273424234012566090510413941541111677586944 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap71 : WheelWeightedCover.commonBound
    case_1_4_1_weights (71,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 71 11 512
    118975495309552846379675076325451263265329430481393244965686599467378455014873808433169699798981304748434256915411542907526513168500633551817907757682300536113720695720791864446475308032 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap73 : WheelWeightedCover.commonBound
    case_1_4_1_weights (73,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 73 11 512
    7007908788786667351142392432735322551361450250399117483851032952458973256299906920687955886616652169858975892253475266544629393358927312585547545774887592091377793560324105733285452119102769070080 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_checked : WheelWeightedCover.valid
    case_1_4_1_weights case_1_4_1_fixed case_1_4_1_bounds := by
  have caps : case_1_4_1_bounds.all (WheelWeightedCover.commonBound case_1_4_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_1 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_1_weights case_1_4_1_fixed case_1_4_1_bounds a case_1_4_1_checked
  intro z membership
  simp only [case_1_4_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_1

end WheelWeighted73
