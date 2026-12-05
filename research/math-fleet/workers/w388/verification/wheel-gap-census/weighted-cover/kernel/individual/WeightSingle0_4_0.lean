prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_4_0_weights : WheelWeightedCover.Points := [(1,2),(2,1),(5,2),(8,2),(10,1),(11,3),(13,3),(16,2),(17,2),(20,2),(22,2),(23,3),(25,3),(26,2),(31,3),(32,2),(37,2),(38,3),(40,3),(41,4),(43,3),(46,3),(47,4),(50,3),(52,3),(53,4),(55,4),(58,3),(61,3),(62,2),(65,2),(67,3),(68,2),(71,3),(73,3),(76,2),(80,1),(82,1),(83,2),(85,3),(86,1),(88,1),(92,1),(95,2)]
private def case_0_4_0_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,0)]
private def case_0_4_0_bounds : List (Nat × Nat) := [(11,12),(13,10),(17,8),(19,7),(23,7),(29,6),(31,6),(37,6),(41,6),(43,5),(47,6),(53,5),(59,5),(61,4),(67,4),(71,4),(73,4)]
private theorem case_0_4_0_small : WheelWeightedCover.mass case_0_4_0_weights < 128 := by decide
private theorem case_0_4_0_cap11 : WheelWeightedCover.commonBound
    case_0_4_0_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 11 12 128
    11899020292530437768202 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap13 : WheelWeightedCover.commonBound
    case_0_4_0_weights (13,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 13 10 128
    117576346940842860454495498 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap17 : WheelWeightedCover.commonBound
    case_0_4_0_weights (17,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 17 8 128
    41702553030302687999174930029691655 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap19 : WheelWeightedCover.commonBound
    case_0_4_0_weights (19,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 19 7 128
    174160185402243479503193682695273120647 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap23 : WheelWeightedCover.commonBound
    case_0_4_0_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 23 7 128
    91886072212234574225782335055823880005085152007 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap29 : WheelWeightedCover.commonBound
    case_0_4_0_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 29 6 128
    102824562150695100462313898697759744553696991634827383996803 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap31 : WheelWeightedCover.commonBound
    case_0_4_0_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 31 6 128
    6582020601733481283999460526968432495337426913682574181503386117 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap37 : WheelWeightedCover.commonBound
    case_0_4_0_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 37 6 128
    21712341922273323395705318317072021156658131179847805309038988063789480460930 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap41 : WheelWeightedCover.commonBound
    case_0_4_0_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 41 6 128
    5843541343482343901118772201949228814566238501750240108575661933649710918515451560453 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap43 : WheelWeightedCover.commonBound
    case_0_4_0_weights (43,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 43 5 128
    96490436743552766022694364090379138977269939489958933599675976301848316831725453288964356 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap47 : WheelWeightedCover.commonBound
    case_0_4_0_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 47 6 128
    25698606249388459423827287074770061107580819520574254968479732842848176220191068839509703329333764 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap53 : WheelWeightedCover.commonBound
    case_0_4_0_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 53 5 128
    112736924473392098459513849600589360496463549138768434457359225711285649115580808950717668423074508107547754756 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap59 : WheelWeightedCover.commonBound
    case_0_4_0_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 59 5 128
    495792291828088018132326813158229156261323353610889895747269828887080009159498637284600356319280496068050829358419943686400 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap61 : WheelWeightedCover.commonBound
    case_0_4_0_weights (61,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 61 4 128
    495792291828088018132326813158229156261323353596416764565475131983830952581521070055187559955408101081412102943555431973379 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap67 : WheelWeightedCover.commonBound
    case_0_4_0_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 67 4 128
    186070803184857206934299801758506504753680245319760000047476708550401221887513116990297707248277362188357482598687571758553449140018233859 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap71 : WheelWeightedCover.commonBound
    case_0_4_0_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 71 4 128
    394791628713304155525094474591027380180765944573911104951661010632456245886729356073052490521128586141269714094386287984464739937214042879361283 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_cap73 : WheelWeightedCover.commonBound
    case_0_4_0_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_0_weights 73 4 128
    1227521872752681914559101661404824273108620948032093869967339214697060806107998844810582357674704579311925303035220200492190449680843760632943737848067 (by decide) case_0_4_0_small (by decide) (by decide)
private theorem case_0_4_0_checked : WheelWeightedCover.valid
    case_0_4_0_weights case_0_4_0_fixed case_0_4_0_bounds := by
  have caps : case_0_4_0_bounds.all (WheelWeightedCover.commonBound case_0_4_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_0 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_0_weights case_0_4_0_fixed case_0_4_0_bounds a case_0_4_0_checked
  intro z membership
  simp only [case_0_4_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_0

end WheelWeighted73
