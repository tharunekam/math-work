prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_4_3_weights : WheelWeightedCover.Points := [(1,1),(2,3),(5,4),(7,1),(8,3),(11,4),(13,2),(16,2),(20,3),(22,2),(23,4),(25,2),(26,4),(28,2),(32,4),(35,5),(37,2),(40,4),(41,5),(43,2),(46,2),(47,6),(50,6),(53,6),(55,4),(56,6),(58,2),(61,4),(62,5),(65,6),(67,4),(68,5),(70,3),(71,5),(76,2),(77,4),(82,2),(83,4),(85,3),(86,4),(88,2),(91,2),(92,3),(95,4)]
private def case_0_4_3_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,3)]
private def case_0_4_3_bounds : List (Nat × Nat) := [(11,17),(13,14),(17,12),(19,11),(23,10),(29,9),(31,9),(37,8),(41,8),(43,8),(47,7),(53,7),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_0_4_3_small : WheelWeightedCover.mass case_0_4_3_weights < 256 := by decide
private theorem case_0_4_3_cap11 : WheelWeightedCover.commonBound
    case_0_4_3_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 11 17 256
    16986556166391186190307088 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap13 : WheelWeightedCover.commonBound
    case_0_4_3_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 13 14 256
    479715115593591228694682013198 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap17 : WheelWeightedCover.commonBound
    case_0_4_3_weights (17,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 17 12 256
    4094063927813556375274825267896688314888 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap19 : WheelWeightedCover.commonBound
    case_0_4_3_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 19 11 256
    178757824215609864382329620591071982057359878 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap23 : WheelWeightedCover.commonBound
    case_0_4_3_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 23 10 256
    863532672706006180972041845167207376531082116873193993 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap29 : WheelWeightedCover.commonBound
    case_0_4_3_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 29 9 256
    162710791328978848823234821591346652912578132074902216535269022302978 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap31 : WheelWeightedCover.commonBound
    case_0_4_3_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 31 9 256
    12381787079141351802608931092525370644794280079733663294554787813205148933 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap37 : WheelWeightedCover.commonBound
    case_0_4_3_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 37 8 256
    9751376606691452180473247866006051928576546519093986941112708116310283889604915691778 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap41 : WheelWeightedCover.commonBound
    case_0_4_3_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 41 8 256
    8543948400316028999738751492296162198559155112457723870390278107671831126298275858348578288502023 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap43 : WheelWeightedCover.commonBound
    case_0_4_3_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 43 8 256
    422703307148257779038555456323739335956578894191063220193427254020899084607437578239605532128199377158 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap47 : WheelWeightedCover.commonBound
    case_0_4_3_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 47 7 256
    1209517849793120048814255881776750951194493721255490395231914270842399161919268685006759892223499577274918962438 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap53 : WheelWeightedCover.commonBound
    case_0_4_3_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 53 7 256
    15493500193208425640545834750172333769210344648570352219918793713819012614127795915052766607013134000367453427459512795398 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap59 : WheelWeightedCover.commonBound
    case_0_4_3_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 59 7 256
    95272577660334564917599257509822258573826764188547304894276040622128530636275528582223121356860095178270843167305397707774456869815740465408 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap61 : WheelWeightedCover.commonBound
    case_0_4_3_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 61 6 256
    95272577660334564917599257509822258573826764188547302905013360025874734734183986499898299991836281369074387843977051059834355510304980534788 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap67 : WheelWeightedCover.commonBound
    case_0_4_3_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 67 6 256
    20594394006523064723286190481635280391340500775039378688556831738112261711874166016453152903210135412188912942675095026486845528337833175078447119807367284228 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap71 : WheelWeightedCover.commonBound
    case_0_4_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 71 6 256
    11322176104750828123938963244260286303267738376195656768951503347933190998887237927491528823961477325212804493950080631575632753179568943664061859160171279139654970048773 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_cap73 : WheelWeightedCover.commonBound
    case_0_4_3_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_3_weights 73 6 256
    4841994079876323758993128826909244466676926900509239405090495567662332118860837768597733737051364699778292324533302694078338980483554955320984252641616185004774654354850048 (by decide) case_0_4_3_small (by decide) (by decide)
private theorem case_0_4_3_checked : WheelWeightedCover.valid
    case_0_4_3_weights case_0_4_3_fixed case_0_4_3_bounds := by
  have caps : case_0_4_3_bounds.all (WheelWeightedCover.commonBound case_0_4_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_3 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_3_weights case_0_4_3_fixed case_0_4_3_bounds a case_0_4_3_checked
  intro z membership
  simp only [case_0_4_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_3

end WheelWeighted73
