prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_2_1_weights : WheelWeightedCover.Points := [(4,22),(5,6),(10,26),(11,18),(13,19),(14,18),(16,26),(19,20),(20,27),(23,15),(25,29),(26,36),(28,35),(31,30),(34,42),(35,18),(38,33),(40,42),(41,27),(44,40),(46,42),(49,42),(53,36),(55,33),(56,42),(58,42),(59,36),(61,34),(65,29),(68,33),(70,24),(73,24),(74,32),(76,36),(79,15),(80,23),(83,16),(86,22),(88,33),(89,16),(91,15),(94,24),(95,4)]
private def case_0_2_1_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,1)]
private def case_0_2_1_bounds : List (Nat × Nat) := [(11,127),(13,116),(17,104),(19,94),(23,83),(29,69),(31,71),(37,64),(41,61),(43,62),(47,60),(53,51),(59,42),(61,51),(67,42),(71,42),(73,42)]
private theorem case_0_2_1_small : WheelWeightedCover.mass case_0_2_1_weights < 2048 := by decide
private theorem case_0_2_1_cap11 : WheelWeightedCover.commonBound
    case_0_2_1_weights (11,127) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 11 127 2048
    118197667901082375185117674261944444 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap13 : WheelWeightedCover.commonBound
    case_0_2_1_weights (13,116) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 13 116 2048
    337746350534858317250055639684063703562339 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap17 : WheelWeightedCover.commonBound
    case_0_2_1_weights (17,104) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 17 104 2048
    2493019559527324118348757323680571173357893254375358539 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap19 : WheelWeightedCover.commonBound
    case_0_2_1_weights (19,94) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 19 94 2048
    26527234610629233000019065676136522561408810382258620934006877 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap23 : WheelWeightedCover.commonBound
    case_0_2_1_weights (23,83) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 23 83 2048
    339372743886718816761751369604017963381259448284646198411713693652470513721 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap29 : WheelWeightedCover.commonBound
    case_0_2_1_weights (29,69) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 29 69 2048
    29735131987107350578461257746821411055829117117993294554470978741040504581215868311097573517354 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap31 : WheelWeightedCover.commonBound
    case_0_2_1_weights (31,71) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 31 71 2048
    74382581585334812076082409952033987088712495010407040750636821001932375214294767814553440883641991198 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap37 : WheelWeightedCover.commonBound
    case_0_2_1_weights (37,64) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 37 64 2048
    3874794905902263942828245772113539807800631075502397384701099305778556104476845628329387569927164927918329858415315191840 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap41 : WheelWeightedCover.commonBound
    case_0_2_1_weights (41,61) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 41 61 2048
    119278896398453377086966093247498798990857395484449643525653784252850172418129077686735802099611215583931858336695802145756400647700507 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap43 : WheelWeightedCover.commonBound
    case_0_2_1_weights (43,62) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 43 62 2048
    157161838868670319658074541897542619228870552285656551695569096835613167406989571066261083466415969419119923122742645733289527601763794966 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap47 : WheelWeightedCover.commonBound
    case_0_2_1_weights (47,60) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 47 60 2048
    8798876701163744510081024430251961580234656953562496628836313660525233023119607147955504320027770342941130371066717098535616178424506449785407206640853016 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap53 : WheelWeightedCover.commonBound
    case_0_2_1_weights (53,51) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 53 51 2048
    75581751757124575183160996408727059178503489130595703104641297976219824559234744008168252583260704111314912376562182662226660052864514744138979738080130524392718372 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap59 : WheelWeightedCover.commonBound
    case_0_2_1_weights (59,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 59 42 2048
    47905637911006336907928810633088230022274869030866838724944339332235409546811781245673212092609519678047772727171898872844667385578667286113795181576667348722324898447564335647525178058343448612 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap61 : WheelWeightedCover.commonBound
    case_0_2_1_weights (61,51) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 61 51 2048
    84142811101923308606902003846900857930454262714636323479160620829251675291536505915711203865482622319723321971520062663644658574110568327146960172830789478975990854495232556860483197391309438451746 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap67 : WheelWeightedCover.commonBound
    case_0_2_1_weights (67,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 67 42 2048
    4998559863436509113622177448371901389704049820448391439504822939920930437464798117605759327469814818642923402629758713479241180729373637630888705065304683124702489838160671472003945427459853941195466587021321558886400 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap71 : WheelWeightedCover.commonBound
    case_0_2_1_weights (71,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 71 42 2048
    149041785720556865418921750663903788765576302300007375689114765718869571391335877778292055627825447083661923128716705180738434246380268879000184765754493943987726840841371174974464783615253302361766456945071996330258930825444460593152 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap73 : WheelWeightedCover.commonBound
    case_0_2_1_weights (73,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 73 42 2048
    149041785720556865418921750663903788765576302300007375689114765718869571391335877778292055627825447083661923128716705180738434246380268879000184765754493825069279546466356140194441997642978448457194894017785359346898809265355036360728 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_checked : WheelWeightedCover.valid
    case_0_2_1_weights case_0_2_1_fixed case_0_2_1_bounds := by
  have caps : case_0_2_1_bounds.all (WheelWeightedCover.commonBound case_0_2_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_1 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_1_weights case_0_2_1_fixed case_0_2_1_bounds a case_0_2_1_checked
  intro z membership
  simp only [case_0_2_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_1

end WheelWeighted73
