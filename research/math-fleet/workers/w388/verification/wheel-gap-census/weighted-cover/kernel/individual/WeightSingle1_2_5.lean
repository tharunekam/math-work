prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_5_weights : WheelWeightedCover.Points := [(3,3),(6,2),(8,2),(9,3),(11,3),(14,3),(15,4),(18,2),(20,3),(21,4),(23,4),(24,3),(29,5),(30,4),(35,4),(36,4),(38,5),(39,6),(41,5),(44,5),(45,6),(48,5),(50,5),(51,6),(53,6),(56,5),(59,5),(60,4),(63,4),(65,5),(66,4),(69,4),(71,5),(74,3),(78,3),(80,3),(81,3),(83,4),(84,2),(86,2),(90,2),(93,3),(95,3)]
private def case_1_2_5_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,5)]
private def case_1_2_5_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,11),(29,9),(31,9),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_2_5_small : WheelWeightedCover.mass case_1_2_5_weights < 256 := by decide
private theorem case_1_2_5_cap11 : WheelWeightedCover.commonBound
    case_1_2_5_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 11 18 256
    10946778850525696661983756 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap13 : WheelWeightedCover.commonBound
    case_1_2_5_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 13 16 256
    1034618130296752348750020545806 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap17 : WheelWeightedCover.commonBound
    case_1_2_5_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 17 13 256
    2397994947185553059724523547674949585926 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap19 : WheelWeightedCover.commonBound
    case_1_2_5_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 19 12 256
    156977713722824984337597066021497750267103496 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap23 : WheelWeightedCover.commonBound
    case_1_2_5_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 23 11 256
    578811675648477261419979524955765181945593821850633736 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap29 : WheelWeightedCover.commonBound
    case_1_2_5_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 29 9 256
    54447284029341323685702015246843105137215131102578612215371067033861 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap31 : WheelWeightedCover.commonBound
    case_1_2_5_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 31 9 256
    7129692695869388621477606100120992930845534289658471810319063149975897091 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap37 : WheelWeightedCover.commonBound
    case_1_2_5_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 37 9 256
    1997101564423026255264165631160959909362662736233828518628902822791117805138057827321091 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap41 : WheelWeightedCover.commonBound
    case_1_2_5_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 41 9 256
    6483217748813740774008697706759018445423953336545078346149302443172549849797294977352511059526661 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap43 : WheelWeightedCover.commonBound
    case_1_2_5_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 43 8 256
    3836283039834661012316336391850831136932755986525714929082027325161150776476407723026634815410930946 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap47 : WheelWeightedCover.commonBound
    case_1_2_5_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 47 8 256
    1817817900713832599825220067588133707373794170516814454512148666520915563142889511359702928517982596387609511936 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap53 : WheelWeightedCover.commonBound
    case_1_2_5_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 53 8 256
    3979247259141971255758059160913390208636323338701202004387227336970565665391246602548655514502501988035600854220725676933126 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap59 : WheelWeightedCover.commonBound
    case_1_2_5_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 59 7 256
    3634193881419797523832154096172110074384670271112012726835127571594431395578800744502687491190522390335367481612348071390758089147810821 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap61 : WheelWeightedCover.commonBound
    case_1_2_5_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 61 7 256
    12547965856271522030215358263899217098575654952518480092337366504995414680376669340706026120306593317714141201357971508814744470231247273939173376 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap67 : WheelWeightedCover.commonBound
    case_1_2_5_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 67 6 256
    3531938605634210151677123913493547622609734103005920155544550495161701863377139238132451772621834937039737637095496415889431526511501036064713917093860042080256 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap71 : WheelWeightedCover.commonBound
    case_1_2_5_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 71 6 256
    58968166419775189262984442005065614914124516678740984699298378985888372699079189190984968213352690783789306288505964575288915812946076245346743505256911307936320454661 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_cap73 : WheelWeightedCover.commonBound
    case_1_2_5_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_5_weights 73 6 256
    4830730871937992706058452848106989245988573286649722489306243362693384816234649609859433193195616575143863309345647396131079850286929846252137134805277472671075894860710656 (by decide) case_1_2_5_small (by decide) (by decide)
private theorem case_1_2_5_checked : WheelWeightedCover.valid
    case_1_2_5_weights case_1_2_5_fixed case_1_2_5_bounds := by
  have caps : case_1_2_5_bounds.all (WheelWeightedCover.commonBound case_1_2_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_5_weights case_1_2_5_fixed case_1_2_5_bounds a case_1_2_5_checked
  intro z membership
  simp only [case_1_2_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_2_5

end WheelWeighted73
