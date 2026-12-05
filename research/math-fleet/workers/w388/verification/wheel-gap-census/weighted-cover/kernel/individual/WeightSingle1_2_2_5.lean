prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_2_5_weights : WheelWeightedCover.Points := [(3,3),(6,3),(8,3),(11,2),(14,3),(15,4),(18,4),(20,5),(21,4),(24,4),(26,4),(29,4),(33,5),(35,5),(36,5),(39,5),(41,4),(45,5),(48,6),(50,5),(53,4),(54,6),(56,5),(59,4),(63,4),(66,4),(68,4),(69,4),(74,3),(75,3),(78,4),(80,3),(81,3),(83,3),(84,4),(89,2),(90,4),(95,2)]
private def case_1_2_2_5_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,5)]
private def case_1_2_2_5_bounds : List (Nat × Nat) := [(13,17),(17,14),(19,12),(23,11),(29,9),(31,9),(37,8),(41,9),(43,9),(47,8),(53,8),(59,7),(61,8),(67,6),(71,6),(73,6)]
private theorem case_1_2_2_5_small : WheelWeightedCover.mass case_1_2_2_5_weights < 256 := by decide
private theorem case_1_2_2_5_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (13,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 13 17 256
    322183632873847294027208133389 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (17,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 17 14 256
    4778621437239411642792816722599654001924 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 19 12 256
    268309594472030498318132890665216884930775554 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 23 11 256
    865037973787082934744119145155603592405950460120663044 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 29 9 256
    529866980190491068942931642539392350701726936235872629271816176644 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 31 9 256
    27822877238647301220358353490707849681307705779172470138532252613018624 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 37 8 256
    2496329675188913743453810605045593577039293025832153696435133863581255441017966457848579 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 41 9 256
    6474711214390605300184772526070751639874758254677021154221081913137693817659057961391885729923844 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 43 9 256
    4380951227332757119235926151412221224951921983160472510347525960361794104449397581446815982282932224 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 47 8 256
    11742856539688050734935459550902631625410144995814109985019499855296705175730566821643864263865048000664438784 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 53 8 256
    12911485802483464028350894085611125719859865128640070566467977446614028739039003071616942145065193493915395400579724346884 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 59 7 256
    3634260338842562146339980128495356685645813581094651078095013081249097000006381653063154318376906265792686540418001049850797877100544004 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (61,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 61 8 256
    48777324732947717457899603055498352022678531624953755325830774293438849139925882534491859864508961324598290288981266215504355111643783910129664 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 67 6 256
    3514776611483871128201137622921531382107899671036815339044643442987400993882921984924050647358481230039699329332292779164271406213470990113365534926740406928384 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 71 6 256
    59198510788893806767445318100672846613282404669363610861808321171299046608908699875728049888080084759282856028334103283586189258029796937691568027869043348648119762944 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_5_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_5_weights 73 6 256
    59198510788893806767445318100672846613282404669363610861808321171299046608908699875728049888080084759282856015780091374732555751021528844828191874564874210307901424384 (by decide) case_1_2_2_5_small (by decide) (by decide)
private theorem case_1_2_2_5_checked : WheelWeightedCover.valid
    case_1_2_2_5_weights case_1_2_2_5_fixed case_1_2_2_5_bounds := by
  have caps : case_1_2_2_5_bounds.all (WheelWeightedCover.commonBound case_1_2_2_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_5_weights case_1_2_2_5_fixed case_1_2_2_5_bounds a case_1_2_2_5_checked
  intro z membership
  simp only [case_1_2_2_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_5

end WheelWeighted73
