prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_2_0_weights : WheelWeightedCover.Points := [(3,1),(5,1),(6,1),(8,1),(14,1),(15,1),(18,1),(20,1),(21,1),(24,1),(26,1),(29,1),(35,1),(36,1),(38,1),(39,1),(41,1),(45,1),(48,1),(50,1),(53,1),(54,1),(56,1),(59,1),(60,1),(63,1),(68,1),(69,1),(71,1),(74,1),(75,1),(78,1),(80,1),(81,1),(83,1),(84,1),(89,1),(90,1),(95,1)]
private def case_1_2_2_0_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,0)]
private def case_1_2_2_0_bounds : List (Nat × Nat) := [(13,4),(17,4),(19,3),(23,3),(29,2),(31,2),(37,2),(41,2),(43,2),(47,2),(53,2),(59,2),(61,2),(67,2),(71,2),(73,2)]
private theorem case_1_2_2_0_small : WheelWeightedCover.mass case_1_2_2_0_weights < 64 := by decide
private theorem case_1_2_2_0_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (13,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 13 4 64
    9742241610622559076483 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (17,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 17 4 64
    160971207208010880523655192769 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (19,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 19 3 64
    983857856322404737764364366131330 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (23,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 23 3 64
    11061836035112780237125916761378664489025 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (29,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 29 2 64
    6031593704932265854762944757278217578325903679553 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (31,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 31 2 64
    48644713290682053507486868256908946862315595767222336 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (37,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 37 2 64
    106983513609791932012115708020555227111503952147808036792821878913 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (41,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 41 2 64
    1822499241669959008433861084170635554521866944868777554623952522477572161 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (43,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 43 2 64
    227951747908682063537933862986230209262708860191621004414218289447992561664 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (47,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 47 2 64
    1897608108532972585496996557645210856910349878412430932900821781814012857146671232 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (53,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 53 2 64
    2037533301468040813086624391346714513910031905388949318692906196543303560210629967751938113 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (59,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 59 2 64
    140018756177484011250147095214334062923562971278717031743998489681235541537991455045070595110413271105 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (61,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 61 2 64
    2385238700648430549559264981261265632762490407011402887967190512964743540938822364468839698374007313473474560 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 67 2 64
    615658732057364386122409560829725226970003688591429589878571319542765132722276615320834448600849766790771081744448 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 71 2 64
    42968637971981817663931859408252527149676029619648282942093601282714947749528858214149715704863587923948865471593190338854913 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_0_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_0_weights 73 2 64
    173334824520522910541314818368350983991926993240608184231097067389696546685601130298190254796511838774727238056169282260877709376 (by decide) case_1_2_2_0_small (by decide) (by decide)
private theorem case_1_2_2_0_checked : WheelWeightedCover.valid
    case_1_2_2_0_weights case_1_2_2_0_fixed case_1_2_2_0_bounds := by
  have caps : case_1_2_2_0_bounds.all (WheelWeightedCover.commonBound case_1_2_2_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_0 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_0_weights case_1_2_2_0_fixed case_1_2_2_0_bounds a case_1_2_2_0_checked
  intro z membership
  simp only [case_1_2_2_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_0

end WheelWeighted73
