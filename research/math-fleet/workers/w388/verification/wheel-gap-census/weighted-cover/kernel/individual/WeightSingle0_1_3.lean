prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_1_3_weights : WheelWeightedCover.Points := [(2,8),(4,7),(5,7),(7,7),(8,7),(13,8),(14,6),(19,10),(20,10),(22,11),(23,10),(25,11),(28,12),(29,12),(32,13),(34,14),(35,14),(37,14),(40,14),(43,14),(44,14),(47,14),(49,14),(50,14),(53,5),(55,13),(58,13),(62,11),(64,11),(65,10),(67,12),(68,10),(70,10),(74,8),(77,7),(79,7),(82,8),(83,6),(85,8),(88,2),(89,3),(92,4),(95,3)]
private def case_0_1_3_fixed : List (Nat × Nat) := [(3,0),(5,1),(7,3)]
private def case_0_1_3_bounds : List (Nat × Nat) := [(11,47),(13,37),(17,33),(19,34),(23,27),(29,25),(31,24),(37,22),(41,22),(43,21),(47,22),(53,21),(59,19),(61,17),(67,15),(71,14),(73,14)]
private theorem case_0_1_3_small : WheelWeightedCover.mass case_0_1_3_weights < 512 := by decide
private theorem case_0_1_3_cap11 : WheelWeightedCover.commonBound
    case_0_1_3_weights (11,47) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 11 47 512
    45866801868348934829012438575 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap13 : WheelWeightedCover.commonBound
    case_0_1_3_weights (13,37) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 13 37 512
    9430732524133984347094151084394514 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap17 : WheelWeightedCover.commonBound
    case_0_1_3_weights (17,33) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 17 33 512
    581258775060850512491902046378913516939910176 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap19 : WheelWeightedCover.commonBound
    case_0_1_3_weights (19,34) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 19 34 512
    82084271544401532559264985634457371329093848022029 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap23 : WheelWeightedCover.commonBound
    case_0_1_3_weights (23,27) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 23 27 512
    8456866756293193157158620928972826711487464406256751381065742 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap29 : WheelWeightedCover.commonBound
    case_0_1_3_weights (29,25) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 29 25 512
    86957504948952304065192008983251809209084529323882001069662408056780492637209 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap31 : WheelWeightedCover.commonBound
    case_0_1_3_weights (31,24) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 31 24 512
    7633101592803044343471172453924819775232094429390207153038531139465078256394836491 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap37 : WheelWeightedCover.commonBound
    case_0_1_3_weights (37,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 37 22 512
    936322065220102506751693996538889761427341423043991815409417978179166782138549304679695799812118 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap41 : WheelWeightedCover.commonBound
    case_0_1_3_weights (41,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 41 22 512
    32879659116898694214247052794733065215673819270584064012702317023578497774720588987306974844451344471849176072 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap43 : WheelWeightedCover.commonBound
    case_0_1_3_weights (43,21) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 43 21 512
    4925297782097188446289537819421045289495817974501175577797137233948380443233184817194725752729376169617290024197134 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap47 : WheelWeightedCover.commonBound
    case_0_1_3_weights (47,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 47 22 512
    332791867912551168402405820866445818800321448968761047523250429865214518921889727326172641880747107340694189721331456017934 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap53 : WheelWeightedCover.commonBound
    case_0_1_3_weights (53,21) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 53 21 512
    40782466849284567932763605821584653815153493494211254110445990897042522134339081531682350616002530033827128324460753101454955896464736261 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap59 : WheelWeightedCover.commonBound
    case_0_1_3_weights (59,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 59 19 512
    178484740493212738140221785430968436051418855879530390572925298637224466498144246633220930599309433837367164866801921186356693484141332776274637926135679156224 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap61 : WheelWeightedCover.commonBound
    case_0_1_3_weights (61,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 61 17 512
    178484740493212738140221785430968436051418855879530390572925196110236834687807984740426061627462411158045226533461043914545975450693085919559586904749776049664 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap67 : WheelWeightedCover.commonBound
    case_0_1_3_weights (67,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 67 15 512
    1269052300336896032702161894509297567928220187690819742795687574726753378270006653139148520858552983707570055401176348666960702867793575813068477281078777413105054061036402906124 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap71 : WheelWeightedCover.commonBound
    case_0_1_3_weights (71,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 71 14 512
    44555254518979215212389933043366861335867159905659657237739483974060232521788792224331933391046945796777540653665751456497098870384363771246125005163021624480703210802196041168105696634339328 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_cap73 : WheelWeightedCover.commonBound
    case_0_1_3_weights (73,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_3_weights 73 14 512
    44555254518979215212389933043366861335867159905659657237739483974060232521788792224331933391046945796777540653665751456497098554448690830568846521399605497036932328980829909262179329896353792 (by decide) case_0_1_3_small (by decide) (by decide)
private theorem case_0_1_3_checked : WheelWeightedCover.valid
    case_0_1_3_weights case_0_1_3_fixed case_0_1_3_bounds := by
  have caps : case_0_1_3_bounds.all (WheelWeightedCover.commonBound case_0_1_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_1_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_1_3 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_1_3_weights case_0_1_3_fixed case_0_1_3_bounds a case_0_1_3_checked
  intro z membership
  simp only [case_0_1_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_1_3

end WheelWeighted73
