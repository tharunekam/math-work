prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_0_3_weights : WheelWeightedCover.Points := [(2,1),(6,1),(8,2),(9,3),(11,2),(12,2),(14,2),(18,3),(21,4),(23,4),(26,2),(27,4),(29,2),(32,3),(33,4),(36,4),(39,5),(41,4),(42,5),(44,4),(47,5),(48,5),(51,5),(53,5),(54,5),(56,4),(57,3),(62,4),(63,5),(68,3),(69,4),(71,3),(72,4),(74,3),(77,3),(78,3),(81,3),(83,3),(84,2),(86,2),(89,2),(92,2),(93,3)]
private def case_1_0_3_fixed : List (Nat × Nat) := [(3,1),(5,0),(7,3)]
private def case_1_0_3_bounds : List (Nat × Nat) := [(11,16),(13,13),(17,11),(19,10),(23,10),(29,8),(31,9),(37,7),(41,8),(43,7),(47,7),(53,7),(59,6),(61,6),(67,5),(71,6),(73,5)]
private theorem case_1_0_3_small : WheelWeightedCover.mass case_1_0_3_weights < 256 := by decide
private theorem case_1_0_3_cap11 : WheelWeightedCover.commonBound
    case_1_0_3_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 11 16 256
    14578204743627352920493837 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap13 : WheelWeightedCover.commonBound
    case_1_0_3_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 13 13 256
    795081549527288849983704206602 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap17 : WheelWeightedCover.commonBound
    case_1_0_3_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 17 11 256
    2049706078552550557859591217101689981192 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap19 : WheelWeightedCover.commonBound
    case_1_0_3_weights (19,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 19 10 256
    156978733235586345840871725959301931098179587 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap23 : WheelWeightedCover.commonBound
    case_1_0_3_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 23 10 256
    290339020970554433660743218025790510429454628217751562 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap29 : WheelWeightedCover.commonBound
    case_1_0_3_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 29 8 256
    135643890060720960328257714795021803158694776269301249154500832460802 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap31 : WheelWeightedCover.commonBound
    case_1_0_3_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 31 9 256
    3547498256187421022469050007329382630158978597596784816494077267874744327 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap37 : WheelWeightedCover.commonBound
    case_1_0_3_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 37 7 256
    1997086506242131211190420787334230914556840947723117226405129356862892807979865282576387 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap41 : WheelWeightedCover.commonBound
    case_1_0_3_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 41 8 256
    6449679989983568947665105303458691397392786111324524772348671814079681428573314679127029173127172 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap43 : WheelWeightedCover.commonBound
    case_1_0_3_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 43 7 256
    703207557795122613754173916739239727386460583963428234319955263625859871690632429278441010173826892802 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap47 : WheelWeightedCover.commonBound
    case_1_0_3_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 47 7 256
    1808414485695783060452811810950334160120963599660665492596358040180768385062991514606156650294482813035013539077 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap53 : WheelWeightedCover.commonBound
    case_1_0_3_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 53 7 256
    3305280041730844446951982243464047240677012524313071038151877523896139323914917379619247698383412160083149990340120360846597 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap59 : WheelWeightedCover.commonBound
    case_1_0_3_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 59 6 256
    561119550826220527053605563006833743501100652909055898093837547008144750607853799734887462071489664156310915158863143970404170568980037632 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap61 : WheelWeightedCover.commonBound
    case_1_0_3_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 61 6 256
    561119550826220527053605563006833743501100652909055898071012958655044750860790498152311524571236658091368785092246019703969689392803873792 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap67 : WheelWeightedCover.commonBound
    case_1_0_3_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 67 5 256
    262689596283665946188109299390941885570948531028699450456687041345612808174085507180670251921398568895209329026528636652195421718672121165622076416262912 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap71 : WheelWeightedCover.commonBound
    case_1_0_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 71 6 256
    59140921177547305059470498672583031233256881380235246240620321154776628787516456560874155328754488322000684379098924594997274676266570221002515725161035400985794642947 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_cap73 : WheelWeightedCover.commonBound
    case_1_0_3_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_3_weights 73 5 256
    992220068175602257547836657467286423231780825159008566140491391430498694559473426516124310444063950646350855416772563088924992136625088485811552476682656615242993148224406272 (by decide) case_1_0_3_small (by decide) (by decide)
private theorem case_1_0_3_checked : WheelWeightedCover.valid
    case_1_0_3_weights case_1_0_3_fixed case_1_0_3_bounds := by
  have caps : case_1_0_3_bounds.all (WheelWeightedCover.commonBound case_1_0_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_0_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_0_3 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_0_3_weights case_1_0_3_fixed case_1_0_3_bounds a case_1_0_3_checked
  intro z membership
  simp only [case_1_0_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_0_3

end WheelWeighted73
