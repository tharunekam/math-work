prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_4_0_weights : WheelWeightedCover.Points := [(2,3),(3,2),(5,2),(6,4),(8,3),(12,4),(15,2),(17,3),(18,5),(20,4),(23,3),(26,4),(27,3),(30,6),(32,5),(33,4),(36,6),(38,5),(41,6),(45,5),(47,5),(48,6),(50,6),(51,5),(53,5),(57,6),(60,5),(62,6),(65,4),(66,5),(68,6),(71,1),(72,4),(75,3),(78,4),(80,5),(81,3),(83,2),(86,4),(90,3),(92,4),(93,2),(95,2)]
private def case_1_4_0_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,0)]
private def case_1_4_0_bounds : List (Nat × Nat) := [(11,19),(13,18),(17,14),(19,13),(23,12),(29,10),(31,10),(37,10),(41,9),(43,8),(47,9),(53,8),(59,8),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_4_0_small : WheelWeightedCover.mass case_1_4_0_weights < 256 := by decide
private theorem case_1_4_0_cap11 : WheelWeightedCover.commonBound
    case_1_4_0_weights (11,19) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 11 19 256
    10956168243823272896106505 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap13 : WheelWeightedCover.commonBound
    case_1_4_0_weights (13,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 13 18 256
    1348757462114837349091884798220 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap17 : WheelWeightedCover.commonBound
    case_1_4_0_weights (17,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 17 14 256
    3421485068789161976917333458775733831950 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap19 : WheelWeightedCover.commonBound
    case_1_4_0_weights (19,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 19 13 256
    179365572526211980205224129870209633596408845 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap23 : WheelWeightedCover.commonBound
    case_1_4_0_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 23 12 256
    1054726294199387819204790944095761457725085933902628615 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap29 : WheelWeightedCover.commonBound
    case_1_4_0_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 29 10 256
    269917052296479067545949186851840723184981118605911273298531489154560 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap31 : WheelWeightedCover.commonBound
    case_1_4_0_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 31 10 256
    17703060579408459148110501845691409030048535064050960828556113746663638280 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap37 : WheelWeightedCover.commonBound
    case_1_4_0_weights (37,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 37 10 256
    2991717801730767363959297087789862579150709606858353446352359042025186231375960844994560 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap41 : WheelWeightedCover.commonBound
    case_1_4_0_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 41 9 256
    6449843079679123668001947996691719656756808128648399884991372561560925176836583399860720059482630 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap43 : WheelWeightedCover.commonBound
    case_1_4_0_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 43 8 256
    3285148322626530130355814397899551482897085092036463218782660954128523570290310456082594680241913860 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap47 : WheelWeightedCover.commonBound
    case_1_4_0_weights (47,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 47 9 256
    1223590793136195645889960308550936031340231230462470636379635083506799512030247106346846544135248823529645475845 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap53 : WheelWeightedCover.commonBound
    case_1_4_0_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 53 8 256
    3320773580401383800900914123425449937737180985521230797786071691296395849975332552765440133844566590661548609035694980136965 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap59 : WheelWeightedCover.commonBound
    case_1_4_0_weights (59,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 59 8 256
    1116424280734670324510530431204339473537522571675154170299112230076798673280262632592459276489231713598579852239773576084883834010129859840 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap61 : WheelWeightedCover.commonBound
    case_1_4_0_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 61 7 256
    15608743868004241891578310659496262733082464250847427429448960450647930134746206865708988507751291941560060787187758347044758396091125042319132160 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap67 : WheelWeightedCover.commonBound
    case_1_4_0_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 67 6 256
    4407200099031388523723301518507092160107986641035975922561645684280782435737780829710457029564095478924325662844976330404393100048132393876104849683170224965120 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap71 : WheelWeightedCover.commonBound
    case_1_4_0_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 71 6 256
    345520986621016513588373080691801913853352846672228233398060589622273406978006006221332035149808328003870348411036764731957706723426506706727915026891994092831704065 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap73 : WheelWeightedCover.commonBound
    case_1_4_0_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 73 6 256
    990287740618693437449200435639694837668402042090626815078144766582512369833973265765405658907949695752689629611942768758531601716524344558214180266086263576583163862743121920 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_checked : WheelWeightedCover.valid
    case_1_4_0_weights case_1_4_0_fixed case_1_4_0_bounds := by
  have caps : case_1_4_0_bounds.all (WheelWeightedCover.commonBound case_1_4_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_0 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_0_weights case_1_4_0_fixed case_1_4_0_bounds a case_1_4_0_checked
  intro z membership
  simp only [case_1_4_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_0

end WheelWeighted73
