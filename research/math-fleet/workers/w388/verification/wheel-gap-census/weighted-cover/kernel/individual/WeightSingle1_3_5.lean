prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_3_5_weights : WheelWeightedCover.Points := [(2,2),(6,1),(9,3),(11,3),(14,3),(15,3),(17,2),(20,3),(21,3),(24,3),(27,4),(29,4),(30,4),(32,4),(35,5),(36,5),(39,4),(41,6),(42,6),(44,5),(45,5),(50,6),(51,6),(56,5),(57,5),(59,6),(60,6),(62,5),(65,5),(66,5),(69,4),(71,4),(72,4),(74,4),(77,3),(80,4),(81,3),(84,2),(86,3),(87,3),(90,3),(92,3),(95,1)]
private def case_1_3_5_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,5)]
private def case_1_3_5_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,12),(29,10),(31,10),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,7),(73,6)]
private theorem case_1_3_5_small : WheelWeightedCover.mass case_1_3_5_weights < 256 := by decide
private theorem case_1_3_5_cap11 : WheelWeightedCover.commonBound
    case_1_3_5_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 11 18 256
    18204982347716739376220688 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap13 : WheelWeightedCover.commonBound
    case_1_3_5_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 13 16 256
    954463930605023773554339942153 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap17 : WheelWeightedCover.commonBound
    case_1_3_5_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 17 13 256
    2738251352306522953755178331135225236488 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap19 : WheelWeightedCover.commonBound
    case_1_3_5_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 19 12 256
    112464692753560404489270768372988731433093638 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap23 : WheelWeightedCover.commonBound
    case_1_3_5_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 23 12 256
    483032200144456554591056511172101768043614137684984583 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap29 : WheelWeightedCover.commonBound
    case_1_3_5_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 29 10 256
    216628206733406619814174511039149688202666358939168807413231500397063 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap31 : WheelWeightedCover.commonBound
    case_1_3_5_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 31 10 256
    12437189979755540838753018234464460336006434509780784981896268155176813573 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap37 : WheelWeightedCover.commonBound
    case_1_3_5_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 37 9 256
    2504130557206749642969646303084866938304575117481226222599353475190522315332831295176708 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap41 : WheelWeightedCover.commonBound
    case_1_3_5_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 41 9 256
    6474710706623558042035422479271256761239673926522503166024016954396791512489133377038660311188998 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap43 : WheelWeightedCover.commonBound
    case_1_3_5_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 43 8 256
    844278813239329521282437476879425958540131868099518016153711612652914444225401698630132134806144092163 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap47 : WheelWeightedCover.commonBound
    case_1_3_5_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 47 8 256
    18834318985449712559061666837135070534524512703390022529980264048672895812654366732601946669841177655975739648 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap53 : WheelWeightedCover.commonBound
    case_1_3_5_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 53 8 256
    3981829312010024833833296721455410233649873954355805010420582196359939973297764991421372821490385633531077144165982054514688 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap59 : WheelWeightedCover.commonBound
    case_1_3_5_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 59 7 256
    933987760719858836185193103160919659801166532475845070032572134166952926994662240781412046782858359408468984418079950416236436035662382598 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap61 : WheelWeightedCover.commonBound
    case_1_3_5_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 61 7 256
    18803658217531745176071425749025378330702231426125069642347775965828796499101072979550576448843693080653864591342122741558970301733289441651459328 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap67 : WheelWeightedCover.commonBound
    case_1_3_5_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 67 6 256
    4410632497656870110501633129534092993779985940788105067155826644309882395638994065109987252620772599855079077534975518054657191910123207059250536324566700392448 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap71 : WheelWeightedCover.commonBound
    case_1_3_5_weights (71,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 71 7 256
    58968167298469081285644400829574830954669887848992822481483290597164521847259721452839795190888170836648091733173533107370462210169427593379658135388772714293753938948 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap73 : WheelWeightedCover.commonBound
    case_1_3_5_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 73 6 256
    993186202383602693055786721613921577059655278404441643647731941106331016732938876365523250851349293424523985968187786431108855737716402393408921664488461663214281852664808448 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_checked : WheelWeightedCover.valid
    case_1_3_5_weights case_1_3_5_fixed case_1_3_5_bounds := by
  have caps : case_1_3_5_bounds.all (WheelWeightedCover.commonBound case_1_3_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_5_weights case_1_3_5_fixed case_1_3_5_bounds a case_1_3_5_checked
  intro z membership
  simp only [case_1_3_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_5

end WheelWeighted73
