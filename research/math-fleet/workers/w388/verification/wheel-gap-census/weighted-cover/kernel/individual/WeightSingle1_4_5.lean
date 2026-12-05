prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_4_5_weights : WheelWeightedCover.Points := [(2,1),(3,1),(6,2),(8,2),(11,2),(15,2),(17,2),(18,3),(20,3),(21,3),(23,2),(27,3),(30,4),(32,3),(35,4),(36,4),(38,2),(41,4),(42,4),(45,4),(48,5),(50,5),(51,5),(53,4),(56,5),(57,4),(60,4),(62,5),(63,4),(65,4),(66,4),(71,3),(72,3),(77,3),(78,3),(80,3),(81,2),(83,2),(86,3),(87,2),(90,3),(92,2),(93,2),(95,2)]
private def case_1_4_5_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,5)]
private def case_1_4_5_bounds : List (Nat × Nat) := [(11,15),(13,13),(17,11),(19,9),(23,9),(29,8),(31,8),(37,7),(41,8),(43,7),(47,7),(53,6),(59,6),(61,5),(67,5),(71,5),(73,5)]
private theorem case_1_4_5_small : WheelWeightedCover.mass case_1_4_5_weights < 256 := by decide
private theorem case_1_4_5_cap11 : WheelWeightedCover.commonBound
    case_1_4_5_weights (11,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 11 15 256
    14573482305372757848493577 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap13 : WheelWeightedCover.commonBound
    case_1_4_5_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 13 13 256
    1033383798145314919059083234567 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap17 : WheelWeightedCover.commonBound
    case_1_4_5_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 17 11 256
    1716080195482522004596510247788378524167 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap19 : WheelWeightedCover.commonBound
    case_1_4_5_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 19 9 256
    179104913564268993854903665263725684820739592 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap23 : WheelWeightedCover.commonBound
    case_1_4_5_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 23 9 256
    385379028116292388503234663625268233564211609518801412 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap29 : WheelWeightedCover.commonBound
    case_1_4_5_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 29 8 256
    189562128242486280480135675882903389737230964968131011723360695813122 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap31 : WheelWeightedCover.commonBound
    case_1_4_5_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 31 8 256
    10628770571491116694601556903963166296738964584369842086683354157107316487 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap37 : WheelWeightedCover.commonBound
    case_1_4_5_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 37 7 256
    2002914393883190805195865527432557913508269965411004065019595397950806704917104677683712 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap41 : WheelWeightedCover.commonBound
    case_1_4_5_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 41 8 256
    4297070740503539926875166824112695707017063980908853120640706671641920095259001910664124973516292 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap43 : WheelWeightedCover.commonBound
    case_1_4_5_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 43 7 256
    562127708374060156029261571265795154782351145457417590423866512811656320526827924845126101786660504067 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap47 : WheelWeightedCover.commonBound
    case_1_4_5_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 47 7 256
    1216545165946720969920945182444232898119211992020782201315068077474937403621600399137195289761238133484891997952 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap53 : WheelWeightedCover.commonBound
    case_1_4_5_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 53 6 256
    3318191290351717913851425388569750816397530968553936039805937260680815987335326780852499559527646273610270354987993972932612 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap59 : WheelWeightedCover.commonBound
    case_1_4_5_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 59 6 256
    747917047473474664449095478758321403504255879928766962900535873026166729747428858193569425943366359103029068929403738099948647333025088512 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap61 : WheelWeightedCover.commonBound
    case_1_4_5_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 61 5 256
    12486994949181016399001053368268143981315796074915764532202596092505485990358252624519102311464546440536085830599920693689294993697564122763560192 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap67 : WheelWeightedCover.commonBound
    case_1_4_5_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 67 5 256
    3528506207827079350816270206967497491954828489350431882369433407430077509545077320219408986151435342506062439538942358248962220406290489393146001311347691814912 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap71 : WheelWeightedCover.commonBound
    case_1_4_5_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 71 5 256
    3528506207827079350816270206967497491954828489350431882369433407430077509545077320219408986097514623218087246820726941643749634206512216143318360347804979757827 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap73 : WheelWeightedCover.commonBound
    case_1_4_5_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 73 5 256
    744889607561580074446236904056491376883825210298407300819671445149162684109720201906860893585985796311250959504695250183979723493952383069703505074194068523593524483746496512 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_checked : WheelWeightedCover.valid
    case_1_4_5_weights case_1_4_5_fixed case_1_4_5_bounds := by
  have caps : case_1_4_5_bounds.all (WheelWeightedCover.commonBound case_1_4_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_5_weights case_1_4_5_fixed case_1_4_5_bounds a case_1_4_5_checked
  intro z membership
  simp only [case_1_4_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_5

end WheelWeighted73
