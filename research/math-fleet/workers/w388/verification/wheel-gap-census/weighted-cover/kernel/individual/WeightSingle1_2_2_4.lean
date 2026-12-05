prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_2_4_weights : WheelWeightedCover.Points := [(3,12),(5,22),(6,32),(8,23),(11,21),(14,16),(18,36),(20,45),(21,32),(24,26),(29,33),(33,45),(35,44),(36,45),(38,45),(39,31),(41,43),(45,45),(50,44),(53,45),(54,44),(56,38),(60,42),(63,23),(66,34),(68,45),(69,33),(71,13),(74,18),(75,22),(78,24),(80,32),(83,32),(84,25),(89,5),(90,23),(95,19)]
private def case_1_2_2_4_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,4)]
private def case_1_2_2_4_bounds : List (Nat × Nat) := [(13,119),(17,114),(19,97),(23,90),(29,76),(31,78),(37,68),(41,63),(43,68),(47,77),(53,50),(59,64),(61,56),(67,45),(71,45),(73,46)]
private theorem case_1_2_2_4_small : WheelWeightedCover.mass case_1_2_2_4_weights < 2048 := by decide
private theorem case_1_2_2_4_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (13,119) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 13 119 2048
    370543658483277440946197455884274807011383 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (17,114) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 17 114 2048
    10922117785503389608578762245723074197212308770516076589 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (19,97) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 19 97 2048
    38578879537089561405496459122798812159184163218596896406921280 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (23,90) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 23 90 2048
    636254882884506843236013951352445208358142507508864600602625156267326361633 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (29,76) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 29 76 2048
    9679033773759626352791397678332023286279108277578556979300293176382575287127978709713158177 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (31,78) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 31 78 2048
    80111509188012578443602081953113548770537406668835629191051823461715822746495228915625191412905984 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (37,68) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 37 68 2048
    7266045659731273185935229104471365609390904060235742657696038424910882050221169971739949351391644155223321964545298274322 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (41,63) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 41 63 2048
    87369564763785194221518793940872057161395232717396013430664965510579701204505846000126734394172621173920200017449942881819277983787 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (43,68) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 43 68 2048
    395491163864199401398072895657585105399826800512321055229281605352969995558900472275562185599002691412278614044483334905508636409884311552 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (47,77) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 47 77 2048
    4603206103352934800469362742782257749769620090114296126839852846794411642709760095355551126786755691015417029860497423471002308952759331731478075709440 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (53,50) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 53 50 2048
    162162447941550609582334840982301203695124250552502628264837084355047079258864903772128362565033126675146448767094858621076376497680135468322987532929034259632857636909 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (59,64) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 59 64 2048
    10333823642459597390434531688095281031653357674912313551443533098098645177791637079609920639174612315154624027105700569306770441740314498771729501977447606794752804866593902685545243430912 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (61,56) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 61 56 2048
    200930760788690394714081636217379558935920258240131624423889222006798958557800351746535401846464213209814004410845341210273721983650273673804384833232574205268199268958723005867735680489783577802702848 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (67,45) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 67 45 2048
    12002059325455105032044116704740724183537358881177660722160167517285177753229145655582019833011077294610229773952107853719969473952208672553532762223547433936845268266208535156067026276558659299861203433194683833079916544 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (71,45) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 71 45 2048
    100131269528188434538305994071303631808527139714300102940476128624976749128181271546784382386798958478672941326703542371093543273568831904610114977299248495491082727568764268630192615249685686029951181575532292734588142218125508621 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_4_weights (73,46) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_4_weights 73 46 2048
    165337066888925826946060257909296743428269141805999436599967426317750947234037521067964773810997922114773620041262997475706819681921324842263155427757762925286000540439114929997402889696173973121181985923511751530787747779684841608482816 (by decide) case_1_2_2_4_small (by decide) (by decide)
private theorem case_1_2_2_4_checked : WheelWeightedCover.valid
    case_1_2_2_4_weights case_1_2_2_4_fixed case_1_2_2_4_bounds := by
  have caps : case_1_2_2_4_bounds.all (WheelWeightedCover.commonBound case_1_2_2_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_4 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_4_weights case_1_2_2_4_fixed case_1_2_2_4_bounds a case_1_2_2_4_checked
  intro z membership
  simp only [case_1_2_2_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_4

end WheelWeighted73
