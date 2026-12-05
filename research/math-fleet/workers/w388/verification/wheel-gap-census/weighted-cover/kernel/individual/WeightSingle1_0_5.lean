prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_0_5_weights : WheelWeightedCover.Points := [(2,4),(3,24),(6,15),(8,16),(9,33),(11,22),(14,16),(17,23),(18,15),(21,36),(23,32),(24,24),(27,24),(29,33),(32,29),(36,34),(38,36),(39,42),(41,42),(42,33),(44,36),(48,42),(51,42),(53,40),(56,27),(57,42),(59,33),(62,18),(63,42),(66,30),(69,35),(71,36),(72,29),(74,15),(77,27),(78,20),(81,26),(83,18),(84,19),(86,18),(87,26),(92,6),(93,22)]
private def case_1_0_5_fixed : List (Nat × Nat) := [(3,1),(5,0),(7,5)]
private def case_1_0_5_bounds : List (Nat × Nat) := [(11,127),(13,116),(17,104),(19,94),(23,83),(29,69),(31,71),(37,64),(41,61),(43,62),(47,60),(53,51),(59,42),(61,51),(67,42),(71,42),(73,42)]
private theorem case_1_0_5_small : WheelWeightedCover.mass case_1_0_5_weights < 2048 := by decide
private theorem case_1_0_5_cap11 : WheelWeightedCover.commonBound
    case_1_0_5_weights (11,127) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 11 127 2048
    118203383478858680812297521780127859 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap13 : WheelWeightedCover.commonBound
    case_1_0_5_weights (13,116) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 13 116 2048
    571908429666214201183889422469389093150782 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap17 : WheelWeightedCover.commonBound
    case_1_0_5_weights (17,104) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 17 104 2048
    1823440919588803328085087484933607374999455754161889345 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap19 : WheelWeightedCover.commonBound
    case_1_0_5_weights (19,94) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 19 94 2048
    16891289028981107969816796887369085265676256855745621636819022 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap23 : WheelWeightedCover.commonBound
    case_1_0_5_weights (23,83) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 23 83 2048
    248513445568646650997597412971726634600645463468080014129563066572042313 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap29 : WheelWeightedCover.commonBound
    case_1_0_5_weights (29,69) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 29 69 2048
    31301861064226860809626475686851491036637321555830063792712158244745044305440620046339136358459 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap31 : WheelWeightedCover.commonBound
    case_1_0_5_weights (31,71) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 31 71 2048
    13158765349787027678109561913097342001924700855435087192567430892230448801754047575800269870540666920 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap37 : WheelWeightedCover.commonBound
    case_1_0_5_weights (37,64) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 37 64 2048
    5489567692521439110452310973421932292958483949808458655237255997507880334104105283895299524614298531178797623960133509135 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap41 : WheelWeightedCover.commonBound
    case_1_0_5_weights (41,61) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 41 61 2048
    73877808375636749932754172119701353156476540952074966233782391458247358236815625339100479512678465864719699951652553161737783029635114 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap43 : WheelWeightedCover.commonBound
    case_1_0_5_weights (43,62) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 43 62 2048
    393336095203926459627904089090302620903930762935030203523961140064701620022343812657393006033510641643959060201172668957758823770453457367058 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap47 : WheelWeightedCover.commonBound
    case_1_0_5_weights (47,60) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 47 60 2048
    4609549534784306487229180322096613307368061595362151130493532768745167938771197298886886761021348246781905090581897788562910027321895822962641982344744960 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap53 : WheelWeightedCover.commonBound
    case_1_0_5_weights (53,51) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 53 51 2048
    317012843721914625809154540758315493171491217254653487074550186995985830020933788035246890696465347310945122269066902224446051461657648285762365155841271020501578360553512 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap59 : WheelWeightedCover.commonBound
    case_1_0_5_weights (59,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 59 42 2048
    23398761633759009165917253023810062146592707616207843342755501656383567042887372906525674393758037998327795741745944759982634044541502314819135334277537954912529147519719081628829627443052577 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap61 : WheelWeightedCover.commonBound
    case_1_0_5_weights (61,51) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 61 51 2048
    77087020074106244173170401367165146035458135451179284794909379537927809608724856008930169380627820289395556173853062807777641111685313683677753244970289058186093137893739485792631426739045855694848 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap67 : WheelWeightedCover.commonBound
    case_1_0_5_weights (67,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 67 42 2048
    10590052346882158891123523446894069690246187098313250345615015766452016281720432862223262562914276705066799497614153110599976458000087499084712453178444634033143690943531065331493895566314061378550034176411668121405882368 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap71 : WheelWeightedCover.commonBound
    case_1_0_5_weights (71,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 71 42 2048
    106129166476458827210581928610239909060157762266582869500396885757552092610247311245745324090744017891560898920690993955067288465178137598040221588884930024152896321124620376244475781072866457553696953004988383800708949178748823588 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_cap73 : WheelWeightedCover.commonBound
    case_1_0_5_weights (73,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_5_weights 73 42 2048
    755818866296436745135549693717125866996620481529086652792455689853930067842639370492586164764030557379071881063608610509013213240461967778829858643492180374856272157777603333848186591463249354497775445327292317951979001720834922648086542336 (by decide) case_1_0_5_small (by decide) (by decide)
private theorem case_1_0_5_checked : WheelWeightedCover.valid
    case_1_0_5_weights case_1_0_5_fixed case_1_0_5_bounds := by
  have caps : case_1_0_5_bounds.all (WheelWeightedCover.commonBound case_1_0_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_0_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_0_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_0_5_weights case_1_0_5_fixed case_1_0_5_bounds a case_1_0_5_checked
  intro z membership
  simp only [case_1_0_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_0_5

end WheelWeighted73
