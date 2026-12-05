prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_4_weights : WheelWeightedCover.Points := [(3,13),(5,13),(6,13),(8,12),(9,14),(14,15),(15,13),(20,17),(21,19),(23,20),(24,19),(26,20),(29,22),(30,22),(33,23),(35,25),(36,24),(38,25),(41,25),(44,25),(45,25),(48,24),(50,24),(51,25),(54,11),(56,21),(59,22),(63,20),(65,19),(66,17),(68,18),(69,17),(71,16),(75,13),(78,12),(80,11),(83,13),(84,10),(86,12),(89,2),(90,4),(93,5)]
private def case_1_2_4_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,4)]
private def case_1_2_4_bounds : List (Nat × Nat) := [(11,80),(13,65),(17,58),(19,58),(23,48),(29,44),(31,42),(37,40),(41,38),(43,37),(47,37),(53,35),(59,32),(61,30),(67,25),(71,25),(73,25)]
private theorem case_1_2_4_small : WheelWeightedCover.mass case_1_2_4_weights < 1024 := by decide
private theorem case_1_2_4_cap11 : WheelWeightedCover.commonBound
    case_1_2_4_weights (11,80) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 11 80 1024
    62184299625874406495602287394881 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap13 : WheelWeightedCover.commonBound
    case_1_2_4_weights (13,65) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 13 65 1024
    71862758930463140650592421202990497843 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap17 : WheelWeightedCover.commonBound
    case_1_2_4_weights (17,58) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 17 58 1024
    83367045848864497157624190382425711685997686741035 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap19 : WheelWeightedCover.commonBound
    case_1_2_4_weights (19,58) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 19 58 1024
    52148301774756440601315954662484159416134111416409932825 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap23 : WheelWeightedCover.commonBound
    case_1_2_4_weights (23,48) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 23 48 1024
    72533898766342949184003540964668300726606256650960439173899079409701 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap29 : WheelWeightedCover.commonBound
    case_1_2_4_weights (29,44) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 29 44 1024
    23351922219758568849956341598180864263736787748021085390524556051506104819999685259286 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap31 : WheelWeightedCover.commonBound
    case_1_2_4_weights (31,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 31 42 1024
    44858606437385319689160686402412440266975622154124743939203807038775032887212690459589627909 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap37 : WheelWeightedCover.commonBound
    case_1_2_4_weights (37,40) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 37 40 1024
    56422395338230740143164630108640618491996762469892653489185734741473237901702635664777213923174555323558041600 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap41 : WheelWeightedCover.commonBound
    case_1_2_4_weights (41,38) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 41 38 1024
    27800606912257225483036498852648132820435066629686725005321704539087178120686036753371626277575146262243559765933306905 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap43 : WheelWeightedCover.commonBound
    case_1_2_4_weights (43,37) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 43 37 1024
    92581404940642078780333893998653593608227368095584233683370560517671433519641515079830710718392277219640430903297482528154636 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap47 : WheelWeightedCover.commonBound
    case_1_2_4_weights (47,37) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 47 37 1024
    14958411937443919552972279683963955685362539600265768931962795154708767220724707093267390005232916895961754646093399830454976398515756883968 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap53 : WheelWeightedCover.commonBound
    case_1_2_4_weights (53,35) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 53 35 1024
    83877361011652704557556639118465034614962805927558233887713711059998342019573059383859704777202661176566945391663298801962223682102203714402721895494462464 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap59 : WheelWeightedCover.commonBound
    case_1_2_4_weights (59,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 59 32 1024
    79253250511693844254561826586197071902534822147101593766172572279599719820378643318862006253895053084777475624448293705108878499574135239329935687266458158635372150521878 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap61 : WheelWeightedCover.commonBound
    case_1_2_4_weights (61,30) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 61 30 1024
    89149748629430833604733856951051616939980096423368427420445794208745191274787719565145547841666718165589845287386673522783206450008285954044998567543786951517536066026897443651584 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap67 : WheelWeightedCover.commonBound
    case_1_2_4_weights (67,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 67 25 1024
    81417884395851412294088580426994726122406785028792270503186890362205226671720979617943092980804096652753892882214275169374034109474397458696139051440081560676543585044345651386457755120648634323978240 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap71 : WheelWeightedCover.commonBound
    case_1_2_4_weights (71,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 71 25 1024
    87416771226649090085454731175189351497360843031430668539016653873467849034519804161719561562573960320015947024389102558830063272841965496088724841549295406590230483155608086931405077351681678952820704569982992 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_cap73 : WheelWeightedCover.commonBound
    case_1_2_4_weights (73,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_4_weights 73 25 1024
    86182154027739778191726463695839203245728264690297911944688373332531981083852406709314474249933571758863208977686648308112669208050284284458982205918776989835998460480117697670856150666051568665430272762561885634560 (by decide) case_1_2_4_small (by decide) (by decide)
private theorem case_1_2_4_checked : WheelWeightedCover.valid
    case_1_2_4_weights case_1_2_4_fixed case_1_2_4_bounds := by
  have caps : case_1_2_4_bounds.all (WheelWeightedCover.commonBound case_1_2_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_4 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_4_weights case_1_2_4_fixed case_1_2_4_bounds a case_1_2_4_checked
  intro z membership
  simp only [case_1_2_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_2_4

end WheelWeighted73
