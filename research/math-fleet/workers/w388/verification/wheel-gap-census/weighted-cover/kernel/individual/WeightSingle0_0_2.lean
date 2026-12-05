prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_0_2_weights : WheelWeightedCover.Points := [(1,3),(4,4),(7,3),(8,2),(11,8),(13,6),(14,8),(17,7),(19,7),(22,8),(26,10),(28,10),(29,12),(31,10),(32,11),(34,11),(38,13),(41,13),(43,5),(46,14),(47,14),(49,14),(52,14),(53,14),(56,14),(59,14),(61,14),(62,14),(64,13),(67,12),(68,12),(71,11),(73,10),(74,11),(76,10),(77,10),(82,6),(83,8),(88,7),(89,7),(91,7),(92,7),(94,8)]
private def case_0_0_2_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,2)]
private def case_0_0_2_bounds : List (Nat × Nat) := [(11,47),(13,37),(17,33),(19,34),(23,27),(29,25),(31,24),(37,22),(41,22),(43,21),(47,22),(53,21),(59,19),(61,17),(67,15),(71,14),(73,14)]
private theorem case_0_0_2_small : WheelWeightedCover.mass case_0_0_2_weights < 512 := by decide
private theorem case_0_0_2_cap11 : WheelWeightedCover.commonBound
    case_0_0_2_weights (11,47) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 11 47 512
    32276123843855801268366761505 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap13 : WheelWeightedCover.commonBound
    case_0_0_2_weights (13,37) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 13 37 512
    11698556972071708122040145579622437 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap17 : WheelWeightedCover.commonBound
    case_0_0_2_weights (17,33) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 17 33 512
    269048342285966312227452064237594402369053214 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap19 : WheelWeightedCover.commonBound
    case_0_0_2_weights (19,34) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 19 34 512
    128818048262145387703034349045406224923717858236958 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap23 : WheelWeightedCover.commonBound
    case_0_0_2_weights (23,27) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 23 27 512
    10856265883354006126812966104562776285240423176522925934912021 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap29 : WheelWeightedCover.commonBound
    case_0_0_2_weights (29,25) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 29 25 512
    72568219147899948161850979379689872886807334594024821101850345083023942496268 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap31 : WheelWeightedCover.commonBound
    case_0_0_2_weights (31,24) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 31 24 512
    39910464769151612941013010344005669741011272175312097284151696577621063271315680280 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap37 : WheelWeightedCover.commonBound
    case_0_0_2_weights (37,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 37 22 512
    341760793899492239908122872164233172764903360132200459838600217831483251088187936373996986571431947 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap41 : WheelWeightedCover.commonBound
    case_0_0_2_weights (41,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 41 22 512
    116467069020104399725213742781419361912380825923211177317657990094213040902321244000054349067732479383059 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap43 : WheelWeightedCover.commonBound
    case_0_0_2_weights (43,21) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 43 21 512
    15650715410054943107499785113978491440650088900233364474944290247168877552736743226792915235266533161136855713285 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap47 : WheelWeightedCover.commonBound
    case_0_0_2_weights (47,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 47 22 512
    592885703323489766567180902064189008026672627715895551934144276393482378514871322051050269619901044808104013927416964490724886 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap53 : WheelWeightedCover.commonBound
    case_0_0_2_weights (53,21) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 53 21 512
    10670039069836153394991016386645413352236969588971678451593833195958202496925959061689891857132862184090770687268407809053863699688176230598158 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap59 : WheelWeightedCover.commonBound
    case_0_0_2_weights (59,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 59 19 512
    733239501642465781005777050402168378621204647063339496760221247273299272158400583427419626302494236273147778960291179403348598502457082935329655644227086 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap61 : WheelWeightedCover.commonBound
    case_0_0_2_weights (61,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 61 17 512
    98413739988871922516446310861407903564943003084059073412418524910571197842662875503209217342933386125713672424588572708074934124948334673379972587570597097120270 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap67 : WheelWeightedCover.commonBound
    case_0_0_2_weights (67,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 67 15 512
    3215308453817515495349759828207715394183181526945981474617913845856099960179714639533481178883752203630277387945720599185612186896644333988321095885535643269641920493566041612 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap71 : WheelWeightedCover.commonBound
    case_0_0_2_weights (71,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 71 14 512
    204355342739466449674636577966412064193268667439658713977932113647223183502319000354072487386080448839988921723350540063279703712891774087585299990261060358369622608142660000836930242059 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_cap73 : WheelWeightedCover.commonBound
    case_0_0_2_weights (73,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_2_weights 73 14 512
    25093423601277416441992893505988180253324820983135747057844272826378127066870909128101520816318030084862981542643690963559327939245623118098773718946594387726943717552416246111135795809276140554 (by decide) case_0_0_2_small (by decide) (by decide)
private theorem case_0_0_2_checked : WheelWeightedCover.valid
    case_0_0_2_weights case_0_0_2_fixed case_0_0_2_bounds := by
  have caps : case_0_0_2_bounds.all (WheelWeightedCover.commonBound case_0_0_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_2 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_2_weights case_0_0_2_fixed case_0_0_2_bounds a case_0_0_2_checked
  intro z membership
  simp only [case_0_0_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_0_2

end WheelWeighted73
