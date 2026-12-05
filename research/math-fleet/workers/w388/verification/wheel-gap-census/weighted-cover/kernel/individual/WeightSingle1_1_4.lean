prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_1_4_weights : WheelWeightedCover.Points := [(2,2),(3,6),(5,4),(9,6),(12,3),(14,5),(15,7),(17,6),(20,4),(23,7),(24,2),(27,8),(29,8),(30,6),(33,9),(35,8),(38,7),(42,8),(44,8),(45,9),(47,9),(48,8),(50,8),(54,7),(57,8),(59,9),(62,6),(63,8),(65,8),(68,5),(69,7),(72,5),(75,6),(77,7),(78,5),(80,3),(83,6),(84,2),(87,4),(89,6),(90,2),(92,3),(93,5)]
private def case_1_1_4_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,4)]
private def case_1_1_4_bounds : List (Nat × Nat) := [(11,30),(13,27),(17,22),(19,18),(23,17),(29,15),(31,14),(37,13),(41,14),(43,13),(47,14),(53,12),(59,12),(61,11),(67,9),(71,9),(73,9)]
private theorem case_1_1_4_small : WheelWeightedCover.mass case_1_1_4_weights < 512 := by decide
private theorem case_1_1_4_cap11 : WheelWeightedCover.commonBound
    case_1_1_4_weights (11,30) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 11 30 512
    23578955446919646435305339928 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap13 : WheelWeightedCover.commonBound
    case_1_1_4_weights (13,27) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 13 27 512
    6181087910480486132349173462212621 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap17 : WheelWeightedCover.commonBound
    case_1_1_4_weights (17,22) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 17 22 512
    424282177612516049904296136741263235582795275 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap19 : WheelWeightedCover.commonBound
    case_1_1_4_weights (19,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 19 18 512
    35202039030349215887741373960870022071809510217231 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap23 : WheelWeightedCover.commonBound
    case_1_1_4_weights (23,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 23 17 512
    5632144904945137638740456735444668276597897178258832473202705 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap29 : WheelWeightedCover.commonBound
    case_1_1_4_weights (29,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 29 15 512
    58009178745945367590625000452042268152447522582530699586450083977829042626060 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap31 : WheelWeightedCover.commonBound
    case_1_1_4_weights (31,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 31 14 512
    17103960890591743544645575697729951433908691049796168963909659964544003575475081227 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap37 : WheelWeightedCover.commonBound
    case_1_1_4_weights (37,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 37 13 512
    867747028494473836895220011792393785687048503293277924692441460204555472368246693897247300000256 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap41 : WheelWeightedCover.commonBound
    case_1_1_4_weights (41,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 41 14 512
    13823792278515728203644919308302405785798020616970543734404388877457046618920623060235950679205688258862080 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap43 : WheelWeightedCover.commonBound
    case_1_1_4_weights (43,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 43 13 512
    4927669773472332297426639107824129863172887140852879126299877904541799224300723639723163095300338536295512071215104 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap47 : WheelWeightedCover.commonBound
    case_1_1_4_weights (47,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 47 14 512
    212530785730055265409341638365986814301928733625245021464407128422877419462771982483622578442403976450815326314561726589702153 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap53 : WheelWeightedCover.commonBound
    case_1_1_4_weights (53,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 53 12 512
    23258928097843715210618416511436486696757752574336753172908892185858379299572241664327921951607684692806068116600278150140298632383434240 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap59 : WheelWeightedCover.commonBound
    case_1_1_4_weights (59,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 59 12 512
    214524928277624904158007847728092812197626774604530274713475638469427820475596298138894964001737299585982555225767629795479206248357299031345478494816043017 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap61 : WheelWeightedCover.commonBound
    case_1_1_4_weights (61,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 61 11 512
    63266189760691976758177355772181847983167313352895307183254088715491782793099931752774433812856010147958496177903401606161590465417177256493659417063593437826048 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap67 : WheelWeightedCover.commonBound
    case_1_1_4_weights (67,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 67 9 512
    1013069194632302889268664810502674452031001413403123216514974930451375119178021776570046583680209741899504467526015401919245784511816831984625750958701403702647807871152493431296 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap71 : WheelWeightedCover.commonBound
    case_1_1_4_weights (71,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 71 9 512
    61000136200033136944934129235406581722051784836745163729012883600554922973350533493285356836727099584180811454735942477939852318100278265904114345785348933683693964031999203544869450025472 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_cap73 : WheelWeightedCover.commonBound
    case_1_1_4_weights (73,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_4_weights 73 9 512
    5839924051556546079893836600230502131269914211329941547886530151923955814582030028078101891771592228443761740435012296093624019983212876727022869354657454199373389119541784990761058972132496637952 (by decide) case_1_1_4_small (by decide) (by decide)
private theorem case_1_1_4_checked : WheelWeightedCover.valid
    case_1_1_4_weights case_1_1_4_fixed case_1_1_4_bounds := by
  have caps : case_1_1_4_bounds.all (WheelWeightedCover.commonBound case_1_1_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_4 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_4_weights case_1_1_4_fixed case_1_1_4_bounds a case_1_1_4_checked
  intro z membership
  simp only [case_1_1_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_4

end WheelWeighted73
