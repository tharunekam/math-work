prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_1_0_weights : WheelWeightedCover.Points := [(2,2),(3,2),(5,2),(8,3),(9,2),(12,3),(15,3),(17,3),(18,3),(20,3),(23,3),(24,4),(27,3),(29,3),(30,4),(32,5),(33,4),(38,5),(39,4),(44,3),(45,5),(47,5),(48,5),(50,5),(53,5),(54,5),(57,3),(59,5),(60,4),(62,5),(65,4),(68,4),(69,3),(72,2),(74,4),(75,2),(78,2),(80,4),(83,2),(87,2),(89,3),(90,2),(92,3),(93,1),(95,2)]
private def case_1_1_0_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,0)]
private def case_1_1_0_bounds : List (Nat × Nat) := [(11,16),(13,15),(17,10),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,7),(47,8),(53,7),(59,7),(61,6),(67,5),(71,6),(73,5)]
private theorem case_1_1_0_small : WheelWeightedCover.mass case_1_1_0_weights < 256 := by decide
private theorem case_1_1_0_cap11 : WheelWeightedCover.commonBound
    case_1_1_0_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 11 16 256
    19399685367082197093126151 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap13 : WheelWeightedCover.commonBound
    case_1_1_0_weights (13,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 13 15 256
    796007596131832504653427182346 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap17 : WheelWeightedCover.commonBound
    case_1_1_0_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 17 10 256
    3075880496255097169213024036211953042951 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap19 : WheelWeightedCover.commonBound
    case_1_1_0_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 19 11 256
    112203359862639438080098600944928463992194826 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap23 : WheelWeightedCover.commonBound
    case_1_1_0_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 23 10 256
    863908255790401243331568322627602372070833503150213641 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap29 : WheelWeightedCover.commonBound
    case_1_1_0_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 29 9 256
    81195788181591761163411961918440358807173373034144426232705626736901 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap31 : WheelWeightedCover.commonBound
    case_1_1_0_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 31 8 256
    12416431030614011918542259501139858090552202217830604016358793549879706886 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap37 : WheelWeightedCover.commonBound
    case_1_1_0_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 37 8 256
    3885457283703890648139552004985537051994132288700956209007709511300916117911418308356 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap41 : WheelWeightedCover.commonBound
    case_1_1_0_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 41 8 256
    66912812380147655595298119119379780673046585856142877112566344913311241006509612429339558806016 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap43 : WheelWeightedCover.commonBound
    case_1_1_0_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 43 7 256
    4305512341419070684503800484370975829608822021345173864877594762830702203023114858364457466660096 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap47 : WheelWeightedCover.commonBound
    case_1_1_0_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 47 8 256
    620042835927472047380868385558656262078574473043832342110682756188089912606363038824223085107477609540151805701 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap53 : WheelWeightedCover.commonBound
    case_1_1_0_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 53 7 256
    12911447170047728679182560704366524738763155726881078143607409274503354120284885873741857192453336338354466895182067533061 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap59 : WheelWeightedCover.commonBound
    case_1_1_0_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 59 7 256
    558212195929034807122813706978563452284039498643483511833701823360416514206142155276590258802727021651249362812501284647635676104396768261 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap61 : WheelWeightedCover.commonBound
    case_1_1_0_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 61 6 256
    12547966410849524077830367862880769980966997162173308464709362942597912059022959973178553291203321197138640524501152351502919780911289994590684416 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap67 : WheelWeightedCover.commonBound
    case_1_1_0_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 67 5 256
    13729596343208332363918985501362397061026486437968217204408846940364348259764544174895385520432391826698552275376304011681389755883093255704468409917009888256 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap71 : WheelWeightedCover.commonBound
    case_1_1_0_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 71 6 256
    44456466565887645719588949681468783837969196105238705839616643470729981177527722799109176618699593360524740778464982855855187198659880001438458568177969379977526903296 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_cap73 : WheelWeightedCover.commonBound
    case_1_1_0_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_0_weights 73 5 256
    494660847402675634008650761628244061539046536171619785066831951802437920943044911868355601231662708678788703376773044589576775155629721759438244327763160267191248610518107136 (by decide) case_1_1_0_small (by decide) (by decide)
private theorem case_1_1_0_checked : WheelWeightedCover.valid
    case_1_1_0_weights case_1_1_0_fixed case_1_1_0_bounds := by
  have caps : case_1_1_0_bounds.all (WheelWeightedCover.commonBound case_1_1_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_0 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_0_weights case_1_1_0_fixed case_1_1_0_bounds a case_1_1_0_checked
  intro z membership
  simp only [case_1_1_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_0

end WheelWeighted73
