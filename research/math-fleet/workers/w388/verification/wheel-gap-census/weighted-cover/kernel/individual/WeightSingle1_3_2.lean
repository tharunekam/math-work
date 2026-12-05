prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_3_2_weights : WheelWeightedCover.Points := [(5,18),(6,3),(11,19),(12,14),(14,14),(15,15),(17,21),(20,15),(21,19),(24,10),(26,22),(27,29),(29,28),(32,22),(35,32),(36,14),(39,27),(41,32),(42,21),(45,32),(47,32),(50,32),(54,28),(56,22),(57,32),(59,32),(60,26),(62,27),(66,21),(69,25),(71,18),(74,17),(75,25),(77,29),(80,10),(81,15),(84,11),(87,17),(89,25),(90,11),(92,11),(95,18)]
private def case_1_3_2_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,2)]
private def case_1_3_2_bounds : List (Nat × Nat) := [(11,95),(13,86),(17,78),(19,71),(23,61),(29,51),(31,54),(37,49),(41,46),(43,47),(47,46),(53,39),(59,32),(61,39),(67,32),(71,32),(73,32)]
private theorem case_1_3_2_small : WheelWeightedCover.mass case_1_3_2_weights < 1024 := by decide
private theorem case_1_3_2_cap11 : WheelWeightedCover.commonBound
    case_1_3_2_weights (11,95) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 11 95 1024
    109093525298654789028907022644293 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap13 : WheelWeightedCover.commonBound
    case_1_3_2_weights (13,86) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 13 86 1024
    71890029901580756461918723035093871665 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap17 : WheelWeightedCover.commonBound
    case_1_3_2_weights (17,78) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 17 78 1024
    62927370348600126016536029181392291569109994365973 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap19 : WheelWeightedCover.commonBound
    case_1_3_2_weights (19,71) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 19 71 1024
    72105216247966335466355396881990318709077327885500488754 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap23 : WheelWeightedCover.commonBound
    case_1_3_2_weights (23,61) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 23 61 1024
    53969356527271523468377451707572647699654398178449205044834870536228 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap29 : WheelWeightedCover.commonBound
    case_1_3_2_weights (29,51) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 29 51 1024
    62262219757216454598667105156513822490951102847055773200350672592386617038655141740589 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap31 : WheelWeightedCover.commonBound
    case_1_3_2_weights (31,54) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 31 54 1024
    22514901196051771377096917770099392386082335297839361345023511363847312694642885206789347355 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap37 : WheelWeightedCover.commonBound
    case_1_3_2_weights (37,49) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 37 49 1024
    32953028430051098070085822840928117394188511926235327757270083572705364380793478514098986236636342279602201617 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap41 : WheelWeightedCover.commonBound
    case_1_3_2_weights (41,46) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 41 46 1024
    38827052122077751750659299666607866527437087854778917909288115280171791894520189281811213538471349697393125619929617290272 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap43 : WheelWeightedCover.commonBound
    case_1_3_2_weights (43,47) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 43 47 1024
    56975091906217576416675557143103714348766578051011581148883902275934795049785535185805689237519911563833000522583197838391395328 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap47 : WheelWeightedCover.commonBound
    case_1_3_2_weights (47,46) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 47 46 1024
    125016291202849201049370402831835083647015398231430342963566315956512638169111938822002825972945698422301823025967119905275744524844419104 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap53 : WheelWeightedCover.commonBound
    case_1_3_2_weights (53,39) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 53 39 1024
    104748499550231275073153643051180014875746029114822856621925849077657026372708407949015441799138501878801773345450107821466931648059221856892472596131840 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap59 : WheelWeightedCover.commonBound
    case_1_3_2_weights (59,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 59 32 1024
    123748228010674009937872922185111630780404994050449142616587995659413750276405890519585004609417688424011910546850414154687753785618402456772573422736432211099461261532882976 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap61 : WheelWeightedCover.commonBound
    case_1_3_2_weights (61,39) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 61 39 1024
    108017077276181575961950127139583460897404371763465929603461097480097801614232289263789867712437306733560290708705648322525098045197334698333122118051315228830642193163703044135742464 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap67 : WheelWeightedCover.commonBound
    case_1_3_2_weights (67,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 67 32 1024
    100465380394457509779039849400132696041944309840000715154662862438990632968075943624971369029528672558065600447560038978329766060231823232572267391648728992205061292009626352816695576767889563383234560 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap71 : WheelWeightedCover.commonBound
    case_1_3_2_weights (71,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 71 32 1024
    128421286759361217973583239341542990648920288884306952894157963764739331049759207726710380545810930827062436446155888965944267492960189151129578190549800270174538236200206768720646052128310221871616832089096210 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap73 : WheelWeightedCover.commonBound
    case_1_3_2_weights (73,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 73 32 1024
    96954953358626379846683899104485873106414512165925624885225207763326635807334843472406828307049056143946577144393523064775340119502880832994291208213991846159087998477523838271289624843830893724839704970474124493824 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_checked : WheelWeightedCover.valid
    case_1_3_2_weights case_1_3_2_fixed case_1_3_2_bounds := by
  have caps : case_1_3_2_bounds.all (WheelWeightedCover.commonBound case_1_3_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_2 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_2_weights case_1_3_2_fixed case_1_3_2_bounds a case_1_3_2_checked
  intro z membership
  simp only [case_1_3_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_2

end WheelWeighted73
