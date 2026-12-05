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

private def case_1_1_1_weights : WheelWeightedCover.Points := [(2,2),(3,1),(5,2),(9,1),(12,2),(14,2),(17,2),(18,2),(20,2),(23,3),(24,2),(27,2),(30,3),(32,3),(33,3),(35,3),(38,4),(39,3),(42,3),(44,4),(45,4),(47,4),(48,3),(53,4),(54,4),(59,4),(60,3),(62,3),(63,3),(65,3),(68,3),(69,3),(72,2),(74,3),(75,2),(77,3),(80,2),(83,2),(84,2),(87,2),(89,2),(90,2),(93,1),(95,2)]
private def case_1_1_1_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,1)]
private def case_1_1_1_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,8),(19,8),(23,7),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,5),(59,5),(61,5),(67,5),(71,4),(73,4)]
private theorem case_1_1_1_small : WheelWeightedCover.mass case_1_1_1_weights < 128 := by decide
private theorem case_1_1_1_cap11 : WheelWeightedCover.commonBound
    case_1_1_1_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 11 12 128
    14278433537943754966410 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap13 : WheelWeightedCover.commonBound
    case_1_1_1_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 13 12 128
    213838310268403253292188678 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap17 : WheelWeightedCover.commonBound
    case_1_1_1_weights (17,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 17 8 128
    26166861157538673065329244598567941 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap19 : WheelWeightedCover.commonBound
    case_1_1_1_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 19 8 128
    344306642606084076067574404008795800582 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap23 : WheelWeightedCover.commonBound
    case_1_1_1_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 23 7 128
    160927818216747894374148408474259032930212987782 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap29 : WheelWeightedCover.commonBound
    case_1_1_1_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 29 7 128
    1581824994768709199846129689496046123444772892814243644290 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap31 : WheelWeightedCover.commonBound
    case_1_1_1_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 31 7 128
    4975685925439848566312357259874735373110378922512137817298158340 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap37 : WheelWeightedCover.commonBound
    case_1_1_1_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 37 6 128
    282706045380552248054847374841979096601498438428446781692191413152398787331 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap41 : WheelWeightedCover.commonBound
    case_1_1_1_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 41 6 128
    76359809881621849262213515927785006836233157653816282105829419352182720719354921600 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap43 : WheelWeightedCover.commonBound
    case_1_1_1_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 43 6 128
    95987315972312676831441481470944166598000117949647587571009443801647285315311815270433536 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap47 : WheelWeightedCover.commonBound
    case_1_1_1_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 47 6 128
    8813040755304792937946201578158679730427946691686575448881696215532411967649715902659547623359108 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap53 : WheelWeightedCover.commonBound
    case_1_1_1_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 53 5 128
    424326909692367788632866961605645693882333329320084539299922203197839624778026079711259566369941783044 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap59 : WheelWeightedCover.commonBound
    case_1_1_1_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 59 5 128
    2481864648113162519480002935437190047509761147069957160583111417720346117833481462447329159310839585259233780728196 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap61 : WheelWeightedCover.commonBound
    case_1_1_1_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 61 5 128
    8207670908502208469235093627054365233444909733732010906215853036389975934070680898628704482618379295985672224614120008089420160 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap67 : WheelWeightedCover.commonBound
    case_1_1_1_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 67 5 128
    279123238508466712965053060238857048793144326155745771938057703000261054914711140594916338468980503202165872793802266031646328309747368320 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap71 : WheelWeightedCover.commonBound
    case_1_1_1_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 71 4 128
    75507293339891300605009095960675270259151266368853315867151630898996381932964135851370843589379778404153854289090676183013773946850047791036662016 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_cap73 : WheelWeightedCover.commonBound
    case_1_1_1_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_1_weights 73 4 128
    104748574959969879731722675307579133546202804624644442116781190930707180481331518720400494325272522407858512044957722055679333556994426285306122007019904 (by decide) case_1_1_1_small (by decide) (by decide)
private theorem case_1_1_1_checked : WheelWeightedCover.valid
    case_1_1_1_weights case_1_1_1_fixed case_1_1_1_bounds := by
  have caps : case_1_1_1_bounds.all (WheelWeightedCover.commonBound case_1_1_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_1 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_1_weights case_1_1_1_fixed case_1_1_1_bounds a case_1_1_1_checked
  intro z membership
  simp only [case_1_1_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_1

private def case_1_1_2_weights : WheelWeightedCover.Points := [(3,3),(5,3),(8,2),(12,2),(14,2),(15,4),(17,3),(18,3),(20,3),(24,3),(27,5),(29,4),(32,4),(33,5),(35,4),(38,4),(39,5),(42,5),(45,6),(47,6),(48,5),(50,5),(53,6),(54,5),(57,5),(59,6),(60,5),(62,4),(63,4),(68,4),(69,5),(74,3),(75,4),(77,4),(78,3),(80,2),(83,4),(84,3),(87,3),(89,3),(90,2),(92,2),(95,3)]
private def case_1_1_2_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,2)]
private def case_1_1_2_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,11),(29,9),(31,9),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_1_2_small : WheelWeightedCover.mass case_1_1_2_weights < 256 := by decide
private theorem case_1_1_2_cap11 : WheelWeightedCover.commonBound
    case_1_1_2_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 11 18 256
    14592279682546805360430601 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap13 : WheelWeightedCover.commonBound
    case_1_1_2_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 13 16 256
    955389967801366542221115592456 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap17 : WheelWeightedCover.commonBound
    case_1_1_2_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 17 13 256
    4439657974647932522397295901181412445191 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap19 : WheelWeightedCover.commonBound
    case_1_1_2_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 19 12 256
    156631646550494613152179699500097263232420876 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap23 : WheelWeightedCover.commonBound
    case_1_1_2_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 23 11 256
    958566799568689132717547761976949169885611132568537351 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap29 : WheelWeightedCover.commonBound
    case_1_1_2_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 29 9 256
    135327543441450483202234184632730878579393907962840132585541117412871 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap31 : WheelWeightedCover.commonBound
    case_1_1_2_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 31 9 256
    3596026370811274752382022409120744299385235199739133003314225071004321796 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap37 : WheelWeightedCover.commonBound
    case_1_1_2_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 37 9 256
    7770824826715222186100414735648963049942416045611663410819014351616104363249180674051 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap41 : WheelWeightedCover.commonBound
    case_1_1_2_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 41 9 256
    58536649757287567906008885273204364710770037473281562542312032627942490504084968724814966753536 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap43 : WheelWeightedCover.commonBound
    case_1_1_2_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 43 8 256
    701569255771416499324719225083567839231670231174068361066152640328188508749803594290103924894374167296 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap47 : WheelWeightedCover.commonBound
    case_1_1_2_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 47 8 256
    18788413453901236412111489746510044204475339020336559794668437480953366682370092365659155723139659972374169606 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap53 : WheelWeightedCover.commonBound
    case_1_1_2_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 53 8 256
    12911447323964136405287779221998323370901093195368401403218601628544601795176933064136738285375151290149925968901476189446 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap59 : WheelWeightedCover.commonBound
    case_1_1_2_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 59 7 256
    930353622811708499054705382714542221465576173758006334262836334587809456033702345321409291719195049273077647891251742198970771989782856966 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap61 : WheelWeightedCover.commonBound
    case_1_1_2_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 61 7 256
    15681909663581615036539491388744491578576194947869739773648888605201549097904425201649291632978989353715916977898819799596053548269408476241069056 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap67 : WheelWeightedCover.commonBound
    case_1_1_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 67 6 256
    210315362239236778729962474560664634274410830034461860594041244049065178854897452645912094786514313746539940720021113668250991942112066951227668999504896 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap71 : WheelWeightedCover.commonBound
    case_1_1_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 71 6 256
    73940547996076551506130001718299379009369806743349934659167572448850667047096086511446352381707312846645323468211760003342315687814498931680876536709469719636859682816 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_cap73 : WheelWeightedCover.commonBound
    case_1_1_2_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_2_weights 73 6 256
    73940547996076551506130001718299379009369806743349934659167572448850667047096086511446352381707312846645323449380741391807280709034770519217269731489160213034690675456 (by decide) case_1_1_2_small (by decide) (by decide)
private theorem case_1_1_2_checked : WheelWeightedCover.valid
    case_1_1_2_weights case_1_1_2_fixed case_1_1_2_bounds := by
  have caps : case_1_1_2_bounds.all (WheelWeightedCover.commonBound case_1_1_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_2 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_2_weights case_1_1_2_fixed case_1_1_2_bounds a case_1_1_2_checked
  intro z membership
  simp only [case_1_1_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_2

private def case_1_1_3_weights : WheelWeightedCover.Points := [(2,3),(5,4),(8,3),(9,2),(12,8),(14,6),(15,8),(18,7),(20,7),(23,8),(27,10),(29,10),(30,12),(32,10),(33,11),(35,11),(39,13),(42,13),(44,5),(47,14),(48,14),(50,14),(53,14),(54,14),(57,14),(60,14),(62,14),(63,14),(65,13),(68,12),(69,12),(72,11),(74,10),(75,11),(77,10),(78,10),(83,6),(84,8),(89,7),(90,7),(92,7),(93,7),(95,8)]
private def case_1_1_3_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,3)]
private def case_1_1_3_bounds : List (Nat × Nat) := [(11,47),(13,37),(17,33),(19,34),(23,27),(29,25),(31,24),(37,22),(41,22),(43,21),(47,22),(53,21),(59,19),(61,17),(67,15),(71,14),(73,14)]
private theorem case_1_1_3_small : WheelWeightedCover.mass case_1_1_3_weights < 512 := by decide
private theorem case_1_1_3_cap11 : WheelWeightedCover.commonBound
    case_1_1_3_weights (11,47) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 11 47 512
    45917605087188029946640220698 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap13 : WheelWeightedCover.commonBound
    case_1_1_3_weights (13,37) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 13 37 512
    8135188668593130417422765505137188 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap17 : WheelWeightedCover.commonBound
    case_1_1_3_weights (17,33) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 17 33 512
    736972750642603278860003822496800920211569676 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap19 : WheelWeightedCover.commonBound
    case_1_1_3_weights (19,34) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 19 34 512
    105422938637276621368362888383139427325846760995862 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap23 : WheelWeightedCover.commonBound
    case_1_1_3_weights (23,27) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 23 27 512
    4830251318180744655217654405083503726363119866406039873399323 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap29 : WheelWeightedCover.commonBound
    case_1_1_3_weights (29,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 29 25 512
    101459647783590923324986239621084404998960219135727911520949799976057073309706 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap31 : WheelWeightedCover.commonBound
    case_1_1_3_weights (31,24) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 31 24 512
    36134593435470581144311274483954387652499543712328836341638345483489400258939072533 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap37 : WheelWeightedCover.commonBound
    case_1_1_3_weights (37,22) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 37 22 512
    1468493899072883158732378677675227376965916229640523301663016923184621202149565605402962728850954 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap41 : WheelWeightedCover.commonBound
    case_1_1_3_weights (41,22) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 41 22 512
    59631139338293452659309436304086713299138982872684122786640890928237076941988476928027826722679029444126208 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap43 : WheelWeightedCover.commonBound
    case_1_1_3_weights (43,21) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 43 21 512
    8013166289948130871039889978356987617612845516919482611171476606550465307001212532117972600456464978502070125201920 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap47 : WheelWeightedCover.commonBound
    case_1_1_3_weights (47,22) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 47 22 512
    296732307162635216007570466214992046296080271308584681010665383738772258373814370140537377749068587347091431933970150457093134 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap53 : WheelWeightedCover.commonBound
    case_1_1_3_weights (53,21) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 53 21 512
    40703124133317605237824410601285281679889799853212517916986199135491501204374688950490914488724777462418963208168544256801591730780249102 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap59 : WheelWeightedCover.commonBound
    case_1_1_3_weights (59,19) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 59 19 512
    375418624840942479874957849805910209854056779296429822341233278603929227345101098714838848666877048971851662827669083854514482433258026462888783689844268032 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap61 : WheelWeightedCover.commonBound
    case_1_1_3_weights (61,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 61 17 512
    50387834874302424328420511161040846625250817579038245587158284754212453295443392257643119279581893696365400281389349226534366271973547352770545964836145713725578240 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap67 : WheelWeightedCover.commonBound
    case_1_1_3_weights (67,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 67 15 512
    1646237928354567933619077032042350281821788941796342515004371889078323179612013895441142363588481128258702022628208946783033439691081899002020401093394249354056663292705813305344 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap71 : WheelWeightedCover.commonBound
    case_1_1_3_weights (71,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 71 14 512
    104629935482606822233413927918802976866953557729105261556701242187378269953187328181285113541673189806074327922355476512399208301000588332843673595013662903485246775369041920428508283934208 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_cap73 : WheelWeightedCover.commonBound
    case_1_1_3_weights (73,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_3_weights 73 14 512
    12847832883854037218300361475065948289702308343365502493616267687105601058237905473587978657954831403449846549833569773342375904893759036466572144100656326516195183386837118008901527454349383963648 (by decide) case_1_1_3_small (by decide) (by decide)
private theorem case_1_1_3_checked : WheelWeightedCover.valid
    case_1_1_3_weights case_1_1_3_fixed case_1_1_3_bounds := by
  have caps : case_1_1_3_bounds.all (WheelWeightedCover.commonBound case_1_1_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_3 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_3_weights case_1_1_3_fixed case_1_1_3_bounds a case_1_1_3_checked
  intro z membership
  simp only [case_1_1_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_3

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

private def case_1_1_5_weights : WheelWeightedCover.Points := [(2,13),(3,8),(8,16),(9,2),(14,16),(15,14),(17,9),(18,15),(20,19),(23,16),(24,12),(27,9),(29,19),(30,25),(32,26),(35,15),(38,29),(39,16),(42,24),(44,29),(45,29),(48,28),(50,29),(53,29),(57,26),(59,25),(60,29),(62,29),(63,23),(65,29),(69,19),(72,22),(74,21),(77,22),(78,26),(80,25),(83,9),(84,11),(87,13),(90,16),(92,18),(93,10),(95,10)]
private def case_1_1_5_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,5)]
private def case_1_1_5_bounds : List (Nat × Nat) := [(11,85),(13,79),(17,75),(19,65),(23,54),(29,50),(31,49),(37,45),(41,41),(43,42),(47,47),(53,34),(59,37),(61,36),(67,32),(71,29),(73,29)]
private theorem case_1_1_5_small : WheelWeightedCover.mass case_1_1_5_weights < 1024 := by decide
private theorem case_1_1_5_cap11 : WheelWeightedCover.commonBound
    case_1_1_5_weights (11,85) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 11 85 1024
    86291951236389165941576750406707 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap13 : WheelWeightedCover.commonBound
    case_1_1_5_weights (13,79) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 13 79 1024
    89141409609454673757591130431484403783 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap17 : WheelWeightedCover.commonBound
    case_1_1_5_weights (17,75) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 17 75 1024
    58530102411446047408275062986589585238209330201609 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap19 : WheelWeightedCover.commonBound
    case_1_1_5_weights (19,65) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 19 65 1024
    23047344542423175548204072552238794653788595272479204417 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap23 : WheelWeightedCover.commonBound
    case_1_1_5_weights (23,54) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 23 54 1024
    48938981654327385645894311177963022630865911185516596035896367667253 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap29 : WheelWeightedCover.commonBound
    case_1_1_5_weights (29,50) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 29 50 1024
    50526485831942970236280381800561982866049616183597622846733740207840896809010179655712 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap31 : WheelWeightedCover.commonBound
    case_1_1_5_weights (31,49) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 31 49 1024
    87688112710320593360927291648146674894672014554203173589386077705892019019766765818995590183 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap37 : WheelWeightedCover.commonBound
    case_1_1_5_weights (37,45) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 37 45 1024
    84859448887752113509793655678025970232427171626313739820672118291479781369961596414287803609356500061942805 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap41 : WheelWeightedCover.commonBound
    case_1_1_5_weights (41,41) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 41 41 1024
    103462342974870141563380345223419899126034761032466493965800606366687069909053836931791037222830041446516058155661689856 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap43 : WheelWeightedCover.commonBound
    case_1_1_5_weights (43,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 43 42 1024
    65013555699251402596023387052451641407614376486585949719399399570055379452971296934945040586400814098911120421215341307066624000 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap47 : WheelWeightedCover.commonBound
    case_1_1_5_weights (47,47) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 47 47 1024
    29908042208942568529540307951175524436704778653324444034932599934304779931801937985755911971534956477772466394187438905024234002634968700928 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap53 : WheelWeightedCover.commonBound
    case_1_1_5_weights (53,34) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 53 34 1024
    94928415037947607473794289481058177328723334583725411213510890509343272859055000231250979936916499133879094492497041376693630939414444875907306391339037 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap59 : WheelWeightedCover.commonBound
    case_1_1_5_weights (59,37) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 59 37 1024
    100477975598550645477831696872317669822310665361261506368214854595602867456815616318399018776923442191606798074391230711428292876683930484739345365100298959572606122753815577 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap61 : WheelWeightedCover.commonBound
    case_1_1_5_weights (61,36) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 61 36 1024
    120437258130470155012561655357485017740717000357933191830764369157019436806495413288112601052991385422220656890048490448550562814271900064613766116893406475932740641806308642614440960 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap67 : WheelWeightedCover.commonBound
    case_1_1_5_weights (67,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 67 32 1024
    135486339183783780201045507272709317208828718312707428735857144618956196157042339574291574915979944518526085589628599214571800479710415682593206833649024415048340807182650683513100615261832152612864 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap71 : WheelWeightedCover.commonBound
    case_1_1_5_weights (71,29) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 71 29 1024
    97600177860896322899319338247703432856351279877404437439472216372393973288803073012719214399412358541041640499467145359561649419336672558268442552204685510591746980185038506544315290990708214768767043028146176 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap73 : WheelWeightedCover.commonBound
    case_1_1_5_weights (73,29) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 73 29 1024
    121344349885843898432928343462799441751081921256223751641144364156228591895726721331633593055483003331755626199171030977433380771767361530367500993620895340328530971550345011690913468195023683720714770080216554763473920 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_checked : WheelWeightedCover.valid
    case_1_1_5_weights case_1_1_5_fixed case_1_1_5_bounds := by
  have caps : case_1_1_5_bounds.all (WheelWeightedCover.commonBound case_1_1_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_5_weights case_1_1_5_fixed case_1_1_5_bounds a case_1_1_5_checked
  intro z membership
  simp only [case_1_1_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_5

private def case_1_1_6_weights : WheelWeightedCover.Points := [(2,1),(3,2),(5,2),(8,2),(9,2),(12,1),(14,2),(15,2),(17,3),(18,2),(23,3),(24,2),(29,3),(30,2),(32,3),(33,3),(35,4),(38,4),(39,4),(42,3),(44,4),(45,4),(47,4),(50,3),(53,4),(54,3),(57,2),(59,4),(60,3),(63,3),(65,3),(68,2),(72,2),(74,2),(75,2),(77,3),(78,2),(80,2),(84,1),(87,2),(89,2),(92,1),(93,1),(95,2)]
private def case_1_1_6_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,6)]
private def case_1_1_6_bounds : List (Nat × Nat) := [(11,12),(13,10),(17,10),(19,8),(23,8),(29,6),(31,6),(37,6),(41,6),(43,6),(47,5),(53,5),(59,5),(61,5),(67,4),(71,4),(73,4)]
private theorem case_1_1_6_small : WheelWeightedCover.mass case_1_1_6_weights < 128 := by decide
private theorem case_1_1_6_cap11 : WheelWeightedCover.commonBound
    case_1_1_6_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 11 12 128
    13088617995364951311882 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap13 : WheelWeightedCover.commonBound
    case_1_1_6_weights (13,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 13 10 128
    156259658030635202226832265 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap17 : WheelWeightedCover.commonBound
    case_1_1_6_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 17 10 128
    36550501699010366992945751148053253 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap19 : WheelWeightedCover.commonBound
    case_1_1_6_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 19 8 128
    344311915398736080352351380261522490248 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap23 : WheelWeightedCover.commonBound
    case_1_1_6_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 23 8 128
    137732255617780499314228167235538173174430581636 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap29 : WheelWeightedCover.commonBound
    case_1_1_6_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 29 6 128
    200873531439675938904336856406573015162793276659418905281285 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap31 : WheelWeightedCover.commonBound
    case_1_1_6_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 31 6 128
    5014050014231059493199036917109762380696336817652784143301444353 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap37 : WheelWeightedCover.commonBound
    case_1_1_6_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 37 6 128
    339245070361389022198801041889702842635045712414572785126944736215591633666 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap41 : WheelWeightedCover.commonBound
    case_1_1_6_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 41 6 128
    91538763332098809886026250776320250339982949271525049672245645966860279442726486400 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap43 : WheelWeightedCover.commonBound
    case_1_1_6_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 43 6 128
    95734784193424222183048324474725927108803640430797753620950128747924761664588713061073664 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap47 : WheelWeightedCover.commonBound
    case_1_1_6_weights (47,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 47 5 128
    8879782202033431216236667260255389617501092529808216285865056630102238547804196009738118778339588 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap53 : WheelWeightedCover.commonBound
    case_1_1_6_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 53 5 128
    6880500222740748564331646384789084023106960867885071786399574992532298485757852819021735486582101232337284 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap59 : WheelWeightedCover.commonBound
    case_1_1_6_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 59 5 128
    2582251744295216764230596791202142289774130177650739634202158610759661495167797485204908091997425920855457230001318936964 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap61 : WheelWeightedCover.commonBound
    case_1_1_6_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 61 5 128
    8207673490751470899803744695131676432651762317814678795804967040062647303104350491291862245861985369560980639027435341780942848 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap67 : WheelWeightedCover.commonBound
    case_1_1_6_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 67 4 128
    279123105420321397748189062905544860993203872405973006482944762706830299205962164965561760199765494522450675702625284342925454085499928832 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap71 : WheelWeightedCover.commonBound
    case_1_1_6_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 71 4 128
    390218847912604449244097401913208693763435761036993799830401102897934174182769908477002355012039939438384560246367332721242792153924518625165568 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_cap73 : WheelWeightedCover.commonBound
    case_1_1_6_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_6_weights 73 4 128
    104748499842895387753026519542580574784141239236813834300459123609477384382883759939034551431431288040120047151114697401121914954166364353111935749767424 (by decide) case_1_1_6_small (by decide) (by decide)
private theorem case_1_1_6_checked : WheelWeightedCover.valid
    case_1_1_6_weights case_1_1_6_fixed case_1_1_6_bounds := by
  have caps : case_1_1_6_bounds.all (WheelWeightedCover.commonBound case_1_1_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_6 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_6_weights case_1_1_6_fixed case_1_1_6_bounds a case_1_1_6_checked
  intro z membership
  simp only [case_1_1_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_6

end WheelWeighted73
