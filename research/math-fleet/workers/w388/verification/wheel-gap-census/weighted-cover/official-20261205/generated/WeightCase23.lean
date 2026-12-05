prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_2_3_0_weights : WheelWeightedCover.Points := [(1,1),(4,3),(6,3),(9,3),(10,3),(12,2),(15,3),(16,4),(19,3),(22,4),(24,4),(25,4),(27,4),(30,5),(31,5),(34,5),(36,6),(37,6),(39,5),(40,5),(45,6),(46,6),(51,5),(52,5),(54,6),(55,6),(57,4),(60,5),(61,5),(64,4),(66,4),(67,4),(69,4),(72,3),(75,3),(76,3),(79,2),(81,3),(82,3),(85,3),(87,3),(90,1),(94,2)]
private def case_2_3_0_fixed : List (Nat × Nat) := [(3,2),(5,3),(7,0)]
private def case_2_3_0_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,12),(29,10),(31,10),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,7),(73,6)]
private theorem case_2_3_0_small : WheelWeightedCover.mass case_2_3_0_weights < 256 := by decide
private theorem case_2_3_0_cap11 : WheelWeightedCover.commonBound
    case_2_3_0_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 11 18 256
    18205018665027808458248718 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap13 : WheelWeightedCover.commonBound
    case_2_3_0_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 13 16 256
    1271688483486575025510452891658 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap17 : WheelWeightedCover.commonBound
    case_2_3_0_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 17 13 256
    2731605313738101375914217506179266644493 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap19 : WheelWeightedCover.commonBound
    case_2_3_0_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 19 12 256
    246356962091451207728766472675861401333728778 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap23 : WheelWeightedCover.commonBound
    case_2_3_0_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 23 12 256
    959686298427030600191357382821035234236299521988887818 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap29 : WheelWeightedCover.commonBound
    case_2_3_0_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 29 10 256
    108579457080635618238504843573849957657115563811570639676153312970243 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap31 : WheelWeightedCover.commonBound
    case_2_3_0_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 31 10 256
    17703006762370446055351427304586639558751885147832530359228088905416049413 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap37 : WheelWeightedCover.commonBound
    case_2_3_0_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 37 9 256
    2989805368352644174339560281416852737352507519267779297980790965735500055815380963689478 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap41 : WheelWeightedCover.commonBound
    case_2_3_0_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 41 9 256
    17129680736192172896735900789294974060213097967893092009197164856229763711182073632141005264257283 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap43 : WheelWeightedCover.commonBound
    case_2_3_0_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 43 8 256
    419962885941658360537476550048420696546906666798203833624268558449219238193869167635126906025765372928 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap47 : WheelWeightedCover.commonBound
    case_2_3_0_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 47 8 256
    3621452698473183841963775216962482928816755973511605735029484613069140932884906988069029262303674910861384745218 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap53 : WheelWeightedCover.commonBound
    case_2_3_0_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 53 8 256
    849456919895473071105873809177295208720673349413619491277008664041236361725598836723765546829640366568299907233328973207701248 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap59 : WheelWeightedCover.commonBound
    case_2_3_0_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 59 7 256
    744299955506224250028456932007110311526495219133896468266159864923066592823322575630862657709827528461288036112835252660645426887563478528 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap61 : WheelWeightedCover.commonBound
    case_2_3_0_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 61 7 256
    15608743495879916663132236177422763535853302239820074888192249179008224263090757260297580339469844233634453905754273410039309820239518333635920133 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap67 : WheelWeightedCover.commonBound
    case_2_3_0_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 67 6 256
    3514830033222603391347031855202497727316773466771548798108327168496760910113219617639060437859442675931551436313149271623011971847945798495631185829421933396228 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap71 : WheelWeightedCover.commonBound
    case_2_3_0_weights (71,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 71 7 256
    58969066185425525490654243782675093819446395325204008848253641700779568401654370224639411528098576880238924692276653644766366993433529429147813887588050870427570930688 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_cap73 : WheelWeightedCover.commonBound
    case_2_3_0_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_0_weights 73 6 256
    741991263388379787607033053713185352780487866750030844946198016532333376099164003165319427823140663067369894516973110245668630844708212338874074740894556230301688371593019648 (by decide) case_2_3_0_small (by decide) (by decide)
private theorem case_2_3_0_checked : WheelWeightedCover.valid
    case_2_3_0_weights case_2_3_0_fixed case_2_3_0_bounds := by
  have caps : case_2_3_0_bounds.all (WheelWeightedCover.commonBound case_2_3_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_3_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_3_0 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_3_0_weights case_2_3_0_fixed case_2_3_0_bounds a case_2_3_0_checked
  intro z membership
  simp only [case_2_3_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_3_0

private def case_2_3_1_weights : WheelWeightedCover.Points := [(4,2),(6,1),(7,3),(9,2),(10,2),(12,1),(16,3),(19,4),(21,3),(24,2),(25,4),(27,1),(30,3),(31,4),(34,4),(37,5),(39,4),(40,4),(42,3),(45,5),(46,5),(49,5),(51,5),(52,5),(54,4),(55,2),(60,4),(61,5),(66,3),(67,4),(69,4),(70,3),(72,3),(75,3),(76,3),(79,4),(81,3),(82,2),(84,2),(87,2),(90,1),(91,3),(94,2)]
private def case_2_3_1_fixed : List (Nat × Nat) := [(3,2),(5,3),(7,1)]
private def case_2_3_1_bounds : List (Nat × Nat) := [(11,15),(13,13),(17,10),(19,10),(23,9),(29,8),(31,8),(37,7),(41,8),(43,7),(47,7),(53,7),(59,6),(61,6),(67,5),(71,5),(73,5)]
private theorem case_2_3_1_small : WheelWeightedCover.mass case_2_3_1_weights < 256 := by decide
private theorem case_2_3_1_cap11 : WheelWeightedCover.commonBound
    case_2_3_1_weights (11,15) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 11 15 256
    16981852246373118579052037 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap13 : WheelWeightedCover.commonBound
    case_2_3_1_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 13 13 256
    874616769718325860123772718092 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap17 : WheelWeightedCover.commonBound
    case_2_3_1_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 17 10 256
    3073206402208498378573908720029857810697 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap19 : WheelWeightedCover.commonBound
    case_2_3_1_weights (19,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 19 10 256
    223184071857334912910681623815366221427573767 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap23 : WheelWeightedCover.commonBound
    case_2_3_1_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 23 9 256
    769245350298997837700010199836259559909737981010117897 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap29 : WheelWeightedCover.commonBound
    case_2_3_1_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 29 8 256
    106970677035280366637700600616226597371270402557999349326628258562 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap31 : WheelWeightedCover.commonBound
    case_2_3_1_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 31 8 256
    14183115807923234237322180134253335769963883258801290499410230675511443972 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap37 : WheelWeightedCover.commonBound
    case_2_3_1_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 37 7 256
    5858450271432745466725242688515370147802251019179505907146132324524840027139386835717 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap41 : WheelWeightedCover.commonBound
    case_2_3_1_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 41 8 256
    14985415055764743934971367792545604217868809132837491440331307637878711344466141574968106727637762 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap43 : WheelWeightedCover.commonBound
    case_2_3_1_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 43 7 256
    421054358629485923408415292086102561947222262371945860307267067277679086851515281220190529852518236672 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap47 : WheelWeightedCover.commonBound
    case_2_3_1_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 47 7 256
    3017904777103648441997231724026457469094112099560080226492121588080855125438994959117004403377570546692863098882 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap53 : WheelWeightedCover.commonBound
    case_2_3_1_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 53 7 256
    849456970330040398915363847969321894558423309377613343877673172197637186670330708905423692654055134126530033296842559057953792 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap59 : WheelWeightedCover.commonBound
    case_2_3_1_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 59 6 256
    5722791098122332200210245791435171639589240385455290187307233781746552127486272616141962185799327836314783599200769970640663502717952 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap61 : WheelWeightedCover.commonBound
    case_2_3_1_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 61 6 256
    12486994201269691716624511251372875468785827742299473843822079243409947464019001575497253949420785395022125076710819166156676802766788398763999237 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap67 : WheelWeightedCover.commonBound
    case_2_3_1_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 67 5 256
    2636082301494162455691655646595140064396849781001856268657827430874192125412263750502661224060705101215120850605471855837400819359026834450451959531002694729732 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap71 : WheelWeightedCover.commonBound
    case_2_3_1_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 71 5 256
    11380856339771301850486877051092105557962852393654601608207180012987152317955532141782063719924675665705906475049306297436086736083085053294044148238400525312132921688832 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_cap73 : WheelWeightedCover.commonBound
    case_2_3_1_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_1_weights 73 5 256
    742002585275653373483358049935992662210952010156029174343797375458704662471913557043090985247449059644458720184523467275312417780639292573577487608679304591447451082019766272 (by decide) case_2_3_1_small (by decide) (by decide)
private theorem case_2_3_1_checked : WheelWeightedCover.valid
    case_2_3_1_weights case_2_3_1_fixed case_2_3_1_bounds := by
  have caps : case_2_3_1_bounds.all (WheelWeightedCover.commonBound case_2_3_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_3_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_3_1 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_3_1_weights case_2_3_1_fixed case_2_3_1_bounds a case_2_3_1_checked
  intro z membership
  simp only [case_2_3_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_3_1

private def case_2_3_2_weights : WheelWeightedCover.Points := [(1,3),(4,3),(6,1),(7,3),(10,4),(12,2),(15,2),(19,4),(21,2),(22,4),(24,2),(25,4),(27,2),(31,5),(34,5),(36,1),(39,3),(40,6),(42,2),(45,2),(46,6),(49,6),(52,6),(54,4),(55,6),(57,2),(60,4),(61,6),(64,6),(66,4),(67,5),(69,3),(70,5),(75,3),(76,4),(81,2),(82,4),(84,2),(85,4),(87,2),(90,2),(91,4),(94,4)]
private def case_2_3_2_fixed : List (Nat × Nat) := [(3,2),(5,3),(7,2)]
private def case_2_3_2_bounds : List (Nat × Nat) := [(11,17),(13,15),(17,13),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,8),(47,8),(53,7),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_2_3_2_small : WheelWeightedCover.mass case_2_3_2_weights < 256 := by decide
private theorem case_2_3_2_cap11 : WheelWeightedCover.commonBound
    case_2_3_2_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 11 17 256
    19418630028568841071366414 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap13 : WheelWeightedCover.commonBound
    case_2_3_2_weights (13,15) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 13 15 256
    1111068167092354676011565780749 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap17 : WheelWeightedCover.commonBound
    case_2_3_2_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 17 13 256
    2397974197961450692588060302790787599369 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap19 : WheelWeightedCover.commonBound
    case_2_3_2_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 19 11 256
    156716378183852902789925247810870452924450314 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap23 : WheelWeightedCover.commonBound
    case_2_3_2_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 23 10 256
    961182893253015915945773011558351048675763734448704009 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap29 : WheelWeightedCover.commonBound
    case_2_3_2_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 29 9 256
    54555070986790772916044961531467929643872589556117950506506000073474 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap31 : WheelWeightedCover.commonBound
    case_2_3_2_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 31 8 256
    10656350490794992446670379931804838066675045264233201666941125361649714949 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap37 : WheelWeightedCover.commonBound
    case_2_3_2_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 37 8 256
    497361327725108843489045488165947852136384729913958663399045001860196198559416830068224 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap41 : WheelWeightedCover.commonBound
    case_2_3_2_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 41 8 256
    17112927385949633444572073521280858284851717077402734787434960147770164340212058037359772065465604 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap43 : WheelWeightedCover.commonBound
    case_2_3_2_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 43 8 256
    841010778072364772448108179031564366079874475571880997807040597346940615080308569560233328140282365184 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap47 : WheelWeightedCover.commonBound
    case_2_3_2_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 47 8 256
    3612095260235828301158178076762463386751346644614531231493034501578560095908679991880794586766536046612993934084 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap53 : WheelWeightedCover.commonBound
    case_2_3_2_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 53 7 256
    1015382028583306977710554571522630985965748521153797996104764368202834033731483267736549343318856839474177457465945839901214464 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap59 : WheelWeightedCover.commonBound
    case_2_3_2_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 59 7 256
    372158506485681894209372099647743197554012925254848974264056875804102133142464996747441693434707456349213990845781371321313834673442785024 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap61 : WheelWeightedCover.commonBound
    case_2_3_2_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 61 6 256
    12486994573422475411208283128544764870737590124672809858285594332000900889942415128985702572736947011478876515450396091041035260400445069700629254 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap67 : WheelWeightedCover.commonBound
    case_2_3_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 67 6 256
    3514856848839259322421189439822475903946806598078796508307489700969238391168096793289221989468972015005081121929560960673955174501433240424956208186129811440389 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap71 : WheelWeightedCover.commonBound
    case_2_3_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 71 6 256
    18914039374516889683567708647743117091967979394005043476709019952305507074042410813831082296498363041830733510967286172787960496321340556160702017486153764704111302804224 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_cap73 : WheelWeightedCover.commonBound
    case_2_3_2_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_2_weights 73 6 256
    18914039374516889683567708647743117091967979394005043476709019952305507074042410813831082296498363041830733510967188094564065420906909741667003398294602926809205847556864 (by decide) case_2_3_2_small (by decide) (by decide)
private theorem case_2_3_2_checked : WheelWeightedCover.valid
    case_2_3_2_weights case_2_3_2_fixed case_2_3_2_bounds := by
  have caps : case_2_3_2_bounds.all (WheelWeightedCover.commonBound case_2_3_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_3_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_3_2 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_3_2_weights case_2_3_2_fixed case_2_3_2_bounds a case_2_3_2_checked
  intro z membership
  simp only [case_2_3_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_3_2

private def case_2_3_3_weights : WheelWeightedCover.Points := [(1,18),(4,11),(6,11),(7,25),(9,17),(12,11),(15,15),(16,10),(19,29),(21,25),(22,17),(25,18),(27,25),(30,21),(34,27),(36,26),(37,32),(39,32),(40,22),(42,28),(46,32),(49,32),(51,32),(54,21),(55,32),(57,27),(60,14),(61,32),(64,22),(67,28),(69,29),(70,22),(72,10),(75,19),(76,15),(79,21),(81,15),(82,14),(84,14),(85,19),(90,3),(91,18)]
private def case_2_3_3_fixed : List (Nat × Nat) := [(3,2),(5,3),(7,3)]
private def case_2_3_3_bounds : List (Nat × Nat) := [(11,95),(13,86),(17,78),(19,71),(23,61),(29,51),(31,54),(37,49),(41,46),(43,47),(47,46),(53,39),(59,32),(61,39),(67,32),(71,32),(73,32)]
private theorem case_2_3_3_small : WheelWeightedCover.mass case_2_3_3_weights < 1024 := by decide
private theorem case_2_3_3_cap11 : WheelWeightedCover.commonBound
    case_2_3_3_weights (11,95) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 11 95 1024
    77433232983075215724006660460593 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap13 : WheelWeightedCover.commonBound
    case_2_3_3_weights (13,86) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 13 86 1024
    114374714816470700158148614027282044978 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap17 : WheelWeightedCover.commonBound
    case_2_3_3_weights (17,78) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 17 78 1024
    76065185374918873836626115950185091261455903276110 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap19 : WheelWeightedCover.commonBound
    case_2_3_3_weights (19,71) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 19 71 1024
    78244119495867039453755240340748190405507343086649395271 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap23 : WheelWeightedCover.commonBound
    case_2_3_3_weights (23,61) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 23 61 1024
    59067031679084459734301636162765874031419112764943891078070080151613 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap29 : WheelWeightedCover.commonBound
    case_2_3_3_weights (29,51) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 29 51 1024
    52535619437620754077647209638090815478239084359897415271796969000357387770163626023936 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap31 : WheelWeightedCover.commonBound
    case_2_3_3_weights (31,54) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 31 54 1024
    108026569995473386496899231221427651047400180835994291802745871837274728516201198557595715584 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap37 : WheelWeightedCover.commonBound
    case_2_3_3_weights (37,49) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 37 49 1024
    61085102659569063110039020434557181138496897507045559516582282735148037667063605848415524504622024619512075296 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap41 : WheelWeightedCover.commonBound
    case_2_3_3_weights (41,46) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 41 46 1024
    95623992590057106443442307842038029422828173735220978003037203928199537249327929661703702317628352828409681613571252860942 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap43 : WheelWeightedCover.commonBound
    case_2_3_3_weights (43,47) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 43 47 1024
    127298282723534432805380780321982199981098945294579156401883157157004729776891935834178002124214543453005363582518792064700794880 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap47 : WheelWeightedCover.commonBound
    case_2_3_3_weights (47,46) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 47 46 1024
    95268256385115412719141762034050019480877957481963673596095219066205633143594925418126771273834916872823588075710469975211065241747264129024 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap53 : WheelWeightedCover.commonBound
    case_2_3_3_weights (53,39) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 53 39 1024
    107262565732997368819230908847426396802131650239934819401240311322350914943747202988829233541043201890800987354969956461448631299593193711025831464937757696 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap59 : WheelWeightedCover.commonBound
    case_2_3_3_weights (59,32) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 59 32 1024
    104342631133373502835530023567958729927829283132299191367068253749971654468360739965926678068895412912708564745988594145824434516358509660202545237664062244739383936839352320 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap61 : WheelWeightedCover.commonBound
    case_2_3_3_weights (61,39) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 61 39 1024
    58093218068676532552547212927206279682132977179223399732238393982737393109752368517918184663437650960728256819350860233756345107528004672626363397444087242500102465824683088186198048 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap67 : WheelWeightedCover.commonBound
    case_2_3_3_weights (67,32) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 67 32 1024
    100373693723717714189266829122493537238010202035526289588041631132573991451876951220618008358725689559655592977362615899139282910164100496502968418916197066352578658159876691770438127812548249628 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap71 : WheelWeightedCover.commonBound
    case_2_3_3_weights (71,32) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 71 32 1024
    115871958663757269129672845227912859714468807318922992726327451225961721103422871022658078074015601685945474710816867596326816024481936453708486986965642969596709270329943683547268883796081661056483523533352235008 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_cap73 : WheelWeightedCover.commonBound
    case_2_3_3_weights (73,32) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_3_weights 73 32 1024
    55156638502978536744556411747154365868940845559658442451965420289613214835963261624157622677516159893939534880988070125034066968727711805132284823496497631755266517837488232792668391665027022717751254906462008845027328 (by decide) case_2_3_3_small (by decide) (by decide)
private theorem case_2_3_3_checked : WheelWeightedCover.valid
    case_2_3_3_weights case_2_3_3_fixed case_2_3_3_bounds := by
  have caps : case_2_3_3_bounds.all (WheelWeightedCover.commonBound case_2_3_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_3_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_3_3 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_3_3_weights case_2_3_3_fixed case_2_3_3_bounds a case_2_3_3_checked
  intro z membership
  simp only [case_2_3_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_3_3

private def case_2_3_4_weights : WheelWeightedCover.Points := [(1,7),(6,15),(7,7),(9,6),(10,15),(12,14),(15,7),(16,19),(19,13),(21,14),(22,23),(24,17),(27,13),(30,21),(31,16),(34,27),(36,28),(37,20),(40,28),(42,24),(45,23),(49,27),(51,27),(52,28),(54,28),(55,28),(57,23),(61,24),(64,28),(66,24),(69,16),(70,26),(72,21),(75,7),(76,22),(79,14),(82,18),(84,19),(85,15),(87,2),(90,15),(91,3),(94,15)]
private def case_2_3_4_fixed : List (Nat × Nat) := [(3,2),(5,3),(7,4)]
private def case_2_3_4_bounds : List (Nat × Nat) := [(11,81),(13,86),(17,69),(19,58),(23,50),(29,50),(31,45),(37,41),(41,42),(43,42),(47,39),(53,35),(59,31),(61,32),(67,28),(71,28),(73,29)]
private theorem case_2_3_4_small : WheelWeightedCover.mass case_2_3_4_weights < 1024 := by decide
private theorem case_2_3_4_cap11 : WheelWeightedCover.commonBound
    case_2_3_4_weights (11,81) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 11 81 1024
    102780064944671284793519551618123 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap13 : WheelWeightedCover.commonBound
    case_2_3_4_weights (13,86) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 13 86 1024
    111731835701828858570622088276794759199 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap17 : WheelWeightedCover.commonBound
    case_2_3_4_weights (17,69) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 17 69 1024
    55619890040548804645550332701004353921283787902021 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap19 : WheelWeightedCover.commonBound
    case_2_3_4_weights (19,58) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 19 58 1024
    64448689839675761531167124793917998445935515981131553850 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap23 : WheelWeightedCover.commonBound
    case_2_3_4_weights (23,50) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 23 50 1024
    82612594924933419434647006092710396624263195867806369510545029122064 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap29 : WheelWeightedCover.commonBound
    case_2_3_4_weights (29,50) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 29 50 1024
    44734591500085599457322993772342844577898352188752789534276452701505117741357490794498 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap31 : WheelWeightedCover.commonBound
    case_2_3_4_weights (31,45) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 31 45 1024
    91672615978627578565480939006331412522081896334872429194962793500029968780202580337296955408 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap37 : WheelWeightedCover.commonBound
    case_2_3_4_weights (37,41) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 37 41 1024
    65807416318613888737918948470569960209199150715867298131861587897685408501615498142409127945798952682199726100 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap41 : WheelWeightedCover.commonBound
    case_2_3_4_weights (41,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 41 42 1024
    72303031111352824176181692490642535362450284356546330272671033007739282518936454307575844228586847686614454380026215300114 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap43 : WheelWeightedCover.commonBound
    case_2_3_4_weights (43,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 43 42 1024
    105650037280445276852972999153927780685802728828174024753409285265275724845599308033962431415488658511400204323476519746301600768 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap47 : WheelWeightedCover.commonBound
    case_2_3_4_weights (47,39) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 47 39 1024
    66877721931526108309499283006915880224314626153473667667570281700167086755376744722800338196906184655515018534896371893727551557959949327 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap53 : WheelWeightedCover.commonBound
    case_2_3_4_weights (53,35) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 53 35 1024
    96197670031665752459372158231816014728001667804692646207958184315397897732518523644707155378819871487334496200677154961232044770089688392527866145866860497920 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap59 : WheelWeightedCover.commonBound
    case_2_3_4_weights (59,31) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 59 31 1024
    88884466324457760837452074487152304761177040047468905824655272603700483108947134943660771606118354544488027764507119255796790370192318175798606399698222388567276158772583424 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap61 : WheelWeightedCover.commonBound
    case_2_3_4_weights (61,32) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 61 32 1024
    88884466324457760837452074487152304761177040047468905824655272603666080662509605498892372368149028400739212647733333092502360902248844109304646143612056708038888606905932824 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap67 : WheelWeightedCover.commonBound
    case_2_3_4_weights (67,28) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 67 28 1024
    114817705341868858765925986643823302564540323327026708195117141536266804105992268526693364821813580224763424668696354596986579339956430138701263789537382884774038950022305673815840851881777104748026880 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap71 : WheelWeightedCover.commonBound
    case_2_3_4_weights (71,28) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 71 28 1024
    136845723063834222229658246280569273301351882235386172761836990827092602093171260066906848251373330416273792379373774869858967521702217537860377616899811273716328617466544505879289173674540135208319460964227379200 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_cap73 : WheelWeightedCover.commonBound
    case_2_3_4_weights (73,29) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_4_weights 73 29 1024
    115828834370864797107525522014295470277043676642669594797015419157531003728510625393961926947668231717839899038370433920924458206982065080928783201871707774585108734239196236614525749162551800948632786022412234574011392 (by decide) case_2_3_4_small (by decide) (by decide)
private theorem case_2_3_4_checked : WheelWeightedCover.valid
    case_2_3_4_weights case_2_3_4_fixed case_2_3_4_bounds := by
  have caps : case_2_3_4_bounds.all (WheelWeightedCover.commonBound case_2_3_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_3_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_3_4 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_3_4_weights case_2_3_4_fixed case_2_3_4_bounds a case_2_3_4_checked
  intro z membership
  simp only [case_2_3_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_3_4

private def case_2_3_5_weights : WheelWeightedCover.Points := [(1,5),(4,5),(6,5),(7,6),(9,5),(10,6),(15,6),(16,5),(21,6),(22,7),(24,6),(25,7),(27,7),(30,8),(31,9),(34,9),(36,9),(37,9),(39,9),(42,9),(45,9),(46,9),(49,8),(51,8),(52,8),(55,5),(57,8),(60,8),(64,7),(66,7),(67,6),(69,7),(70,6),(72,4),(76,4),(79,4),(81,3),(84,5),(85,4),(87,4),(90,2),(91,2),(94,2)]
private def case_2_3_5_fixed : List (Nat × Nat) := [(3,2),(5,3),(7,5)]
private def case_2_3_5_bounds : List (Nat × Nat) := [(11,30),(13,24),(17,21),(19,22),(23,18),(29,17),(31,15),(37,14),(41,14),(43,13),(47,14),(53,14),(59,13),(61,11),(67,9),(71,9),(73,9)]
private theorem case_2_3_5_small : WheelWeightedCover.mass case_2_3_5_weights < 512 := by decide
private theorem case_2_3_5_cap11 : WheelWeightedCover.commonBound
    case_2_3_5_weights (11,30) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 11 30 512
    24831430957819484470445881875 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap13 : WheelWeightedCover.commonBound
    case_2_3_5_weights (13,24) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 13 24 512
    7800516479919766323271458796613139 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap17 : WheelWeightedCover.commonBound
    case_2_3_5_weights (17,21) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 17 21 512
    357727370807790938323374717545096072947050517 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap19 : WheelWeightedCover.commonBound
    case_2_3_5_weights (19,22) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 19 22 512
    64466036203400828115522186500253524111846475832332 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap23 : WheelWeightedCover.commonBound
    case_2_3_5_weights (23,18) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 23 18 512
    7242216881673873645717291714787466394406656640055703912063504 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap29 : WheelWeightedCover.commonBound
    case_2_3_5_weights (29,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 29 17 512
    58051803608285862848103240106738416155348919903151278676190528639910099032580 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap31 : WheelWeightedCover.commonBound
    case_2_3_5_weights (31,15) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 31 15 512
    15214168762245490002394557064692163780690650191125384682246814269872047972522135049 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap37 : WheelWeightedCover.commonBound
    case_2_3_5_weights (37,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 37 14 512
    307850306416090547790780167778692099147932241109086440052808185153995859320563507316876993772128777 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap41 : WheelWeightedCover.commonBound
    case_2_3_5_weights (41,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 41 14 512
    7086946717115098305006500217216449315699885720758152501246915030513617876444953536626436213267700488300928000 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap43 : WheelWeightedCover.commonBound
    case_2_3_5_weights (43,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 43 13 512
    8009544818964539554123660149847883671242198825684958233042257770569051379118987770503749832698036218057508081897984 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap47 : WheelWeightedCover.commonBound
    case_2_3_5_weights (47,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 47 14 512
    381512249405279999232866857552694785303693399408898024798118709829860051918624719117168342748830210759654086995775337986525698 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap53 : WheelWeightedCover.commonBound
    case_2_3_5_weights (53,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 53 14 512
    6109073708422202200199298863656487740604306228820011580535531664193244064832506490470036991473594170353993702371562578371609777988020598999552 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap59 : WheelWeightedCover.commonBound
    case_2_3_5_weights (59,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 59 13 512
    214525438346370146439060011734383866650901041062630969865320118475322556226742797818421394038603152400276193209730689634066374542780918316771735227819104768 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap61 : WheelWeightedCover.commonBound
    case_2_3_5_weights (61,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 61 11 512
    28793048499601895196357592888250295631149928208033307514475805530035745492938595948648075169000376487407184632511715862740744280160784075072076615328615617542490624 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap67 : WheelWeightedCover.commonBound
    case_2_3_5_weights (67,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 67 9 512
    453854996659168945362081533210763084779909440821255875569832626909615316004668104271283643122733856964354372784635626751810065708509631158976310105845272578861580595050057677146630 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap71 : WheelWeightedCover.commonBound
    case_2_3_5_weights (71,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 71 9 512
    26793965847630821797186957323340892994113935493522737268903581084249377768397615747397611079329739654476491844875751270902034958145930624530998312610194538337582694314863765993856804046508544 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_cap73 : WheelWeightedCover.commonBound
    case_2_3_5_weights (73,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_5_weights 73 9 512
    4671965986410975534710356911194421657583660105358018891650362041909942020599454041397802116400067643112984201495205548837416135669646183066262130356366610545625513606043628499832682042970146343424 (by decide) case_2_3_5_small (by decide) (by decide)
private theorem case_2_3_5_checked : WheelWeightedCover.valid
    case_2_3_5_weights case_2_3_5_fixed case_2_3_5_bounds := by
  have caps : case_2_3_5_bounds.all (WheelWeightedCover.commonBound case_2_3_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_3_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_3_5 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_3_5_weights case_2_3_5_fixed case_2_3_5_bounds a case_2_3_5_checked
  intro z membership
  simp only [case_2_3_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_3_5

private def case_2_3_6_weights : WheelWeightedCover.Points := [(1,2),(4,3),(7,3),(9,3),(10,3),(12,3),(15,3),(16,4),(19,4),(21,3),(22,4),(24,3),(25,4),(30,4),(31,5),(36,3),(37,5),(39,5),(40,6),(42,4),(45,6),(46,6),(49,6),(51,5),(52,6),(54,6),(57,5),(60,5),(61,5),(64,3),(66,4),(67,5),(70,3),(72,4),(75,3),(79,3),(81,3),(82,3),(84,3),(85,3),(87,2),(91,2),(94,3)]
private def case_2_3_6_fixed : List (Nat × Nat) := [(3,2),(5,3),(7,6)]
private def case_2_3_6_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,12),(29,10),(31,9),(37,9),(41,9),(43,9),(47,9),(53,8),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_2_3_6_small : WheelWeightedCover.mass case_2_3_6_weights < 256 := by decide
private theorem case_2_3_6_cap11 : WheelWeightedCover.commonBound
    case_2_3_6_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 11 18 256
    17010278895729752746823688 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap13 : WheelWeightedCover.commonBound
    case_2_3_6_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 13 16 256
    1190916517941691351671428222733 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap17 : WheelWeightedCover.commonBound
    case_2_3_6_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 17 13 256
    4100710108911278334263562777017377884168 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap19 : WheelWeightedCover.commonBound
    case_2_3_6_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 19 12 256
    245572948859669984722587470792504059131135753 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap23 : WheelWeightedCover.commonBound
    case_2_3_6_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 23 12 256
    1152370702793176320917830247554449466490519217412442118 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap29 : WheelWeightedCover.commonBound
    case_2_3_6_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 29 10 256
    135116920446441458080468072320511171989017796715105719396359020873218 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap31 : WheelWeightedCover.commonBound
    case_2_3_6_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 31 9 256
    15949935809499534290337192167810794182353743420234798109565667470391575813 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap37 : WheelWeightedCover.commonBound
    case_2_3_6_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 37 9 256
    1499740473728864870482463345286458749198183279307207689422705418284611106680649315321093 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap41 : WheelWeightedCover.commonBound
    case_2_3_6_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 41 9 256
    19265700235876120151345534567966360577289239549153734066397195963473666158383554877833580292277763 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap43 : WheelWeightedCover.commonBound
    case_2_3_6_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 43 9 256
    981541645516604283597173486801322087853555208232005532493452238888542877374168458635145650435657171968 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap47 : WheelWeightedCover.commonBound
    case_2_3_6_weights (47,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 47 9 256
    3621471011186132073235704924739319371949159968854642592882639587348739004680047915119155214520738689203938132483 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap53 : WheelWeightedCover.commonBound
    case_2_3_6_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 53 8 256
    1018687308427258230099484758579424466349092013812259556956862597276916168760934859483725888052990308024144285446710957241796608 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap59 : WheelWeightedCover.commonBound
    case_2_3_6_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 59 7 256
    930353633643468166111118362208685708163608810511833613820564045976381797207073284812714492377921050215712752816178399790173013089615939328 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap61 : WheelWeightedCover.commonBound
    case_2_3_6_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 61 6 256
    15608743681933594800376152260084193737428698876933666266129392790772924737182836964230806467434800109459876028263609105897774386710352668336849413 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap67 : WheelWeightedCover.commonBound
    case_2_3_6_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 67 6 256
    3514816625414673448750118334855636765386728648835929781111586558526695125492801279149779356519624927522248181095721754295942048946232712637076470297784322359813 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap71 : WheelWeightedCover.commonBound
    case_2_3_6_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 71 6 256
    11321888402707889317938432894349551929101865144060329509443706957037352198662536849623149034442927185116428403207281058930351668879365674954737968403411357374967082649088 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_cap73 : WheelWeightedCover.commonBound
    case_2_3_6_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_3_6_weights 73 6 256
    989332927780820844131328022511483109692454498269991419985761668078545937778326131218115227394006622885575802132467764564905724037632015285806900575742669601708122070673719808 (by decide) case_2_3_6_small (by decide) (by decide)
private theorem case_2_3_6_checked : WheelWeightedCover.valid
    case_2_3_6_weights case_2_3_6_fixed case_2_3_6_bounds := by
  have caps : case_2_3_6_bounds.all (WheelWeightedCover.commonBound case_2_3_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_3_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_3_6 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_3_6_weights case_2_3_6_fixed case_2_3_6_bounds a case_2_3_6_checked
  intro z membership
  simp only [case_2_3_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_3_6

end WheelWeighted73
