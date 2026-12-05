prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_2_0_0_weights : WheelWeightedCover.Points := [(1,10),(3,10),(4,18),(6,16),(9,13),(12,11),(13,9),(16,25),(18,26),(19,22),(22,21),(24,22),(27,19),(31,29),(33,23),(34,29),(36,29),(37,25),(39,26),(43,29),(46,29),(48,28),(51,29),(52,29),(54,24),(57,16),(58,29),(61,15),(64,26),(66,25),(67,19),(69,9),(72,12),(73,16),(76,19),(78,15),(79,9),(81,14),(82,16),(87,2),(88,16),(93,8),(94,13)]
private def case_2_0_0_fixed : List (Nat × Nat) := [(3,2),(5,0),(7,0)]
private def case_2_0_0_bounds : List (Nat × Nat) := [(11,85),(13,79),(17,75),(19,65),(23,54),(29,50),(31,49),(37,45),(41,41),(43,42),(47,47),(53,34),(59,37),(61,36),(67,32),(71,29),(73,29)]
private theorem case_2_0_0_small : WheelWeightedCover.mass case_2_0_0_weights < 1024 := by decide
private theorem case_2_0_0_cap11 : WheelWeightedCover.commonBound
    case_2_0_0_weights (11,85) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 11 85 1024
    93890386078693803204585972650069 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap13 : WheelWeightedCover.commonBound
    case_2_0_0_weights (13,79) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 13 79 1024
    87814777762099022938462271397302434895 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap17 : WheelWeightedCover.commonBound
    case_2_0_0_weights (17,75) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 17 75 1024
    97956392707386637593827690189629761479102031800378 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap19 : WheelWeightedCover.commonBound
    case_2_0_0_weights (19,65) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 19 65 1024
    98135183045648191325550621320448821649678436601806521401 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap23 : WheelWeightedCover.commonBound
    case_2_0_0_weights (23,54) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 23 54 1024
    35416281421593928950714533374680030552799664997504437543506531098662 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap29 : WheelWeightedCover.commonBound
    case_2_0_0_weights (29,50) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 29 50 1024
    31118747933312132647575013407914648150706797562939547562897300868778752102188450867231 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap31 : WheelWeightedCover.commonBound
    case_2_0_0_weights (31,49) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 31 49 1024
    30555539736139184824212111419605624805936652639195873641504770063971026498337804410229382181 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap37 : WheelWeightedCover.commonBound
    case_2_0_0_weights (37,45) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 37 45 1024
    105712003211137950353394394511665257928481187081491809480532414772144386739052348815812476143385465093383792665 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap41 : WheelWeightedCover.commonBound
    case_2_0_0_weights (41,41) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 41 41 1024
    36217085491420461707279950178191326895100322042120672058837487174901929974591112572137979790130733817331677371980825241616 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap43 : WheelWeightedCover.commonBound
    case_2_0_0_weights (43,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 43 42 1024
    105947129623299409971155065774096769759717806427993487436540641121778788784909665627487977357472048786503515386142535709 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap47 : WheelWeightedCover.commonBound
    case_2_0_0_weights (47,47) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 47 47 1024
    110153862424855278918846819991402659692061045293323641948608075536267119043351697272703709949473577137366214555167208960982888737965942544397 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap53 : WheelWeightedCover.commonBound
    case_2_0_0_weights (53,34) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 53 34 1024
    99636772679473333741955132157532703169413697150904975234638622834662760045720559658496803189870601258425504914510081022589983511658232294932278750410321201152 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap59 : WheelWeightedCover.commonBound
    case_2_0_0_weights (59,37) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 59 37 1024
    114823138883975159182080297433394504055112431829460563638620491623765625413439438852765166141401532760074994136226663603813736877700378753549972756162350987116238134149917976576 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap61 : WheelWeightedCover.commonBound
    case_2_0_0_weights (61,36) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 61 36 1024
    114823138883975159182080297433394504055112431829460563638620491623765595580067924391731516206025747173514686884074708986974612141345021637753943153758481134886432928822718375951 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap67 : WheelWeightedCover.commonBound
    case_2_0_0_weights (67,32) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 67 32 1024
    119601761950051396253182066446122191840599464980890550852411561756486837718289722575351457022595903812986951445350046133744634067417135504695284263683105074702374731200724130817350289093193929262639123 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap71 : WheelWeightedCover.commonBound
    case_2_0_0_weights (71,29) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 71 29 1024
    46231756395587165968042960904840823926838211186253886295840423786934552166450484645852786540678066638470042803998660089322882660407070668637940990612340787152312794498830402137752075394259447741032325147809792 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_cap73 : WheelWeightedCover.commonBound
    case_2_0_0_weights (73,29) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_0_weights 73 29 1024
    66187827203455603980331904457213926452138181235859559421021119050434810436025142007994404669178489594683485361086073973798424859616907448242068006626909655785824412423180990743189194991984687616167377301914242944870416 (by decide) case_2_0_0_small (by decide) (by decide)
private theorem case_2_0_0_checked : WheelWeightedCover.valid
    case_2_0_0_weights case_2_0_0_fixed case_2_0_0_bounds := by
  have caps : case_2_0_0_bounds.all (WheelWeightedCover.commonBound case_2_0_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_0_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_0_0 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_0_0_weights case_2_0_0_fixed case_2_0_0_bounds a case_2_0_0_checked
  intro z membership
  simp only [case_2_0_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_0_0

private def case_2_0_1_weights : WheelWeightedCover.Points := [(3,5),(4,3),(6,2),(7,6),(9,4),(12,2),(13,6),(16,3),(18,5),(19,7),(21,6),(24,5),(27,7),(28,5),(31,8),(33,8),(34,6),(37,9),(39,8),(42,7),(46,8),(48,8),(49,9),(51,9),(52,8),(54,8),(58,7),(61,8),(63,9),(66,6),(67,8),(69,8),(72,2),(73,7),(76,4),(79,6),(81,7),(82,5),(84,3),(87,6),(91,4),(93,6),(94,2)]
private def case_2_0_1_fixed : List (Nat × Nat) := [(3,2),(5,0),(7,1)]
private def case_2_0_1_bounds : List (Nat × Nat) := [(11,30),(13,27),(17,22),(19,18),(23,17),(29,15),(31,14),(37,13),(41,14),(43,13),(47,14),(53,12),(59,12),(61,11),(67,9),(71,9),(73,9)]
private theorem case_2_0_1_small : WheelWeightedCover.mass case_2_0_1_weights < 512 := by decide
private theorem case_2_0_1_cap11 : WheelWeightedCover.commonBound
    case_2_0_1_weights (11,30) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 11 30 512
    29756613737978678632918556686 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap13 : WheelWeightedCover.commonBound
    case_2_0_1_weights (13,27) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 13 27 512
    3586828577760217946753591927383578 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap17 : WheelWeightedCover.commonBound
    case_2_0_1_weights (17,22) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 17 22 512
    491271525160756582222556465976096670541425167 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap19 : WheelWeightedCover.commonBound
    case_2_0_1_weights (19,18) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 19 18 512
    93605014615878589602141693861017369487203292945931 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap23 : WheelWeightedCover.commonBound
    case_2_0_1_weights (23,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 23 17 512
    1617932209237746187427990126834108153970636813392140011312656 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap29 : WheelWeightedCover.commonBound
    case_2_0_1_weights (29,15) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 29 15 512
    36284054575660420616268922131019087125484577769817184632408214752211576553485 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap31 : WheelWeightedCover.commonBound
    case_2_0_1_weights (31,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 31 14 512
    15191958490850966803630812930144819264929923733496573953123906239076836792799860238 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap37 : WheelWeightedCover.commonBound
    case_2_0_1_weights (37,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 37 13 512
    239364831475724246651751615219601809810535730911568730050080419123404104615038261827480770573238281 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap41 : WheelWeightedCover.commonBound
    case_2_0_1_weights (41,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 41 14 512
    16476547968628805973731881223821952984256360487797230085645025067069601070943403697014877056838611522951056901 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap43 : WheelWeightedCover.commonBound
    case_2_0_1_weights (43,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 43 13 512
    4313201848831621327311621175569411480762526447399844831326034654865919352114214578857670713781719910423752301612032 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap47 : WheelWeightedCover.commonBound
    case_2_0_1_weights (47,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 47 14 512
    592306793602841874943745860616244407970296479879613512979241528483604440529287178593714799436261457953971159552226992161296386 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap53 : WheelWeightedCover.commonBound
    case_2_0_1_weights (53,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 53 12 512
    6110562279896712523831168818041905263213846743819343064036169201652212435216326830103748975935924273205654089448559205950693459662386694721536 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap59 : WheelWeightedCover.commonBound
    case_2_0_1_weights (59,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 59 12 512
    96107167243426877378070679106319406654595013390035822298320733511108716314888287001437311330437735609585701117647944551066043697816017925042714498183037190144 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap61 : WheelWeightedCover.commonBound
    case_2_0_1_weights (61,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 61 11 512
    96107167243426877378070679106319406654595013390035822298320733376827815008567109142654611743020060521760130694254243540051889957460878955409188721249206140936 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap67 : WheelWeightedCover.commonBound
    case_2_0_1_weights (67,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 67 9 512
    389017088930212545295771941316467855655862652713483168924504094881701739331077829003489185076228055570213758511640304158525493801917735432024277796500853899351054458638890973528072 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap71 : WheelWeightedCover.commonBound
    case_2_0_1_weights (71,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 71 9 512
    69617584952492794473203595499120385472125949579139044467042310728776490481563294917506706081648450622063552209299774580778949066257043143313175585904555133737232721326407990918218369467392 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_cap73 : WheelWeightedCover.commonBound
    case_2_0_1_weights (73,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_1_weights 73 9 512
    2335969665840148904437074335322144657465718467837212263595591036206739614387333303454322276901200238335115484565232545842847197596292876727174449667189701875710221807118037110343408694074347094023 (by decide) case_2_0_1_small (by decide) (by decide)
private theorem case_2_0_1_checked : WheelWeightedCover.valid
    case_2_0_1_weights case_2_0_1_fixed case_2_0_1_bounds := by
  have caps : case_2_0_1_bounds.all (WheelWeightedCover.commonBound case_2_0_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_0_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_0_1 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_0_1_weights case_2_0_1_fixed case_2_0_1_bounds a case_2_0_1_checked
  intro z membership
  simp only [case_2_0_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_0_1

private def case_2_0_2_weights : WheelWeightedCover.Points := [(1,8),(3,7),(4,7),(6,7),(7,7),(12,8),(13,6),(18,10),(19,10),(21,11),(22,10),(24,11),(27,12),(28,12),(31,13),(33,14),(34,14),(36,14),(39,14),(42,14),(43,14),(46,14),(48,14),(49,14),(52,5),(54,13),(57,13),(61,11),(63,11),(64,10),(66,12),(67,10),(69,10),(73,8),(76,7),(78,7),(81,8),(82,6),(84,8),(87,2),(88,3),(91,4),(94,3)]
private def case_2_0_2_fixed : List (Nat × Nat) := [(3,2),(5,0),(7,2)]
private def case_2_0_2_bounds : List (Nat × Nat) := [(11,47),(13,37),(17,33),(19,34),(23,27),(29,25),(31,24),(37,22),(41,22),(43,21),(47,22),(53,21),(59,19),(61,17),(67,15),(71,14),(73,14)]
private theorem case_2_0_2_small : WheelWeightedCover.mass case_2_0_2_weights < 512 := by decide
private theorem case_2_0_2_cap11 : WheelWeightedCover.commonBound
    case_2_0_2_weights (11,47) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 11 47 512
    58272765443811991933596753447 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap13 : WheelWeightedCover.commonBound
    case_2_0_2_weights (13,37) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 13 37 512
    5859753365312880270274726634209316 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap17 : WheelWeightedCover.commonBound
    case_2_0_2_weights (17,33) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 17 33 512
    714759117398020664186353730909081383654146574 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap19 : WheelWeightedCover.commonBound
    case_2_0_2_weights (19,34) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 19 34 512
    76158405984067110989871425726314016575485628656670 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap23 : WheelWeightedCover.commonBound
    case_2_0_2_weights (23,27) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 23 27 512
    5640800472789851107281942754695969160998584432158245141095960 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap29 : WheelWeightedCover.commonBound
    case_2_0_2_weights (29,25) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 29 25 512
    181094978310159977818206992218620269710595844261399088344991659403100164462082 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap31 : WheelWeightedCover.commonBound
    case_2_0_2_weights (31,24) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 31 24 512
    20883421892254517450000999335904841418571229900812807761792982001373903607197346829 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap37 : WheelWeightedCover.commonBound
    case_2_0_2_weights (37,22) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 37 22 512
    751869265398193982015756139974019334359217279645758657817873117472909974659906837962193357132533760 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap41 : WheelWeightedCover.commonBound
    case_2_0_2_weights (41,22) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 41 22 512
    18852558746403358585253046049304409237004823319529418465683136985194348954383118698075425922321218656427060230 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap43 : WheelWeightedCover.commonBound
    case_2_0_2_weights (43,21) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 43 21 512
    8628808577691950898870199275459972248942239484895764067164074215838807068068204635342954191991874859257733642458126 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap47 : WheelWeightedCover.commonBound
    case_2_0_2_weights (47,22) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 47 22 512
    592306798020179761362416901946231731463240440313825989590466264414363419444842235175243216484926068557635750767760228516113411 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap53 : WheelWeightedCover.commonBound
    case_2_0_2_weights (53,21) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 53 21 512
    3810728290488207019332160549578778833354546199841993092769975019945016081650147747879439152533267769487152081597670827676578293465841942931968 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap59 : WheelWeightedCover.commonBound
    case_2_0_2_weights (59,19) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 59 19 512
    348603008775806129180120674669860226662927452889707794087744723900829036129187981705509630076776237963607743880472502317102916961213540578661402199483748352 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap61 : WheelWeightedCover.commonBound
    case_2_0_2_weights (61,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 61 17 512
    348603008775806129180120674669860226662927452889707794087744523652806317749624970196144651616137521793057083073166101395597608302134933436639818173339406347 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap67 : WheelWeightedCover.commonBound
    case_2_0_2_weights (67,15) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 67 15 512
    778036647782960275221140345852042929286646028350511002381495897144291790330112211056689484077036763290333407587383353394255080984262496529556548930766057798311106558946495997415434 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap71 : WheelWeightedCover.commonBound
    case_2_0_2_weights (71,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 71 14 512
    87021981482381279711699087975325901046615546690741518042459929636836391644118734813148307404388566009331134089190920813470896231219460490715087900709026610313873458598039142906456438738944 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_cap73 : WheelWeightedCover.commonBound
    case_2_0_2_weights (73,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_2_weights 73 14 512
    87021981482381279711699087975325901046615546690741518042459929636836391644118734813148307404388566009331134089190920813470895614157599278454778362108604486400258455040683416527694003703816 (by decide) case_2_0_2_small (by decide) (by decide)
private theorem case_2_0_2_checked : WheelWeightedCover.valid
    case_2_0_2_weights case_2_0_2_fixed case_2_0_2_bounds := by
  have caps : case_2_0_2_bounds.all (WheelWeightedCover.commonBound case_2_0_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_0_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_0_2 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_0_2_weights case_2_0_2_fixed case_2_0_2_bounds a case_2_0_2_checked
  intro z membership
  simp only [case_2_0_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_0_2

private def case_2_0_3_weights : WheelWeightedCover.Points := [(1,3),(4,2),(6,2),(7,3),(9,3),(12,3),(13,4),(16,2),(18,3),(19,4),(21,4),(22,3),(27,5),(28,4),(33,4),(34,4),(36,5),(37,6),(39,5),(42,5),(43,6),(46,5),(48,5),(49,6),(51,6),(54,5),(57,5),(58,4),(61,4),(63,5),(64,4),(67,4),(69,5),(72,3),(76,3),(78,3),(79,3),(81,4),(82,2),(84,2),(88,2),(91,3),(93,3)]
private def case_2_0_3_fixed : List (Nat × Nat) := [(3,2),(5,0),(7,3)]
private def case_2_0_3_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,11),(29,9),(31,9),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_2_0_3_small : WheelWeightedCover.mass case_2_0_3_weights < 256 := by decide
private theorem case_2_0_3_cap11 : WheelWeightedCover.commonBound
    case_2_0_3_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 11 18 256
    21817500185447154895098121 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap13 : WheelWeightedCover.commonBound
    case_2_0_3_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 13 16 256
    1034314689842745655962836667151 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap17 : WheelWeightedCover.commonBound
    case_2_0_3_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 17 13 256
    4091400361525043101980103869512072891146 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap19 : WheelWeightedCover.commonBound
    case_2_0_3_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 19 12 256
    201406000364050900345022067909774055771147276 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap23 : WheelWeightedCover.commonBound
    case_2_0_3_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 23 11 256
    577687815143227643343292616855563260456837110416344586 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap29 : WheelWeightedCover.commonBound
    case_2_0_3_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 29 9 256
    243166912262320573829811660583692910962139096555672075416297665463556 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap31 : WheelWeightedCover.commonBound
    case_2_0_3_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 31 9 256
    7088202288630835727661520235007054349154148740076483001548432138937305091 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap37 : WheelWeightedCover.commonBound
    case_2_0_3_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 37 9 256
    2492474662077118317701816601638155704486449958493400526831117876974902978402369692762886 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap41 : WheelWeightedCover.commonBound
    case_2_0_3_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 41 9 256
    8585765566531046009606936746577680286492130432901236638624201016256768517973163658816926838687746 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap43 : WheelWeightedCover.commonBound
    case_2_0_3_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 43 8 256
    701013915829989010644764226918889173639867086365251431054435814224191650738498501404728426645233468166 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap47 : WheelWeightedCover.commonBound
    case_2_0_3_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 47 8 256
    4809842947220711479657472931231941201390766722990327303436902761575810166741040462964256130096555223221579155456 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap53 : WheelWeightedCover.commonBound
    case_2_0_3_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 53 8 256
    3966396531236046372325623898659897012136453432309288103091992918547938814887127584939577472347680480173011194282315148691456 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap59 : WheelWeightedCover.commonBound
    case_2_0_3_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 59 7 256
    191466764164299347384877903196704362466059188118262940862104163737553368662221030019042967000306918386711814644919722691308085516096455836416 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap61 : WheelWeightedCover.commonBound
    case_2_0_3_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 61 7 256
    191466764164299347384877903196704362466059188118262940862081398086477885137583455516144197392373555262972125264861625805889045261096912749316 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap67 : WheelWeightedCover.commonBound
    case_2_0_3_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 67 6 256
    53893106165072786738237364402672540628200288436979982842171485827052335561784961519355038034390791885982324784782354978781608986076370789561674760343323396 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap71 : WheelWeightedCover.commonBound
    case_2_0_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 71 6 256
    73711103392608531281409497804366901336495564066310462788486379435629040775064843900443011370782723619748890828638705862980371662019602670988830300679612851672045323776 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_cap73 : WheelWeightedCover.commonBound
    case_2_0_3_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_3_weights 73 6 256
    741991278130416994790038844468439374472295383799199586052651956765071110948636376575793103626740505751516634026939246656472615169446289502245263162222409320605787587501622016 (by decide) case_2_0_3_small (by decide) (by decide)
private theorem case_2_0_3_checked : WheelWeightedCover.valid
    case_2_0_3_weights case_2_0_3_fixed case_2_0_3_bounds := by
  have caps : case_2_0_3_bounds.all (WheelWeightedCover.commonBound case_2_0_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_0_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_0_3 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_0_3_weights case_2_0_3_fixed case_2_0_3_bounds a case_2_0_3_checked
  intro z membership
  simp only [case_2_0_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_0_3

private def case_2_0_4_weights : WheelWeightedCover.Points := [(1,2),(3,1),(6,2),(7,2),(9,2),(12,2),(13,2),(16,2),(19,3),(21,2),(22,3),(24,2),(27,3),(28,3),(31,3),(33,3),(34,3),(36,3),(37,4),(42,4),(43,4),(48,3),(49,4),(51,4),(52,4),(54,3),(57,3),(58,4),(61,3),(63,3),(64,3),(66,3),(69,2),(72,2),(73,3),(76,2),(78,2),(79,2),(82,2),(84,2),(87,1),(91,2),(93,1),(94,2)]
private def case_2_0_4_fixed : List (Nat × Nat) := [(3,2),(5,0),(7,4)]
private def case_2_0_4_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,8),(19,8),(23,7),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,5),(59,5),(61,5),(67,5),(71,4),(73,4)]
private theorem case_2_0_4_small : WheelWeightedCover.mass case_2_0_4_weights < 128 := by decide
private theorem case_2_0_4_cap11 : WheelWeightedCover.commonBound
    case_2_0_4_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 11 12 128
    14278506734631839220873 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap13 : WheelWeightedCover.commonBound
    case_2_0_4_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 13 12 128
    175755966428736169223243018 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap17 : WheelWeightedCover.commonBound
    case_2_0_4_weights (17,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 17 8 128
    36632579522274929333563741027025927 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap19 : WheelWeightedCover.commonBound
    case_2_0_4_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 19 8 128
    513123830934960246442468790190590722824 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap23 : WheelWeightedCover.commonBound
    case_2_0_4_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 23 7 128
    114546460481214625510295360457228608003196928642 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap29 : WheelWeightedCover.commonBound
    case_2_0_4_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 29 7 128
    604968084892105505421826591195180530354436214747996220342533 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap31 : WheelWeightedCover.commonBound
    case_2_0_4_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 31 7 128
    4962531492457673144045421126382202096386384454613938057697657732 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap37 : WheelWeightedCover.commonBound
    case_2_0_4_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 37 6 128
    43536447218609299811878105386235773206058289153126710856161644219953762566404 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap41 : WheelWeightedCover.commonBound
    case_2_0_4_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 41 6 128
    242722044471928739278440550025225627613615981808530317209740845280207569367958274 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap43 : WheelWeightedCover.commonBound
    case_2_0_4_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 43 6 128
    127812102115258254365033197558589496535546381067777717357526412058505593211849776161620356 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap47 : WheelWeightedCover.commonBound
    case_2_0_4_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 47 6 128
    8545007529708025457722398251163167452357705319911543205530728308628860102165981519581576091992706 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap53 : WheelWeightedCover.commonBound
    case_2_0_4_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 53 5 128
    151481068680696132063368627635928609403849846530276910073813812547785702383688620816825130631611709725840769664 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap59 : WheelWeightedCover.commonBound
    case_2_0_4_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 59 5 128
    664929345454499483361071095998418930462500924931943631719267371406478214546574220118755231366994056332596085175473135468800 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap61 : WheelWeightedCover.commonBound
    case_2_0_4_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 61 5 128
    664929345454499483361071095998418930462500924931830118670145051245402684169330265951213503679535119201078247927205221941507 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap67 : WheelWeightedCover.commonBound
    case_2_0_4_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 67 5 128
    35727774529072909183463160053352998941384267385262104727920544735669909087613339849432749368190014756826094813500177787577712140889301745920 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap71 : WheelWeightedCover.commonBound
    case_2_0_4_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 71 4 128
    49948012532830404775014739139850714244976511666906923675851239274550683491025337535264745506359081298443834111520277521319294910982277773628850688 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_cap73 : WheelWeightedCover.commonBound
    case_2_0_4_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_4_weights 73 4 128
    104748549400689072670826845313222312721646790449889740170388999630315556035633076781602178219174439387903803848821923623114843746669199482431018117366019 (by decide) case_2_0_4_small (by decide) (by decide)
private theorem case_2_0_4_checked : WheelWeightedCover.valid
    case_2_0_4_weights case_2_0_4_fixed case_2_0_4_bounds := by
  have caps : case_2_0_4_bounds.all (WheelWeightedCover.commonBound case_2_0_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_0_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_0_4 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_0_4_weights case_2_0_4_fixed case_2_0_4_bounds a case_2_0_4_checked
  intro z membership
  simp only [case_2_0_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_0_4

private def case_2_0_5_weights : WheelWeightedCover.Points := [(1,2),(3,1),(4,3),(6,2),(7,3),(9,2),(13,2),(16,4),(18,2),(21,2),(22,4),(24,2),(27,3),(28,4),(31,4),(34,5),(36,4),(37,5),(39,3),(42,5),(43,5),(46,5),(48,5),(49,5),(51,5),(52,3),(57,4),(58,5),(63,4),(64,5),(66,4),(67,3),(69,3),(72,4),(73,3),(76,3),(78,3),(79,3),(81,3),(84,3),(87,2),(88,3),(91,2),(93,2),(94,2)]
private def case_2_0_5_fixed : List (Nat × Nat) := [(3,2),(5,0),(7,5)]
private def case_2_0_5_bounds : List (Nat × Nat) := [(11,16),(13,15),(17,10),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,7),(47,8),(53,7),(59,7),(61,6),(67,5),(71,6),(73,5)]
private theorem case_2_0_5_small : WheelWeightedCover.mass case_2_0_5_weights < 256 := by decide
private theorem case_2_0_5_cap11 : WheelWeightedCover.commonBound
    case_2_0_5_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 11 16 256
    14582797983469071779237131 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap13 : WheelWeightedCover.commonBound
    case_2_0_5_weights (13,15) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 13 15 256
    796628983966076817411001617421 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap17 : WheelWeightedCover.commonBound
    case_2_0_5_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 17 10 256
    3414833655382498881393776118735716092426 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap19 : WheelWeightedCover.commonBound
    case_2_0_5_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 19 11 256
    201231777116162231857589143100421843676629511 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap23 : WheelWeightedCover.commonBound
    case_2_0_5_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 23 10 256
    576569749308211564257499777344899791622726555691058696 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap29 : WheelWeightedCover.commonBound
    case_2_0_5_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 29 9 256
    215996744353330967775842480703361445610361918196913714371592034977031 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap31 : WheelWeightedCover.commonBound
    case_2_0_5_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 31 8 256
    13912177861442484867985936829504665598629297502287107408470757398087686 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap37 : WheelWeightedCover.commonBound
    case_2_0_5_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 37 8 256
    3489071273538401542505415285053920681582501736648086241274119099489314219770370565997061 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap41 : WheelWeightedCover.commonBound
    case_2_0_5_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 41 8 256
    6433091004079939530206935609038573933031654007364758063313334255551951519744215440736527682373376 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap43 : WheelWeightedCover.commonBound
    case_2_0_5_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 43 7 256
    701560695103666939675998203581561935291095383713203582069322542807039016523241290109659292057158747141 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap47 : WheelWeightedCover.commonBound
    case_2_0_5_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 47 8 256
    4208606836200781406154720461711668358300577104377845410999885260391571360067884250397137423157943614958083573506 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap53 : WheelWeightedCover.commonBound
    case_2_0_5_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 53 7 256
    510996314506443135491422151991958829292869984289729937034044692436338620427925492711003833714554097695624785706832309480587776 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap59 : WheelWeightedCover.commonBound
    case_2_0_5_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 59 7 256
    238914796030863678347439439391154133882330223884791840055783520903493860729143770787602530543367031241518880572641815885316571801633175896576 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap61 : WheelWeightedCover.commonBound
    case_2_0_5_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 61 6 256
    238914796030863678347439439391154133882330223884791840051883065303875091520117723415362754967407358648856059280749523315568276894686118150656 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap67 : WheelWeightedCover.commonBound
    case_2_0_5_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 67 5 256
    3514843650523520792648225556129668631786373451758720412215330659725656116924196242107543747764799882175409600774383721905507235708932232466197476153708435931651 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap71 : WheelWeightedCover.commonBound
    case_2_0_5_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 71 6 256
    44226800517790269724558931974957985092380132792696358316249044909669959654326212007761087524322352030343589835317211459563961067870746745811573694081029989407006066176 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_cap73 : WheelWeightedCover.commonBound
    case_2_0_5_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_5_weights 73 5 256
    989321650119218654032279808637520735098510488784980152352610540620633810096087123007477612006059704280742716047654392625386248739754046035121692329845974174695133587666108931 (by decide) case_2_0_5_small (by decide) (by decide)
private theorem case_2_0_5_checked : WheelWeightedCover.valid
    case_2_0_5_weights case_2_0_5_fixed case_2_0_5_bounds := by
  have caps : case_2_0_5_bounds.all (WheelWeightedCover.commonBound case_2_0_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_0_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_0_5 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_0_5_weights case_2_0_5_fixed case_2_0_5_bounds a case_2_0_5_checked
  intro z membership
  simp only [case_2_0_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_0_5

private def case_2_0_6_weights : WheelWeightedCover.Points := [(1,2),(3,1),(4,1),(7,2),(9,2),(12,1),(16,2),(18,2),(19,3),(21,2),(22,2),(24,2),(28,2),(31,3),(33,3),(36,3),(37,4),(39,2),(42,3),(43,4),(46,3),(49,4),(51,4),(52,4),(54,3),(57,4),(58,4),(61,4),(63,3),(64,3),(66,2),(67,3),(72,2),(73,3),(78,2),(79,3),(81,2),(82,2),(84,1),(87,2),(88,2),(91,2),(93,2),(94,1)]
private def case_2_0_6_fixed : List (Nat × Nat) := [(3,2),(5,0),(7,6)]
private def case_2_0_6_bounds : List (Nat × Nat) := [(11,12),(13,10),(17,10),(19,8),(23,8),(29,6),(31,6),(37,6),(41,6),(43,6),(47,5),(53,5),(59,5),(61,5),(67,4),(71,4),(73,4)]
private theorem case_2_0_6_small : WheelWeightedCover.mass case_2_0_6_weights < 128 := by decide
private theorem case_2_0_6_cap11 : WheelWeightedCover.commonBound
    case_2_0_6_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 11 12 128
    13088692300360756429833 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap13 : WheelWeightedCover.commonBound
    case_2_0_6_weights (13,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 13 10 128
    156113264381998782665098122 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap17 : WheelWeightedCover.commonBound
    case_2_0_6_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 17 10 128
    46975657720870365754660827078722564 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap19 : WheelWeightedCover.commonBound
    case_2_0_6_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 19 8 128
    598858914963658746461695088162567685127 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap23 : WheelWeightedCover.commonBound
    case_2_0_6_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 23 8 128
    92244332630366995454332325888071555654109643523 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap29 : WheelWeightedCover.commonBound
    case_2_0_6_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 29 6 128
    602608041764995385539491527950648130851197370953434855948806 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap31 : WheelWeightedCover.commonBound
    case_2_0_6_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 31 6 128
    6607933280675799159673703605304453512775608212032614346040378117 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap37 : WheelWeightedCover.commonBound
    case_2_0_6_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 37 6 128
    43535122029395746244709707327145132111859067337726570048298051341656497619204 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap41 : WheelWeightedCover.commonBound
    case_2_0_6_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 41 6 128
    3916053278921932751651031894202856511724474763111334330584967832705773943304126284418 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap43 : WheelWeightedCover.commonBound
    case_2_0_6_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 43 6 128
    95734783958177891404591631228717586176236076080841461051686136722285401668025663449235972 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap47 : WheelWeightedCover.commonBound
    case_2_0_6_weights (47,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 47 5 128
    42720800073113195904393516694591236394119086502518727475529847375542831198909624175740542766874881 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap53 : WheelWeightedCover.commonBound
    case_2_0_6_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 53 5 128
    151481068260769624749429313701671584598272432908219560647304824337092375955397060392688515108741585176199430784 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap59 : WheelWeightedCover.commonBound
    case_2_0_6_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 59 5 128
    666220470393542937655479129077106497332450470116050640750824231200174950837182212531957432146375894363365805494003640107264 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap61 : WheelWeightedCover.commonBound
    case_2_0_6_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 61 5 128
    666220470393542937655479129077106497332450470115993221672095372203565553626371741081507805827215322395172419859110724419844 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap67 : WheelWeightedCover.commonBound
    case_2_0_6_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 67 4 128
    23819248870560269601759265581406688717960125873378207132640131568353731364603803621072348628081453887493228066909000455049198820418715123971 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap71 : WheelWeightedCover.commonBound
    case_2_0_6_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 71 4 128
    4596693101872502014789645832661240144404383186417769541398983334144581864401369848718380093360922738885283219606838721997668548900084084949504 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_cap73 : WheelWeightedCover.commonBound
    case_2_0_6_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_0_6_weights 73 4 128
    104748499457273232942294572313272818703593785617782456449883093320475264819094167620666012803147313122186328134172507485246806783862679572862042560790787 (by decide) case_2_0_6_small (by decide) (by decide)
private theorem case_2_0_6_checked : WheelWeightedCover.valid
    case_2_0_6_weights case_2_0_6_fixed case_2_0_6_bounds := by
  have caps : case_2_0_6_bounds.all (WheelWeightedCover.commonBound case_2_0_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_0_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_0_6 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_0_6_weights case_2_0_6_fixed case_2_0_6_bounds a case_2_0_6_checked
  intro z membership
  simp only [case_2_0_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_0_6

end WheelWeighted73
