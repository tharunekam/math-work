prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_2_0_weights : WheelWeightedCover.Points := [(1,4),(4,1),(5,5),(8,3),(10,4),(11,6),(13,5),(16,4),(19,6),(20,2),(23,8),(25,9),(26,5),(29,7),(31,9),(34,7),(38,8),(40,9),(41,10),(43,10),(44,9),(46,9),(50,10),(53,10),(55,10),(58,7),(59,10),(61,7),(64,5),(65,10),(68,6),(71,8),(73,8),(74,6),(76,3),(79,6),(80,5),(83,6),(85,5),(86,3),(88,3),(89,6),(94,2),(95,5)]
private def case_0_2_0_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,0)]
private def case_0_2_0_bounds : List (Nat × Nat) := [(11,30),(13,29),(17,25),(19,22),(23,19),(29,17),(31,17),(37,15),(41,14),(43,15),(47,13),(53,12),(59,10),(61,12),(67,10),(71,10),(73,10)]
private theorem case_0_2_0_small : WheelWeightedCover.mass case_0_2_0_weights < 512 := by decide
private theorem case_0_2_0_cap11 : WheelWeightedCover.commonBound
    case_0_2_0_weights (11,30) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 11 30 512
    33494640697166431746930520604 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap13 : WheelWeightedCover.commonBound
    case_0_2_0_weights (13,29) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 13 29 512
    7155272413620311330569662943214100 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap17 : WheelWeightedCover.commonBound
    case_0_2_0_weights (17,25) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 17 25 512
    312473387646824400430437226689174956341726738 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap19 : WheelWeightedCover.commonBound
    case_0_2_0_weights (19,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 19 22 512
    11874969153392798567212242817599727508800465017366 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap23 : WheelWeightedCover.commonBound
    case_0_2_0_weights (23,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 23 19 512
    2417496447718310042370719001641662892869113054382075092404241 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap29 : WheelWeightedCover.commonBound
    case_0_2_0_weights (29,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 29 17 512
    21782105529221899905922066349708286426837469307406076075924402401427351937550 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap31 : WheelWeightedCover.commonBound
    case_0_2_0_weights (31,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 31 17 512
    13305973112467689241962564443501378341455006032080397327699372010572223768320019465 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap37 : WheelWeightedCover.commonBound
    case_0_2_0_weights (37,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 37 15 512
    273408296152428341695907157922931125980267771900348005690909552465157739186797657398106006129219590 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap41 : WheelWeightedCover.commonBound
    case_0_2_0_weights (41,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 41 14 512
    21159943656830162886065724105349953237286549232465661295921516011751956959863576638310692346222789992131335178 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap43 : WheelWeightedCover.commonBound
    case_0_2_0_weights (43,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 43 15 512
    3090341500327621848918862350330888232133455742922282963491515704295357403148113657785671515162820026911295210789389 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap47 : WheelWeightedCover.commonBound
    case_0_2_0_weights (47,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 47 13 512
    380769693694609703725046864515937966249674421783499180942908353679283514414184668366960710725468659684020995915504735905387010 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap53 : WheelWeightedCover.commonBound
    case_0_2_0_weights (53,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 53 12 512
    29073548972205045315666945160430801408130704117447751738091323581066616172141929237522563043735994692908929968778909859418593298181785610 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap59 : WheelWeightedCover.commonBound
    case_0_2_0_weights (59,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 59 10 512
    96107168264767003163007914105522717342249734592062889970987569132980406858517454746148876406571864013108115650763067054201216799319207815912759870234948274186 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap61 : WheelWeightedCover.commonBound
    case_0_2_0_weights (61,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 61 12 512
    70391635208002210484577672096698989262181267208059510282170293220181132902204061682000702659988904763163016751078840400176798314169371258034130598732068389128199 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap67 : WheelWeightedCover.commonBound
    case_0_2_0_weights (67,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 67 10 512
    1267568307562560093083424880896696709516957508028451137318435625906035047219061700139653386893289921851209191665007896408581624751161054438096999257383226222358325721134427804672 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap71 : WheelWeightedCover.commonBound
    case_0_2_0_weights (71,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 71 10 512
    101978495888387590510961028741498857343978588120547637282744411852913109399318677824980900574577409741716673076355222420783644843992806688059601714455291203943557244130467555553008683016 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap73 : WheelWeightedCover.commonBound
    case_0_2_0_weights (73,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 73 10 512
    18249762572467276762952276933762194041071771372972827842864407354341512521747818945342329070250386173691978980011050705597977239142175771745531820812716872385593752716569393978967690208585192456 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_checked : WheelWeightedCover.valid
    case_0_2_0_weights case_0_2_0_fixed case_0_2_0_bounds := by
  have caps : case_0_2_0_bounds.all (WheelWeightedCover.commonBound case_0_2_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_0 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_0_weights case_0_2_0_fixed case_0_2_0_bounds a case_0_2_0_checked
  intro z membership
  simp only [case_0_2_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_0

private def case_0_2_1_weights : WheelWeightedCover.Points := [(4,22),(5,6),(10,26),(11,18),(13,19),(14,18),(16,26),(19,20),(20,27),(23,15),(25,29),(26,36),(28,35),(31,30),(34,42),(35,18),(38,33),(40,42),(41,27),(44,40),(46,42),(49,42),(53,36),(55,33),(56,42),(58,42),(59,36),(61,34),(65,29),(68,33),(70,24),(73,24),(74,32),(76,36),(79,15),(80,23),(83,16),(86,22),(88,33),(89,16),(91,15),(94,24),(95,4)]
private def case_0_2_1_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,1)]
private def case_0_2_1_bounds : List (Nat × Nat) := [(11,127),(13,116),(17,104),(19,94),(23,83),(29,69),(31,71),(37,64),(41,61),(43,62),(47,60),(53,51),(59,42),(61,51),(67,42),(71,42),(73,42)]
private theorem case_0_2_1_small : WheelWeightedCover.mass case_0_2_1_weights < 2048 := by decide
private theorem case_0_2_1_cap11 : WheelWeightedCover.commonBound
    case_0_2_1_weights (11,127) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 11 127 2048
    118197667901082375185117674261944444 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap13 : WheelWeightedCover.commonBound
    case_0_2_1_weights (13,116) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 13 116 2048
    337746350534858317250055639684063703562339 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap17 : WheelWeightedCover.commonBound
    case_0_2_1_weights (17,104) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 17 104 2048
    2493019559527324118348757323680571173357893254375358539 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap19 : WheelWeightedCover.commonBound
    case_0_2_1_weights (19,94) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 19 94 2048
    26527234610629233000019065676136522561408810382258620934006877 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap23 : WheelWeightedCover.commonBound
    case_0_2_1_weights (23,83) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 23 83 2048
    339372743886718816761751369604017963381259448284646198411713693652470513721 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap29 : WheelWeightedCover.commonBound
    case_0_2_1_weights (29,69) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 29 69 2048
    29735131987107350578461257746821411055829117117993294554470978741040504581215868311097573517354 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap31 : WheelWeightedCover.commonBound
    case_0_2_1_weights (31,71) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 31 71 2048
    74382581585334812076082409952033987088712495010407040750636821001932375214294767814553440883641991198 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap37 : WheelWeightedCover.commonBound
    case_0_2_1_weights (37,64) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 37 64 2048
    3874794905902263942828245772113539807800631075502397384701099305778556104476845628329387569927164927918329858415315191840 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap41 : WheelWeightedCover.commonBound
    case_0_2_1_weights (41,61) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 41 61 2048
    119278896398453377086966093247498798990857395484449643525653784252850172418129077686735802099611215583931858336695802145756400647700507 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap43 : WheelWeightedCover.commonBound
    case_0_2_1_weights (43,62) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 43 62 2048
    157161838868670319658074541897542619228870552285656551695569096835613167406989571066261083466415969419119923122742645733289527601763794966 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap47 : WheelWeightedCover.commonBound
    case_0_2_1_weights (47,60) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 47 60 2048
    8798876701163744510081024430251961580234656953562496628836313660525233023119607147955504320027770342941130371066717098535616178424506449785407206640853016 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap53 : WheelWeightedCover.commonBound
    case_0_2_1_weights (53,51) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 53 51 2048
    75581751757124575183160996408727059178503489130595703104641297976219824559234744008168252583260704111314912376562182662226660052864514744138979738080130524392718372 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap59 : WheelWeightedCover.commonBound
    case_0_2_1_weights (59,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 59 42 2048
    47905637911006336907928810633088230022274869030866838724944339332235409546811781245673212092609519678047772727171898872844667385578667286113795181576667348722324898447564335647525178058343448612 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap61 : WheelWeightedCover.commonBound
    case_0_2_1_weights (61,51) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 61 51 2048
    84142811101923308606902003846900857930454262714636323479160620829251675291536505915711203865482622319723321971520062663644658574110568327146960172830789478975990854495232556860483197391309438451746 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap67 : WheelWeightedCover.commonBound
    case_0_2_1_weights (67,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 67 42 2048
    4998559863436509113622177448371901389704049820448391439504822939920930437464798117605759327469814818642923402629758713479241180729373637630888705065304683124702489838160671472003945427459853941195466587021321558886400 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap71 : WheelWeightedCover.commonBound
    case_0_2_1_weights (71,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 71 42 2048
    149041785720556865418921750663903788765576302300007375689114765718869571391335877778292055627825447083661923128716705180738434246380268879000184765754493943987726840841371174974464783615253302361766456945071996330258930825444460593152 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_cap73 : WheelWeightedCover.commonBound
    case_0_2_1_weights (73,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_1_weights 73 42 2048
    149041785720556865418921750663903788765576302300007375689114765718869571391335877778292055627825447083661923128716705180738434246380268879000184765754493825069279546466356140194441997642978448457194894017785359346898809265355036360728 (by decide) case_0_2_1_small (by decide) (by decide)
private theorem case_0_2_1_checked : WheelWeightedCover.valid
    case_0_2_1_weights case_0_2_1_fixed case_0_2_1_bounds := by
  have caps : case_0_2_1_bounds.all (WheelWeightedCover.commonBound case_0_2_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_1 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_1_weights case_0_2_1_fixed case_0_2_1_bounds a case_0_2_1_checked
  intro z membership
  simp only [case_0_2_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_1

private def case_0_2_2_weights : WheelWeightedCover.Points := [(1,4),(4,3),(5,2),(8,2),(10,4),(11,3),(13,4),(14,2),(19,4),(20,2),(25,5),(26,3),(28,5),(29,4),(31,6),(34,5),(35,4),(38,2),(40,6),(41,4),(43,6),(46,6),(49,6),(50,2),(53,2),(55,5),(56,4),(59,2),(61,5),(64,4),(68,2),(70,4),(71,2),(73,4),(74,2),(76,3),(80,2),(83,2),(85,4),(88,3),(89,1),(91,4),(94,3),(95,1)]
private def case_0_2_2_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,2)]
private def case_0_2_2_bounds : List (Nat × Nat) := [(11,17),(13,14),(17,12),(19,11),(23,10),(29,9),(31,9),(37,8),(41,8),(43,8),(47,7),(53,7),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_0_2_2_small : WheelWeightedCover.mass case_0_2_2_weights < 256 := by decide
private theorem case_0_2_2_cap11 : WheelWeightedCover.commonBound
    case_0_2_2_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 11 17 256
    15782445019317764728294923 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap13 : WheelWeightedCover.commonBound
    case_0_2_2_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 13 14 256
    874310920930910816323599273483 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap17 : WheelWeightedCover.commonBound
    case_0_2_2_weights (17,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 17 12 256
    691240259395527338142360607297104381963 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap19 : WheelWeightedCover.commonBound
    case_0_2_2_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 19 11 256
    156717739292632608903467700713390182156994058 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap23 : WheelWeightedCover.commonBound
    case_0_2_2_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 23 10 256
    574699021481309701536311040746254530525523636057147398 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap29 : WheelWeightedCover.commonBound
    case_0_2_2_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 29 9 256
    135645533939337004484654382953194198868653703117995850624864761612548 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap31 : WheelWeightedCover.commonBound
    case_0_2_2_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 31 9 256
    8889638122087958643412559631051657936318041559481125248195498616910317318 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap37 : WheelWeightedCover.commonBound
    case_0_2_2_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 37 8 256
    1997116859635289191727147650953943874080443786494791319746648150333477153071781686478338 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap41 : WheelWeightedCover.commonBound
    case_0_2_2_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 41 8 256
    12832674799408471992692418834215912410769180970197800160310273031418285609290654593292121001035268 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap43 : WheelWeightedCover.commonBound
    case_0_2_2_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 43 8 256
    562140524230961220392844850718584151537914329250807761054187012433649883334867563248482929887590679558 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap47 : WheelWeightedCover.commonBound
    case_0_2_2_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 47 7 256
    3607398318277783479523887198988452926396842658001000551442352730145185749317327569030711088614936569774462076163 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap53 : WheelWeightedCover.commonBound
    case_0_2_2_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 53 7 256
    5225021241298840721681826587979545273822853602696397354342194430115681498522917360150293244209684520997678496192955483138 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap59 : WheelWeightedCover.commonBound
    case_0_2_2_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 59 7 256
    2921551052662259300575042372840995520649629152438804261812075593857495750415900586102064040452751912023717231786042647723489059963995138 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap61 : WheelWeightedCover.commonBound
    case_0_2_2_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 61 6 256
    24388663470894741969928028932801484604656443639199239554388281993077868451584014804810942983456870583219461006689655196061520978576523567039493 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap67 : WheelWeightedCover.commonBound
    case_0_2_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 67 6 256
    53631235715632921466237050903237766674103136125179852565696518114162352715085612773100673680986248666569415793257322568758891669504178763559633363866224128 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap71 : WheelWeightedCover.commonBound
    case_0_2_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 71 6 256
    15095964871479359346029333906660338561854175183678664345706757760177721209128774760786702153764972430418221640786120013477272879497059381787119766254786505673694823842818 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_cap73 : WheelWeightedCover.commonBound
    case_0_2_2_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_2_weights 73 6 256
    1947364726380108531693705279372654010711317840036896163674324383485937292353908987028883585444726261411650029656530858037536022588269622683560835633293465298682893511427588 (by decide) case_0_2_2_small (by decide) (by decide)
private theorem case_0_2_2_checked : WheelWeightedCover.valid
    case_0_2_2_weights case_0_2_2_fixed case_0_2_2_bounds := by
  have caps : case_0_2_2_bounds.all (WheelWeightedCover.commonBound case_0_2_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_2 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_2_weights case_0_2_2_fixed case_0_2_2_bounds a case_0_2_2_checked
  intro z membership
  simp only [case_0_2_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_2

private def case_0_2_3_weights : WheelWeightedCover.Points := [(1,2),(4,3),(5,2),(8,2),(11,2),(13,3),(14,3),(16,3),(19,3),(20,3),(23,3),(25,4),(26,3),(28,4),(29,3),(34,5),(35,4),(40,2),(41,4),(43,4),(44,5),(46,5),(49,5),(50,5),(53,3),(55,5),(56,4),(58,5),(61,4),(64,4),(65,3),(68,2),(70,4),(71,2),(74,3),(76,4),(79,3),(83,2),(85,3),(86,2),(88,3),(89,2),(91,2),(95,1)]
private def case_0_2_3_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,3)]
private def case_0_2_3_bounds : List (Nat × Nat) := [(11,17),(13,13),(17,10),(19,10),(23,9),(29,8),(31,8),(37,8),(41,8),(43,7),(47,7),(53,7),(59,6),(61,6),(67,5),(71,6),(73,5)]
private theorem case_0_2_3_small : WheelWeightedCover.mass case_0_2_3_weights < 256 := by decide
private theorem case_0_2_3_cap11 : WheelWeightedCover.commonBound
    case_0_2_3_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 11 17 256
    13355129551297388511039503 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap13 : WheelWeightedCover.commonBound
    case_0_2_3_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 13 13 256
    637861955538655418421772553483 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap17 : WheelWeightedCover.commonBound
    case_0_2_3_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 17 10 256
    2731594827732643341047174772704338905098 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap19 : WheelWeightedCover.commonBound
    case_0_2_3_weights (19,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 19 10 256
    89902274376569641553568913412162938038520328 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap23 : WheelWeightedCover.commonBound
    case_0_2_3_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 23 9 256
    385007812386665143634815606274388918791756601348195848 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap29 : WheelWeightedCover.commonBound
    case_0_2_3_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 29 8 256
    162500166714231515037899667827989186659239120549678261281391051408648 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap31 : WheelWeightedCover.commonBound
    case_0_2_3_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 31 8 256
    7102005570301356847185545584136339611205923221435367925137305454904672768 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap37 : WheelWeightedCover.commonBound
    case_0_2_3_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 37 8 256
    7823913993428739166292604967016284969491609830660265404795471467930175225651007848963 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap41 : WheelWeightedCover.commonBound
    case_0_2_3_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 41 8 256
    4272071849584263602940119530443663691784330264823133147654705230304224989966926883310247614874628 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap43 : WheelWeightedCover.commonBound
    case_0_2_3_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 43 7 256
    422147933831266484822668632440990547417734132302878492802387617758814600792120344674101676916649166598 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap47 : WheelWeightedCover.commonBound
    case_0_2_3_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 47 7 256
    3006198867539217823380174829010479602373366447648454533993018074164590496749596912709881288918948708233804841728 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap53 : WheelWeightedCover.commonBound
    case_0_2_3_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 53 7 256
    12961683961372108401079978433001633829733832863023268022625927555520926998860000004562266588189930515557228468928971604483 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap59 : WheelWeightedCover.commonBound
    case_0_2_3_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 59 6 256
    238173434728280451126210300863368347213548878665169875589548927381046736050668094864894174380661769321969623750920901885884553144180001735168 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap61 : WheelWeightedCover.commonBound
    case_0_2_3_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 61 6 256
    238173434728280451126210300863368347213548878665169875092233279290036151523621669365018759011717021589218982110380187844181516824917586215428 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap67 : WheelWeightedCover.commonBound
    case_0_2_3_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 67 5 256
    10350827725112355714568158071830119899932573573952239399240398558202853650098849666314848001220989581690282933290768293719418646558215359915709786660949459968 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap71 : WheelWeightedCover.commonBound
    case_0_2_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 71 6 256
    15095964871489656542518730629453440482875102065811922816144584819724395911168863452084085917818514177746077581006629946455770262640967380481200376940022618468698736820738 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap73 : WheelWeightedCover.commonBound
    case_0_2_3_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 73 5 256
    1947364726380118828890194676095447112632338766919029422144762210545483967055949075720180969208779803158977885596751441529180971212981362281120039270572411021449997391496448 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_checked : WheelWeightedCover.valid
    case_0_2_3_weights case_0_2_3_fixed case_0_2_3_bounds := by
  have caps : case_0_2_3_bounds.all (WheelWeightedCover.commonBound case_0_2_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_3 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_3_weights case_0_2_3_fixed case_0_2_3_bounds a case_0_2_3_checked
  intro z membership
  simp only [case_0_2_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_3

private def case_0_2_4_weights : WheelWeightedCover.Points := [(1,2),(5,1),(8,3),(10,3),(13,3),(14,3),(16,2),(19,3),(20,3),(23,3),(26,4),(28,4),(29,4),(31,4),(34,5),(35,5),(38,4),(40,6),(41,6),(43,5),(44,5),(49,6),(50,6),(55,5),(56,5),(58,6),(59,6),(61,5),(64,5),(65,5),(68,4),(70,4),(71,4),(73,4),(76,3),(79,4),(80,3),(83,2),(85,3),(86,3),(89,3),(91,3),(94,1)]
private def case_0_2_4_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,4)]
private def case_0_2_4_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,12),(29,10),(31,10),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,7),(73,6)]
private theorem case_0_2_4_small : WheelWeightedCover.mass case_0_2_4_weights < 256 := by decide
private theorem case_0_2_4_cap11 : WheelWeightedCover.commonBound
    case_0_2_4_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 11 18 256
    19413926326129835308487178 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap13 : WheelWeightedCover.commonBound
    case_0_2_4_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 13 16 256
    716781837357304912457342193423 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap17 : WheelWeightedCover.commonBound
    case_0_2_4_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 17 13 256
    2732955229712455062995103024810142665228 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap19 : WheelWeightedCover.commonBound
    case_0_2_4_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 19 12 256
    134243786397252334179250523574847156268043018 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap23 : WheelWeightedCover.commonBound
    case_0_2_4_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 23 12 256
    672353643660640658948148138875026290364618733680657923 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap29 : WheelWeightedCover.commonBound
    case_0_2_4_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 29 10 256
    189565830602606848171318224792884093185001676422390135521683207292938 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap31 : WheelWeightedCover.commonBound
    case_0_2_4_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 31 10 256
    8882818097250341729317866481192969377324944619181925981943563303944258308 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap37 : WheelWeightedCover.commonBound
    case_0_2_4_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 37 9 256
    1999074705628235434414379173458708621879576849742051909693884632085100965844402374379008 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap41 : WheelWeightedCover.commonBound
    case_0_2_4_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 41 9 256
    12841214054223208767971831106076966034339819610415395147674530963161430821529503977391829788460038 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap43 : WheelWeightedCover.commonBound
    case_0_2_4_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 43 8 256
    423250103272554420422029949000643559798355920841260530044348392417636422894035652644188483640012834568 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap47 : WheelWeightedCover.commonBound
    case_0_2_4_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 47 8 256
    73571558536912939683834636082558869275486377747617275507735406440128499268181120049226354179067100218655233 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap53 : WheelWeightedCover.commonBound
    case_0_2_4_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 53 8 256
    15554020750039159507161315318185196225194820134202363321955399204531015520694394497739737583946818880980770094398367400448 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap59 : WheelWeightedCover.commonBound
    case_0_2_4_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 59 7 256
    285808264202311671022821758853048813322822539590791942161451264895913347974668950718009592588270999736007235027899944547119055337575604879878 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap61 : WheelWeightedCover.commonBound
    case_0_2_4_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 61 7 256
    73451789912233379594029006832130384104305591508301053290420999866518736324613566326369439253295676096304158559930166959214727741145661881451013 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap67 : WheelWeightedCover.commonBound
    case_0_2_4_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 67 6 256
    17229033193972148869147004412242550756953070081203535418577447829335478107964820566835887705549892968183902646620998117401004655898918777575197407517838673408 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap71 : WheelWeightedCover.commonBound
    case_0_2_4_weights (71,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 71 7 256
    15096080043689675053814990372393816090351101560915171841717643495086391823482061266631432056160599477083204156731388088712783004387707644856782376295322146568012791284228 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_cap73 : WheelWeightedCover.commonBound
    case_0_2_4_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_4_weights 73 6 256
    3879633603060948019749166881304381160389278431267350170498952894946605534113042485802825198638083177439546820188233540746518967725454696849253600251908053371930788486971908 (by decide) case_0_2_4_small (by decide) (by decide)
private theorem case_0_2_4_checked : WheelWeightedCover.valid
    case_0_2_4_weights case_0_2_4_fixed case_0_2_4_bounds := by
  have caps : case_0_2_4_bounds.all (WheelWeightedCover.commonBound case_0_2_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_4 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_4_weights case_0_2_4_fixed case_0_2_4_bounds a case_0_2_4_checked
  intro z membership
  simp only [case_0_2_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_4

private def case_0_2_5_weights : WheelWeightedCover.Points := [(1,2),(4,1),(8,1),(10,1),(11,3),(13,2),(14,1),(16,1),(20,2),(23,3),(25,3),(28,2),(29,3),(31,2),(34,2),(35,3),(38,3),(41,4),(43,4),(44,3),(46,3),(49,4),(50,3),(53,3),(55,4),(56,3),(58,3),(59,2),(64,2),(65,3),(70,2),(71,3),(73,3),(74,2),(76,2),(79,2),(80,2),(83,3),(85,3),(86,1),(88,2),(91,2),(94,1),(95,2)]
private def case_0_2_5_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,5)]
private def case_0_2_5_bounds : List (Nat × Nat) := [(11,12),(13,10),(17,8),(19,7),(23,7),(29,6),(31,6),(37,6),(41,6),(43,5),(47,6),(53,5),(59,5),(61,4),(67,4),(71,4),(73,4)]
private theorem case_0_2_5_small : WheelWeightedCover.mass case_0_2_5_weights < 128 := by decide
private theorem case_0_2_5_cap11 : WheelWeightedCover.commonBound
    case_0_2_5_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 11 12 128
    11898875047044408575244 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap13 : WheelWeightedCover.commonBound
    case_0_2_5_weights (13,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 13 10 128
    155963283273413914303529991 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap17 : WheelWeightedCover.commonBound
    case_0_2_5_weights (17,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 17 8 128
    21055052703818535777053911338271493 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap19 : WheelWeightedCover.commonBound
    case_0_2_5_weights (19,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 19 7 128
    344306682217727989992855330519127196551 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap23 : WheelWeightedCover.commonBound
    case_0_2_5_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 23 7 128
    46215561787092664021957394999217141819920990726 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap29 : WheelWeightedCover.commonBound
    case_0_2_5_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 29 6 128
    306033518002917293425934401050961695208906815283952420422406 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap31 : WheelWeightedCover.commonBound
    case_0_2_5_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 31 6 128
    64681622743770698596674873682994259146306681825035793429758338 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap37 : WheelWeightedCover.commonBound
    case_0_2_5_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 37 6 128
    21882849511214119545460171713444044412263681373825737617325098503433541943938 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap41 : WheelWeightedCover.commonBound
    case_0_2_5_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 41 6 128
    30947057221508012603052911386551098038818256855873981984833910537211997226757325444 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap43 : WheelWeightedCover.commonBound
    case_0_2_5_weights (43,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 43 5 128
    96486536227755901848988335453414501233078895855419549271836334310081801007344459471422085 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap47 : WheelWeightedCover.commonBound
    case_0_2_5_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 47 6 128
    25634468134880425404597932470556350093961870511741866750649503385649858151463418980845363595903489 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap53 : WheelWeightedCover.commonBound
    case_0_2_5_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 53 5 128
    6952167705353329505439540333160593106000798796476285363222052746005659193617729950472889564756807258276099 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap59 : WheelWeightedCover.commonBound
    case_0_2_5_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 59 5 128
    495822552563924303910535346265178401635794158172309288811958909017067158358586759118357146586223681508418138937214564827394 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap61 : WheelWeightedCover.commonBound
    case_0_2_5_weights (61,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 61 4 128
    42803404555139834636833115060362524950653693867871777659589233308404562394542424048546890843440105134599615460686454757261568 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap67 : WheelWeightedCover.commonBound
    case_0_2_5_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 67 4 128
    280559747578147063156594129679406583375565927750255424962523088660499480036226606487546060539175790458700972889303842144297333222830768384 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap71 : WheelWeightedCover.commonBound
    case_0_2_5_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 71 4 128
    6393341031327711837447658189772998723852535579553426844709808878275284409763379470042613303909684371100031046359451854752994838047426845023018205443 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_cap73 : WheelWeightedCover.commonBound
    case_0_2_5_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_5_weights 73 4 128
    1233914818992380913092393794500122680805093302845702722900944071914325458061516337551268897926123742551516543550814219666447808227981466278578102469123 (by decide) case_0_2_5_small (by decide) (by decide)
private theorem case_0_2_5_checked : WheelWeightedCover.valid
    case_0_2_5_weights case_0_2_5_fixed case_0_2_5_bounds := by
  have caps : case_0_2_5_bounds.all (WheelWeightedCover.commonBound case_0_2_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_5 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_5_weights case_0_2_5_fixed case_0_2_5_bounds a case_0_2_5_checked
  intro z membership
  simp only [case_0_2_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_5

private def case_0_2_6_weights : WheelWeightedCover.Points := [(1,1),(4,2),(5,2),(8,3),(10,3),(11,3),(14,2),(16,3),(19,3),(23,3),(25,4),(26,4),(28,4),(29,5),(31,5),(35,5),(38,5),(40,5),(43,6),(44,5),(46,6),(49,7),(50,6),(53,7),(56,7),(58,7),(59,7),(61,7),(64,7),(65,6),(68,6),(70,6),(71,5),(73,6),(74,5),(79,4),(80,4),(85,5),(86,4),(88,4),(89,4),(91,5),(94,4),(95,3)]
private def case_0_2_6_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,6)]
private def case_0_2_6_bounds : List (Nat × Nat) := [(11,23),(13,19),(17,18),(19,16),(23,14),(29,12),(31,11),(37,11),(41,11),(43,10),(47,10),(53,10),(59,9),(61,8),(67,7),(71,7),(73,7)]
private theorem case_0_2_6_small : WheelWeightedCover.mass case_0_2_6_weights < 256 := by decide
private theorem case_0_2_6_cap11 : WheelWeightedCover.commonBound
    case_0_2_6_weights (11,23) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 11 23 256
    18242798246260151275556620 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap13 : WheelWeightedCover.commonBound
    case_0_2_6_weights (13,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 13 19 256
    1271694537616179496514442760975 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap17 : WheelWeightedCover.commonBound
    case_0_2_6_weights (17,18) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 17 18 256
    3071913541286817360460209566830075841035 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap19 : WheelWeightedCover.commonBound
    case_0_2_6_weights (19,16) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 19 16 256
    245748538553918593842133052427429514203367435 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap23 : WheelWeightedCover.commonBound
    case_0_2_6_weights (23,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 23 14 256
    1055476095831227440779059194273745371479467206678218505 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap29 : WheelWeightedCover.commonBound
    case_0_2_6_weights (29,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 29 12 256
    216944972813550961648959769175809233720172015413118261835677850733580 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap31 : WheelWeightedCover.commonBound
    case_0_2_6_weights (31,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 31 11 256
    12437244638073853694490323683740591750892482044393024820133718744902534405 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap37 : WheelWeightedCover.commonBound
    case_0_2_6_weights (37,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 37 11 256
    2993690883533274326688969333674878500913465710538869249742294300253667803895785905456645 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap41 : WheelWeightedCover.commonBound
    case_0_2_6_weights (41,11) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 41 11 256
    10713603310231120291380979280234938750454333006420370360527526329240672421246261347432719385493760 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap43 : WheelWeightedCover.commonBound
    case_0_2_6_weights (43,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 43 10 256
    699930912029217556456745301018190747520865421142455756187224284289221546852175866453001431890788615690 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap47 : WheelWeightedCover.commonBound
    case_0_2_6_weights (47,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 47 10 256
    3607453362662876839873047714324039048458236140766542848348121152498087005727808998653628461541742864171281089540 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap53 : WheelWeightedCover.commonBound
    case_0_2_6_weights (53,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 53 10 256
    15564107667232797937234492030559435897462631800351267583014724892174091341614102603668891582396552764373652415587666624775 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap59 : WheelWeightedCover.commonBound
    case_0_2_6_weights (59,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 59 9 256
    333443806319431582264875812575392259163745159408130057542424017226557335212251405244072228263401743271213158140252228211777419386675884654855 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap61 : WheelWeightedCover.commonBound
    case_0_2_6_weights (61,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 61 8 256
    85693755729022344159105425064732283431976975622903434962347779630827774418251063089873107975383073976535669484674062737164827794496203608031495 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap67 : WheelWeightedCover.commonBound
    case_0_2_6_weights (67,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 67 7 256
    20688247641495686420564707673211601915915080213358982830458706513437253517808895746755746747772414201263886446300360471454186587258360620131041715540855883520 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap71 : WheelWeightedCover.commonBound
    case_0_2_6_weights (71,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 71 7 256
    22644120065529357278573023021707568336581500117153243237668018922332180269992525936303009749137401130733110689131200953749540425805527115352008516941022824439487584928005 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_cap73 : WheelWeightedCover.commonBound
    case_0_2_6_weights (73,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_6_weights 73 7 256
    4853316023837102288147762886686691748710240662250196991559212083236731108131943056606545217976540623583812630728489993329367297395678827556782213570296832490464217984402950 (by decide) case_0_2_6_small (by decide) (by decide)
private theorem case_0_2_6_checked : WheelWeightedCover.valid
    case_0_2_6_weights case_0_2_6_fixed case_0_2_6_bounds := by
  have caps : case_0_2_6_bounds.all (WheelWeightedCover.commonBound case_0_2_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_6 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_6_weights case_0_2_6_fixed case_0_2_6_bounds a case_0_2_6_checked
  intro z membership
  simp only [case_0_2_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_6

end WheelWeighted73
