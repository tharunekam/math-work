import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case22
private def t0 := Certificate.leaf (weights 34 643489477944359785031799339528115813678574271879138571386326234929901682371640823784757148382927989591672025288278471174758898481112542182037646475564403108224066097442095799909012186715172143699255994096875935917278909150260416363903689252864)
private def t1 := Certificate.leaf (weights 36 241200976419257178138715075537400462907402621246943007164442437520199572082822029759049181137873722770114899710114145088549981619062640569290673216383595415018585027920866073268628911006058996180435508743287582392586571517574067043495048862530010614849454080)
private def t2 := Certificate.leaf (weights 30 5429446687797362613242768574853837402455514115366061978975031810957432456342872118252170736272114966333130871235506063049233104153810608220103455566270000131048963682286947193259388759561741573879020789676579504128)
private def t3 := Certificate.split 20 t1 t2
private def t4 := Certificate.leaf (weights 25 4084661702186033648363983010294219995106529091758839653867119467702699561998462749410784177387829443982852897343755588853078844669072888353427488767625393405918004343518617690112)
private def t5 := Certificate.leaf (weights 33 25641389579110042142617038005075204808308976126922147796529439976223649495868752078413840376373523951658288856503638749195784464772506084740985225784727570009665461545611105371354507367582548927759661012457262490871050142239769183174656)
private def t6 := Certificate.leaf (weights 25 2058778323292209485291059713997841403221023142851594437079784195803035991086981597562374744143541222728688184561764663577163754042980510352428308717611749553180822484061280804864)
private def t7 := Certificate.split 20 t5 t6
private def t8 := Certificate.split 24 t4 t7
private def t9 := Certificate.split 25 t3 t8
private def t10 := Certificate.split 29 t0 t9
private def t11 := Certificate.leaf (weights 22 221385966667115568427826391014780031427017186138628558133575622887666686067575043784985242536099903228891720418529800996707139082965419903108202046915878912)
private def t12 := Certificate.leaf (weights 32 1528438454705168910815041015287068906136476159431227821250333774140248373033502359150276293832579082110741679600790346893700271003709329148765309672171800990594640064014262282282838490069815535533837818886009491692021672170258432)
private def t13 := Certificate.leaf (weights 33 25642942855452824597751453039736611805603859491791323510204190752603085706932082862610149978007437277860310159883744761552701612637219765946450804922393026287889496312734165009900804854100515057341825439222858261086769103351194694205440)
private def t14 := Certificate.split 20 t12 t13
private def t15 := Certificate.leaf (weights 29 163113223605503468031889904067714279073587977793063797256208542219518983560071176556262456507483997329916511559776027741272850941213593550875873093362058448793645109899242380196917948532291363482884051574784)
private def t16 := Certificate.split 25 t14 t15
private def t17 := Certificate.split 29 t11 t16
private def t18 := Certificate.leaf (weights 27 1149660440220375543525581624395260843749532713531913160015192645222888984160790558974875036257611120578748518003747028666473527992949926365902117579428256623559734211657671360358143386416332800)
private def t19 := Certificate.split 34 t17 t18
private def t20 := Certificate.leaf (weights 23 10912502467570432115532307993605693442937131293526495027628385945422463788088489527151086747706462070523997610696130519480763650589875652477487640334117275904778240)
private def t21 := Certificate.leaf (weights 33 76512752941789361329749243623704602801952401092955177371888960359892358505010446235924907766679539738278641286811780023859858850351911596283798929518807150163410766060804350606154450927665358614882990736259428760818659097804987351220224)
private def t22 := Certificate.split 30 t20 t21
private def t23 := Certificate.leaf (weights 30 10815497092822183960922433337491431770039917023377808786467297706893186498044995336958567424623489746241543839584915992996961502192834041375543163423485156341657016966124121724986160050349367874792952506740579008512)
private def t24 := Certificate.split 34 t22 t23
private def t25 := Certificate.split 31 t19 t24
private def t26 := Certificate.split 32 t10 t25
private def t27 := Certificate.leaf (weights 31 271811344890343325974221764418782186689130488886997392668477649012746409281553574833305968634855584510223916237582680485295109928717574392359689519609025170587857512931882263665916900741666965517978420003792991816064827392)
private def t28 := Certificate.leaf (weights 30 5429446687993322725062570295019777850501610942966038381014703201442305901643260107909497090504289560411174081181735587994600241701602034676819185715800433045387427454915216937939796684019885133225491213276856459264)
private def t29 := Certificate.leaf (weights 31 91090999847578569740726905238199422640671630855195886170346243165473201579433646761798577423980566783223018898872738648795152821026580841484452909599192788499110154035751142005670758747748333609800565582047588533263155200)
private def t30 := Certificate.split 34 t28 t29
private def t31 := Certificate.leaf (weights 19 46880301952730962802514951768823887798751867192308806626299951764022678867919415351218619813047786445627285396325056766033529267036160)
private def t32 := Certificate.leaf (weights 28 19290437787120273025115346310299842136629665455841515655631014894175549372893244095489480424660426009478341128230427432506512334638346841132601714441024822444821530315090489305831452505433410627444736)
private def t33 := Certificate.leaf (weights 34 2137202877197481671186800868750559748624345694036243986347689231191148079508236076773403712521475585203695221263386471792662851881578638628145794943773009524455530106237611006504276788623107894127793576068022461089130814474320670254568386412544)
private def t34 := Certificate.split 34 t32 t33
private def t35 := Certificate.split 31 t31 t34
private def t36 := Certificate.split 33 t30 t35
private def t37 := Certificate.leaf (weights 20 786520952394362908019504784221362576237754702102459886729339776285289292747954931591830932679614306364195395142234942026153127225694584053760)
private def t38 := Certificate.leaf (weights 34 1283670995577262238452990978719851178161817895312849698065550393821924366253178013963056290381427400229104070880585086224238349711369263351435590681068155064425882715439719848691384544493239112435127698509352686808879419450648265080132448862208)
private def t39 := Certificate.split 25 t37 t38
private def t40 := Certificate.leaf (weights 29 163113228389569202488064299599628258101729695437832286063157511815832591410238503771451198981487829785746553211553356401061968214636385085945999146103818544098149199351638230620055794633543307167205999796224)
private def t41 := Certificate.leaf (weights 33 25641389958235294394507967218938231759927452692474366774278759744122948644161223407389222967324632986928411776906258240765767950557311351950716434686419168329615020392042683545854326265687035263990450324434977405741988768004263383154688)
private def t42 := Certificate.split 31 t40 t41
private def t43 := Certificate.leaf (weights 28 19289270087892455268486314725838756641345310695616857673424733355526309078033127432791424480186044993940117696396174036632502785504354479152231980802332653280480999272423505354191225667426487795466240)
private def t44 := Certificate.split 4 t42 t43
private def t45 := Certificate.split 33 t39 t44
private def t46 := Certificate.split 30 t36 t45
private def t47 := Certificate.split 29 t27 t46
private def t48 := Certificate.split 35 t26 t47
private def t49 := Certificate.leaf (weights 27 579424963377523464345267187099309115076733803023360127136330715684491340063620526375678468816782857823140111719767257158500129971318949669380773088063393394372012501450880841441947082962247680)
private def t50 := Certificate.leaf (weights 33 25639837060647524483205465363816035279769220892704516936420211879974216975244791669061873065821053179967593840230467657836761704400766769902232491808336959935851589445274768599888021591269293588995972389470854788174245867889326351728640)
private def t51 := Certificate.split 32 t49 t50
private def t52 := Certificate.leaf (weights 34 1497047470093306892908821866625644969217452868337988568631986290225123327209540572840284711852978823818037845741305518010904989203113288887255293965891033433451378871314433930572257645990214029698328626886780050561967348203118827627724750807040)
private def t53 := Certificate.leaf (weights 36 481441525676227991595587785729723567453437519946362820956214755649925695120044731115283424982622320373225391232099190400691829893398100381611769427626537477205945417323535155898489517709958050176733079452251070798947232984273834861822877369655248484156112896)
private def t54 := Certificate.split 32 t52 t53
private def t55 := Certificate.split 33 t51 t54
private def t56 := Certificate.leaf (weights 19 46869211254783856369355421046778258622205596492399308638191584035908571526970024685549072027414590555881087274009696297405726253391872)
private def t57 := Certificate.leaf (weights 37 8077248347673293299037003238057624976204260847722652163216431260893845083862040389846520964994993312700884251066634750310213944818424923793820088177101286661604105380386902086909011124836526634534657359350702162698725913533951347129424451311051948777927692993511424)
private def t58 := Certificate.leaf (weights 26 34536419116110948305680561154456450609290962048932900206213784669761586758131103477550778778098797128274668454805297303922516359754613057611471557623487855603798075525174825327007899648)
private def t59 := Certificate.split 25 t57 t58
private def t60 := Certificate.split 29 t56 t59
private def t61 := Certificate.split 13 t55 t60
private def t62 := Certificate.leaf (weights 25 2058531053480527339232091673674865691471184721909428779377928222977864420757170302315483157510639222299914956718430232929616560222310584443667365869576673080845188295967926927360)
private def t63 := Certificate.leaf (weights 33 25639837818712999371786660994146502972721347682422210445340415809910608713017163467859180389787475817390887898415926699798449915234923732973406953694444895776801033179520895489277249255914955964075793720777660089261423354780495384690688)
private def t64 := Certificate.split 7 t62 t63
private def t65 := Certificate.leaf (weights 29 323620241174107298913807883986201069313369837254759066609647130906627638821908265959494967035072079363531508140742994095349328980453794087641412973138425785361537204045175399736168801510273078101051036418048)
private def t66 := Certificate.leaf (weights 28 19289269517100056807853461923707545790159894782915969553078002231599495952434453003218006019673608326704319142091209207351642156449857868386311420913859705053956400046934147802238646284573492952186880)
private def t67 := Certificate.split 32 t65 t66
private def t68 := Certificate.split 33 t64 t67
private def t69 := Certificate.leaf (weights 29 323600645602320600762109935294152246677948788751848560250199850580494569854628065080078674204208030982732501292360807868221801393972390243980718395598410997033370542277234886824109430116448514223330329395200)
private def t70 := Certificate.leaf (weights 27 579355346046079432943383235355309018638010012779559891140983804297662148386232533558920006851499713108529560260981201925408464847877095464601353919208264700771034307591509969375912117869223936)
private def t71 := Certificate.split 12 t69 t70
private def t72 := Certificate.split 13 t68 t71
private def t73 := Certificate.split 34 t61 t72
private def t74 := Certificate.leaf (weights 29 484107667991196840637181974270210019518571892027036600192480705871879340055769369084999418206190418406315463665107754718641110661041012828270696011536641342774804490077421804846014308115368154832997565136896)
private def t75 := Certificate.leaf (weights 21 25979192213319244789975408685092905278262078742496947936641617288219290430538458157217814789435064596955059899705721410422040947642862978310904754176)
private def t76 := Certificate.leaf (weights 28 14505203498744438556420217057132771070938854675209276846159788886511008110316072597352538807047039888455725765208184328462394656898085168229379365048200990679998633909235169327912581968049290713546752)
private def t77 := Certificate.leaf (weights 26 34536419113637704541666365782422428593778634747044273543818809393723768038676161464692072575508903235249799732771872336890963448146602343181269002083776979913542235007369158752867459072)
private def t78 := Certificate.split 31 t76 t77
private def t79 := Certificate.split 23 t75 t78
private def t80 := Certificate.split 33 t74 t79
private def t81 := Certificate.leaf (weights 27 579285728714636406444980233064484232292721113295352959291673749838974226830383745317364151615898930547195966324816194540601422860430546491590517881397511564818861595055654635404036262256996352)
private def t82 := Certificate.leaf (weights 29 323600645639696686695284735849856309095434969504616478802890585584809455750903148015691253505546180626312469889292492563161899315877712597811240792280270912313221906665900286367183696307563391890715735769088)
private def t83 := Certificate.leaf (weights 31 91091002540768312154035484228266647096481845494524929584971855858387961997007353320758737454475050067734065338657582878637052379685112254459942308026210739464008824153936551084421962799700715609522206070748134031717629952)
private def t84 := Certificate.leaf (weights 32 1528253425283018778963678629748511103099633263125323678515325457151220992071430042133039526572659123703600435512768037780057961187086490822475723044051754314241517494886143558015607759389920270421099779445937566717874992167534592)
private def t85 := Certificate.split 31 t83 t84
private def t86 := Certificate.split 32 t82 t85
private def t87 := Certificate.split 33 t81 t86
private def t88 := Certificate.split 34 t80 t87
private def t89 := Certificate.split 35 t73 t88
private def t90 := Certificate.split 14 t48 t89
private def cx90 : List Row := (stage .c22).model.input
private def cx89 : List Row := ((splitRow 14).flip :: cx90)
private def cx88 : List Row := ((splitRow 35).flip :: cx89)
private def cx87 : List Row := ((splitRow 34).flip :: cx88)
private def cx86 : List Row := ((splitRow 33).flip :: cx87)
private def cx85 : List Row := ((splitRow 32).flip :: cx86)
private def cx84 : List Row := ((splitRow 31).flip :: cx85)
private def cx83 : List Row := (splitRow 31 :: cx85)
private def cx82 : List Row := (splitRow 32 :: cx86)
private def cx81 : List Row := (splitRow 33 :: cx87)
private def cx80 : List Row := (splitRow 34 :: cx88)
private def cx79 : List Row := ((splitRow 33).flip :: cx80)
private def cx78 : List Row := ((splitRow 23).flip :: cx79)
private def cx77 : List Row := ((splitRow 31).flip :: cx78)
private def cx76 : List Row := (splitRow 31 :: cx78)
private def cx75 : List Row := (splitRow 23 :: cx79)
private def cx74 : List Row := (splitRow 33 :: cx80)
private def cx73 : List Row := (splitRow 35 :: cx89)
private def cx72 : List Row := ((splitRow 34).flip :: cx73)
private def cx71 : List Row := ((splitRow 13).flip :: cx72)
private def cx70 : List Row := ((splitRow 12).flip :: cx71)
private def cx69 : List Row := (splitRow 12 :: cx71)
private def cx68 : List Row := (splitRow 13 :: cx72)
private def cx67 : List Row := ((splitRow 33).flip :: cx68)
private def cx66 : List Row := ((splitRow 32).flip :: cx67)
private def cx65 : List Row := (splitRow 32 :: cx67)
private def cx64 : List Row := (splitRow 33 :: cx68)
private def cx63 : List Row := ((splitRow 7).flip :: cx64)
private def cx62 : List Row := (splitRow 7 :: cx64)
private def cx61 : List Row := (splitRow 34 :: cx73)
private def cx60 : List Row := ((splitRow 13).flip :: cx61)
private def cx59 : List Row := ((splitRow 29).flip :: cx60)
private def cx58 : List Row := ((splitRow 25).flip :: cx59)
private def cx57 : List Row := (splitRow 25 :: cx59)
private def cx56 : List Row := (splitRow 29 :: cx60)
private def cx55 : List Row := (splitRow 13 :: cx61)
private def cx54 : List Row := ((splitRow 33).flip :: cx55)
private def cx53 : List Row := ((splitRow 32).flip :: cx54)
private def cx52 : List Row := (splitRow 32 :: cx54)
private def cx51 : List Row := (splitRow 33 :: cx55)
private def cx50 : List Row := ((splitRow 32).flip :: cx51)
private def cx49 : List Row := (splitRow 32 :: cx51)
private def cx48 : List Row := (splitRow 14 :: cx90)
private def cx47 : List Row := ((splitRow 35).flip :: cx48)
private def cx46 : List Row := ((splitRow 29).flip :: cx47)
private def cx45 : List Row := ((splitRow 30).flip :: cx46)
private def cx44 : List Row := ((splitRow 33).flip :: cx45)
private def cx43 : List Row := ((splitRow 4).flip :: cx44)
private def cx42 : List Row := (splitRow 4 :: cx44)
private def cx41 : List Row := ((splitRow 31).flip :: cx42)
private def cx40 : List Row := (splitRow 31 :: cx42)
private def cx39 : List Row := (splitRow 33 :: cx45)
private def cx38 : List Row := ((splitRow 25).flip :: cx39)
private def cx37 : List Row := (splitRow 25 :: cx39)
private def cx36 : List Row := (splitRow 30 :: cx46)
private def cx35 : List Row := ((splitRow 33).flip :: cx36)
private def cx34 : List Row := ((splitRow 31).flip :: cx35)
private def cx33 : List Row := ((splitRow 34).flip :: cx34)
private def cx32 : List Row := (splitRow 34 :: cx34)
private def cx31 : List Row := (splitRow 31 :: cx35)
private def cx30 : List Row := (splitRow 33 :: cx36)
private def cx29 : List Row := ((splitRow 34).flip :: cx30)
private def cx28 : List Row := (splitRow 34 :: cx30)
private def cx27 : List Row := (splitRow 29 :: cx47)
private def cx26 : List Row := (splitRow 35 :: cx48)
private def cx25 : List Row := ((splitRow 32).flip :: cx26)
private def cx24 : List Row := ((splitRow 31).flip :: cx25)
private def cx23 : List Row := ((splitRow 34).flip :: cx24)
private def cx22 : List Row := (splitRow 34 :: cx24)
private def cx21 : List Row := ((splitRow 30).flip :: cx22)
private def cx20 : List Row := (splitRow 30 :: cx22)
private def cx19 : List Row := (splitRow 31 :: cx25)
private def cx18 : List Row := ((splitRow 34).flip :: cx19)
private def cx17 : List Row := (splitRow 34 :: cx19)
private def cx16 : List Row := ((splitRow 29).flip :: cx17)
private def cx15 : List Row := ((splitRow 25).flip :: cx16)
private def cx14 : List Row := (splitRow 25 :: cx16)
private def cx13 : List Row := ((splitRow 20).flip :: cx14)
private def cx12 : List Row := (splitRow 20 :: cx14)
private def cx11 : List Row := (splitRow 29 :: cx17)
private def cx10 : List Row := (splitRow 32 :: cx26)
private def cx9 : List Row := ((splitRow 29).flip :: cx10)
private def cx8 : List Row := ((splitRow 25).flip :: cx9)
private def cx7 : List Row := ((splitRow 24).flip :: cx8)
private def cx6 : List Row := ((splitRow 20).flip :: cx7)
private def cx5 : List Row := (splitRow 20 :: cx7)
private def cx4 : List Row := (splitRow 24 :: cx8)
private def cx3 : List Row := (splitRow 25 :: cx9)
private def cx2 : List Row := ((splitRow 20).flip :: cx3)
private def cx1 : List Row := (splitRow 20 :: cx3)
private def cx0 : List Row := (splitRow 29 :: cx10)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := by decide +kernel
private theorem v3 : check cx3 t3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := by decide +kernel
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 t8 = true := Bool.and_eq_true_iff.mpr ⟨v4,v7⟩
private theorem v9 : check cx9 t9 = true := Bool.and_eq_true_iff.mpr ⟨v3,v8⟩
private theorem v10 : check cx10 t10 = true := Bool.and_eq_true_iff.mpr ⟨v0,v9⟩
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := Bool.and_eq_true_iff.mpr ⟨v12,v13⟩
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v11,v16⟩
private theorem v18 : check cx18 t18 = true := by decide +kernel
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v17,v18⟩
private theorem v20 : check cx20 t20 = true := by decide +kernel
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := Bool.and_eq_true_iff.mpr ⟨v20,v21⟩
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v22,v23⟩
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v19,v24⟩
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v10,v25⟩
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := by decide +kernel
private theorem v30 : check cx30 t30 = true := Bool.and_eq_true_iff.mpr ⟨v28,v29⟩
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v32,v33⟩
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v31,v34⟩
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v30,v35⟩
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v37,v38⟩
private theorem v40 : check cx40 t40 = true := by decide +kernel
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v40,v41⟩
private theorem v43 : check cx43 t43 = true := by decide +kernel
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v42,v43⟩
private theorem v45 : check cx45 t45 = true := Bool.and_eq_true_iff.mpr ⟨v39,v44⟩
private theorem v46 : check cx46 t46 = true := Bool.and_eq_true_iff.mpr ⟨v36,v45⟩
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v27,v46⟩
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v26,v47⟩
private theorem v49 : check cx49 t49 = true := by decide +kernel
private theorem v50 : check cx50 t50 = true := by decide +kernel
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v49,v50⟩
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := Bool.and_eq_true_iff.mpr ⟨v52,v53⟩
private theorem v55 : check cx55 t55 = true := Bool.and_eq_true_iff.mpr ⟨v51,v54⟩
private theorem v56 : check cx56 t56 = true := by decide +kernel
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v57,v58⟩
private theorem v60 : check cx60 t60 = true := Bool.and_eq_true_iff.mpr ⟨v56,v59⟩
private theorem v61 : check cx61 t61 = true := Bool.and_eq_true_iff.mpr ⟨v55,v60⟩
private theorem v62 : check cx62 t62 = true := by decide +kernel
private theorem v63 : check cx63 t63 = true := by decide +kernel
private theorem v64 : check cx64 t64 = true := Bool.and_eq_true_iff.mpr ⟨v62,v63⟩
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := by decide +kernel
private theorem v67 : check cx67 t67 = true := Bool.and_eq_true_iff.mpr ⟨v65,v66⟩
private theorem v68 : check cx68 t68 = true := Bool.and_eq_true_iff.mpr ⟨v64,v67⟩
private theorem v69 : check cx69 t69 = true := by decide +kernel
private theorem v70 : check cx70 t70 = true := by decide +kernel
private theorem v71 : check cx71 t71 = true := Bool.and_eq_true_iff.mpr ⟨v69,v70⟩
private theorem v72 : check cx72 t72 = true := Bool.and_eq_true_iff.mpr ⟨v68,v71⟩
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v61,v72⟩
private theorem v74 : check cx74 t74 = true := by decide +kernel
private theorem v75 : check cx75 t75 = true := by decide +kernel
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := by decide +kernel
private theorem v78 : check cx78 t78 = true := Bool.and_eq_true_iff.mpr ⟨v76,v77⟩
private theorem v79 : check cx79 t79 = true := Bool.and_eq_true_iff.mpr ⟨v75,v78⟩
private theorem v80 : check cx80 t80 = true := Bool.and_eq_true_iff.mpr ⟨v74,v79⟩
private theorem v81 : check cx81 t81 = true := by decide +kernel
private theorem v82 : check cx82 t82 = true := by decide +kernel
private theorem v83 : check cx83 t83 = true := by decide +kernel
private theorem v84 : check cx84 t84 = true := by decide +kernel
private theorem v85 : check cx85 t85 = true := Bool.and_eq_true_iff.mpr ⟨v83,v84⟩
private theorem v86 : check cx86 t86 = true := Bool.and_eq_true_iff.mpr ⟨v82,v85⟩
private theorem v87 : check cx87 t87 = true := Bool.and_eq_true_iff.mpr ⟨v81,v86⟩
private theorem v88 : check cx88 t88 = true := Bool.and_eq_true_iff.mpr ⟨v80,v87⟩
private theorem v89 : check cx89 t89 = true := Bool.and_eq_true_iff.mpr ⟨v73,v88⟩
private theorem v90 : check cx90 t90 = true := Bool.and_eq_true_iff.mpr ⟨v48,v89⟩
theorem reject (x : List Int) (h : Holds (stage .c22).model.input x) : False := sound t90 v90 h
end Case22

end FleetHelpers.ElevenBroadCases
