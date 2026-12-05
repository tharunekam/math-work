import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case25
private def t0 := Certificate.leaf (weights 37 3543352057733895069068956876977544217633588877441259157875406803661453453385494597995247699649227175989758995611885400380610509286997127430672232050239677030659927418229150455663953791702219229699543361838059541947618514644775439263754541669559863036705284743548928)
private def t1 := Certificate.leaf (weights 31 91113062457288494893175813487942858622306578710314672012906835951021430876065192882940560479592925598667149593814267416198937975585713704789108546612069790445871127004078469952569789940786728841309635577553949767927611392)
private def t2 := Certificate.split 20 t0 t1
private def t3 := Certificate.leaf (weights 28 9724641720631899984870585447409241570625923838957024520334033013454580174740579772893265584277637162847739141206503887368342544569962089704405175839547057179418363352769145271126496324324667219255296)
private def t4 := Certificate.split 25 t2 t3
private def t5 := Certificate.leaf (weights 27 1149869292193957043445374316161307671531446423497464148985092383664123485787545768843020763524506415515865176053748799232125893076093828992618057544494530967122269886095414930369328605529391104)
private def t6 := Certificate.split 7 t4 t5
private def t7 := Certificate.leaf (weights 36 541523658562114615182895260724001041370477241687126814456905932494719715310349538352129698807365708848927033368809281593625277309227642296531634716413936290153379111903605259181174897786897964308843585704859192517814515851530823525976485869192844670155161600)
private def t8 := Certificate.leaf (weights 32 1528530991889770456194300155089007321438900293904662029542989451864243421711150647717305772672407388318686611331011226821284861092527072635952214588520772989475565914221262245193131575737955615054447030141109697997682586830258176)
private def t9 := Certificate.split 20 t7 t8
private def t10 := Certificate.leaf (weights 29 323679022999113049767449841980120545870265433328754912647518810229434121466984612723844850300152157356801542600622743291109684348626143220372864432445230984346588055753220784290932688886557584770803181838336)
private def t11 := Certificate.leaf (weights 27 579773066931565995547020790620403673772500533561454559245673870236694005279026612396911975349660561765704320954674766897056028634663166183516942145670318002499956362920890037858135570340921344)
private def t12 := Certificate.leaf (weights 30 2737900899104930994281713429728098782971816934063593439562765685056272309326275963316132491153082496088466173434910000241316494300870605503877522850683081208297531211143053687568984533465555822320114428723012313088)
private def t13 := Certificate.split 20 t11 t12
private def t14 := Certificate.leaf (weights 26 34553017173934524697189759754050358187125760182078169993645249614863934349167667054850714432788760804549397564835153389383273627414037803780215318650013764390777088732198312490236387328)
private def t15 := Certificate.split 23 t13 t14
private def t16 := Certificate.split 24 t10 t15
private def t17 := Certificate.split 25 t9 t16
private def t18 := Certificate.split 32 t6 t17
private def t19 := Certificate.leaf (weights 30 6777356673428875290693968740558769267533599329847458984656929483938706353099748695200540156809627037226837306143677367003319412527741402787661969659504124957569812226645090765574989653410657302992337694233471262720)
private def t20 := Certificate.leaf (weights 26 34553017178881132844588181483312180042537802479907385142550624139111299834700168411174566266826334614127890687134415506415952104963154675796992078053701267006411515423825230093766107136)
private def t21 := Certificate.split 24 t19 t20
private def t22 := Certificate.leaf (weights 29 163152414649797300759809730715669311228373346229777355251855336795776048991763610635751576609096577124345887663808752945176478351741521607941458088186357625879299485793476778519210675856011965746992346308608)
private def t23 := Certificate.split 25 t21 t22
private def t24 := Certificate.leaf (weights 31 91107549499201330302275407876870284622711529194268757294552043555025483938041692057132052191874024651526577569936535910171235849060130766373738529479331945899034899432887340361706791898099754118848385305965030339178950656)
private def t25 := Certificate.leaf (weights 30 5430433124256218109463427644179381867740594088843375588512146594391517718831628249606772982919440314789341796469299849673702294958807135096642383037575886353336793926733151093281066994416537028740047213766176161792)
private def t26 := Certificate.split 24 t24 t25
private def t27 := Certificate.split 29 t23 t26
private def t28 := Certificate.leaf (weights 31 181481514521344342479945913411182024383969906845611437446647553721790592997902059425423153142889258697459368187772766480696663818637767337919009462742943773832156869314765186923550438272414315908501556217648274512000614400)
private def t29 := Certificate.leaf (weights 27 579703432661799404058350263340490659108373921455173190112508559062045016604316175372035400280785201380748630014850378712676289297173564040911596171430723391020558108406433060545887150079483904)
private def t30 := Certificate.split 32 t28 t29
private def t31 := Certificate.leaf (weights 30 5430432882682474686484750444631324506149838799183400872690853378274877790252269144984249651882053131373839408508791700318479616711495540143565028829402064442097480661620594245965114746648297616153168201105853661184)
private def t32 := Certificate.split 31 t30 t31
private def t33 := Certificate.leaf (weights 26 34544718147248710262109920333244139943965853265451239542670102765123930380975678979307948130375108780571143898118245549753539264353782997841417576891436938274149977405186112392079089664)
private def t34 := Certificate.split 25 t32 t33
private def t35 := Certificate.split 34 t27 t34
private def t36 := Certificate.split 35 t18 t35
private def t37 := Certificate.leaf (weights 31 91096515497540362349485125913676634759608944717122822117388489570682446399194159919810480955606961968354824818824718346613013534339354395601516191272423051890897224671359142047769926949346821971841420726893487084246433792)
private def t38 := Certificate.leaf (weights 30 2736914543183721915173990338992974175239113276634098723927543771224227383973516548383297317023052377454963465256024852268987072178892584625544964727199560701722106330832351785962303307333570075832382684561431080960)
private def t39 := Certificate.leaf (weights 32 3044569449379743400477855810545127729288134683296593240726777391580692731341098386698381090879219310576577267587906505844133386651213931484771001105114479098853749257138878298583593599968502542594912228936902146150124228941217792)
private def t40 := Certificate.split 25 t38 t39
private def t41 := Certificate.split 32 t37 t40
private def t42 := Certificate.leaf (weights 34 1923852411406898852889981350631058509759870797672407900264395946029382504052962827605539078902371595843818289493659600572805217378152392343838753146312458025224928201437229986021169326686777586969945330077233476639758689217627360718018024898560)
private def t43 := Certificate.leaf (weights 29 323659432214896036706873757967595059594156612895042883588744135805439940143433469420844308519843436764126471727706676234227974294408257585541561007514081070453306288063178511254515345174493888470279929217024)
private def t44 := Certificate.split 32 t42 t43
private def t45 := Certificate.leaf (weights 33 89234085432128523312179832810874355236349692878324369961986562367376196753827698722602274198597393446532680013180707690005790965671450076626221937700149437650776424518866056857854844899539720343830881163695791751475823808566002905579520)
private def t46 := Certificate.leaf (weights 33 51080953313838465650653462468659243207126286921013188564769659217763469122419313493229203449200837096653791243257923656054945834053120507164209819247812854291539036467264442882952908691299018789735384107137952678731334143140159694077952)
private def t47 := Certificate.leaf (weights 28 9724642005923656281774679691680964600603715919884991111857632134570861461146906821117533454846430942919220498671696862510355375119731451040795919168691749715268143926019981876109114699946735586779136)
private def t48 := Certificate.split 34 t46 t47
private def t49 := Certificate.split 31 t45 t48
private def t50 := Certificate.split 29 t44 t49
private def t51 := Certificate.split 35 t41 t50
private def t52 := Certificate.split 28 t36 t51
private def t53 := Certificate.leaf (weights 31 45934354778110320977557141647782236483839184924596827071459051675034511340564792785240266601074279881078623740400509037708723750964317863527771998513203479000420499277505503190488344272313111137096482865617536281787518976)
private def t54 := Certificate.leaf (weights 26 34557167707020677689563675941471860276401778733590369466355094344346198523576889505594369600672031145930454359453225643607440468713527258769702186917053640533268594155625310565806645248)
private def t55 := Certificate.split 7 t53 t54
private def t56 := Certificate.leaf (weights 30 4084166931407472627528876603734180676914518359841441281233162341091081007205404037431792272683853487659902412028193101219474959906131731305910282754553535605064592805045763105194164426179914591575348810067543601152)
private def t57 := Certificate.split 28 t55 t56
private def t58 := Certificate.leaf (weights 19 46924664649988384682931501269696632094760874117376486376315561869132382742662127673050944519922858574352937788894038370626544771014656)
private def t59 := Certificate.leaf (weights 27 294620511458247482451062542823852956125222244881925536884945887094882051315412606238929003179022949153498413976850089979037000874011092659522944484342703063866061517064690127091857736385699840)
private def t60 := Certificate.leaf (weights 29 163191610522539719967055564795444080724904704144606810875385816575999288617440801861032779711086585422501987776261881394792717718482271733194163376021160075209992408708784544447875040509073259364784667631616)
private def t61 := Certificate.split 7 t59 t60
private def t62 := Certificate.split 11 t58 t61
private def t63 := Certificate.split 14 t57 t62
private def t64 := Certificate.leaf (weights 36 301290448031703639869160827769309809239951730152849594620283388751294241030036597689004213959631751791172085996527982121661169830714325942167990276765310444858249074156391152619646636411218020802822199364830682527867610148937046396355352291611717039246368768)
private def t65 := Certificate.leaf (weights 27 579703432649350859824951181153950443220539171335495147402062522146059859131587671058797147593297977892673865684976145462914848132945890407456810720808738051157842327957105843487848326110388224)
private def t66 := Certificate.split 7 t64 t65
private def t67 := Certificate.leaf (weights 29 644732263560840814529816476045413065934478556760008718370050918811028089456633988994583937942889998091594541399823090119943645333027334634612142665294307241907710531591598743668319366333136756086756687773696)
private def t68 := Certificate.split 25 t66 t67
private def t69 := Certificate.split 32 t63 t68
private def t70 := Certificate.leaf (weights 34 430243231729196350372112229552938291707772706870137667857503939631212497257981764689566350250906582910227650158742020574817069619215780883049724767440507024634473261154528458090517458663994317179113977467036500788019723123204243072251332677632)
private def t71 := Certificate.leaf (weights 27 579633832322623646676799796872424806489530774955631051781086286125667378648056111159289206806290490455510224565151981929773389985201621446193156844198805351080561877066302797014157941803065344)
private def t72 := Certificate.split 25 t70 t71
private def t73 := Certificate.leaf (weights 27 579564214999478637508782891526310841960403859792366832930923879016611792781728438907980326521767712389766516927069776397144686527352787588457116693646620070964860005308442019219503318669729792)
private def t74 := Certificate.split 32 t72 t73
private def t75 := Certificate.split 16 t69 t74
private def t76 := Certificate.leaf (weights 27 1149938943518231609722271023391818794853344336382617151471046738098403897402076323225166212762609390896782966302433749551395241156118425356379673103072952009851627853236381509682520630268821504)
private def t77 := Certificate.leaf (weights 29 484205636091614206080367319421101275915711375124065810420546491951757200027530963890179284977517512262046800080984385942281277856583691754409795240416549088159261606518458979591950797163335633753761818632192)
private def t78 := Certificate.split 32 t76 t77
private def t79 := Certificate.leaf (weights 25 2059273044390105839273784520726310207745277549531202780719740697927523762595270071594386086637554723540862903157357810109723259709576282299067267442834299004722301556264133476352)
private def t80 := Certificate.leaf (weights 22 436068016232941929644730267047376072342247210460107716050662780651271896547713152278039701251020152508700609976120837426155453852066648829453561562543431680)
private def t81 := Certificate.split 25 t79 t80
private def t82 := Certificate.split 26 t78 t81
private def t83 := Certificate.leaf (weights 24 183110898684809254759053528889177831747535107972632161528271652677985645213602813959755386339521987221076027763008963328675975038089538072388291739525742414324030905536512)
private def t84 := Certificate.leaf (weights 21 13204997146542629159125595522414457730896749494582980839070381034042067364822317273637857464800248460482227211839779918622881216935781676701511069696)
private def t85 := Certificate.leaf (weights 25 4085403814422618091915595763038267100618646851621092233531563111282528636076400236205421097127509693170607216126705216709235510647823476668341777051412607166890512634732942999552)
private def t86 := Certificate.split 25 t84 t85
private def t87 := Certificate.split 32 t83 t86
private def t88 := Certificate.split 33 t82 t87
private def t89 := Certificate.split 34 t75 t88
private def t90 := Certificate.leaf (weights 33 51077846001699276462272258568743655291164407742272616057751968960140859968281579212451137857017037161976219587068276035715741551807218849517585231151662801036977624285682310153898350103340013361352830482862297409596467127836731462680576)
private def t91 := Certificate.leaf (weights 33 63796074215584937951410900935716836105243157838945061168465450197554395466148736991763110629311922742554900769136894947171924938723306742907352532816693431461469680822679869233017383916249394572195082613217662009866470792837574307127296)
private def t92 := Certificate.split 29 t90 t91
private def t93 := Certificate.leaf (weights 22 436015654829210115454112408481061898070994906479719445353641243938516658945032652651428721540170705185993848145442145455394347221711125540505055538144354304)
private def t94 := Certificate.leaf (weights 29 484186050134679222413017772146498688198644895216353131171108939201170744685718001516087311358258215637911850602796317080659269840820573120368466109356074362996377574579683800135572050955216284351495434952704)
private def t95 := Certificate.split 34 t93 t94
private def t96 := Certificate.leaf (weights 35 28697025962146258485363331610435933028644215256579883937762021629214789509966768641024761239255521021402928241747143842246714148677197836864765944360310481728990887456244499963489734505367791414246381316863583836773634486209690213794689109196414238720)
private def t97 := Certificate.leaf (weights 29 323698623316421697492781900283477669509579825821897654901589234453741983735109252235751760475378905834609941866857627897563905936010493070636570328663864122029263228565990979555453611804820627854228344291328)
private def t98 := Certificate.leaf (weights 26 34557167707020738072962480115687766594096047374985274954539720951405668638554479979024340276105879756758331419430296238614557390269951369875221770942806077318048010243275197683546996736)
private def t99 := Certificate.leaf (weights 32 1528716111779654405658847718502441947521648721188550809449256512394406673890899019251126041074998068038420920447354480902084799050077867271901485326676212468336333409426362187646997687922759364163180414303224962061374663635779584)
private def t100 := Certificate.split 7 t98 t99
private def t101 := Certificate.split 28 t97 t100
private def t102 := Certificate.leaf (weights 32 770558054544308235591790051024850981005151566971931197227121628064427546483487773283454064166338248577091634245194518058575848746461500236286962069175823718476773558814271491836060653234290060563744024347459223009015462990192640)
private def t103 := Certificate.leaf (weights 24 62388320020574382515346597252112474441629722059550464277316967043177520699826912648976069607883784242369531462916889270218063170105755421012189698578723408983073956569088)
private def t104 := Certificate.leaf (weights 27 579773066985509702641691326960737343132946093216252445521977379049857803733698328865579389664929380662942856762949648032522631702494583589039482312929061528571934843232707035895361717187649536)
private def t105 := Certificate.split 11 t103 t104
private def t106 := Certificate.split 13 t102 t105
private def t107 := Certificate.split 14 t101 t106
private def t108 := Certificate.split 31 t96 t107
private def t109 := Certificate.split 29 t95 t108
private def t110 := Certificate.split 33 t92 t109
private def t111 := Certificate.split 35 t89 t110
private def t112 := Certificate.split 12 t52 t111
private def cx112 : List Row := (stage .c25).model.input
private def cx111 : List Row := ((splitRow 12).flip :: cx112)
private def cx110 : List Row := ((splitRow 35).flip :: cx111)
private def cx109 : List Row := ((splitRow 33).flip :: cx110)
private def cx108 : List Row := ((splitRow 29).flip :: cx109)
private def cx107 : List Row := ((splitRow 31).flip :: cx108)
private def cx106 : List Row := ((splitRow 14).flip :: cx107)
private def cx105 : List Row := ((splitRow 13).flip :: cx106)
private def cx104 : List Row := ((splitRow 11).flip :: cx105)
private def cx103 : List Row := (splitRow 11 :: cx105)
private def cx102 : List Row := (splitRow 13 :: cx106)
private def cx101 : List Row := (splitRow 14 :: cx107)
private def cx100 : List Row := ((splitRow 28).flip :: cx101)
private def cx99 : List Row := ((splitRow 7).flip :: cx100)
private def cx98 : List Row := (splitRow 7 :: cx100)
private def cx97 : List Row := (splitRow 28 :: cx101)
private def cx96 : List Row := (splitRow 31 :: cx108)
private def cx95 : List Row := (splitRow 29 :: cx109)
private def cx94 : List Row := ((splitRow 34).flip :: cx95)
private def cx93 : List Row := (splitRow 34 :: cx95)
private def cx92 : List Row := (splitRow 33 :: cx110)
private def cx91 : List Row := ((splitRow 29).flip :: cx92)
private def cx90 : List Row := (splitRow 29 :: cx92)
private def cx89 : List Row := (splitRow 35 :: cx111)
private def cx88 : List Row := ((splitRow 34).flip :: cx89)
private def cx87 : List Row := ((splitRow 33).flip :: cx88)
private def cx86 : List Row := ((splitRow 32).flip :: cx87)
private def cx85 : List Row := ((splitRow 25).flip :: cx86)
private def cx84 : List Row := (splitRow 25 :: cx86)
private def cx83 : List Row := (splitRow 32 :: cx87)
private def cx82 : List Row := (splitRow 33 :: cx88)
private def cx81 : List Row := ((splitRow 26).flip :: cx82)
private def cx80 : List Row := ((splitRow 25).flip :: cx81)
private def cx79 : List Row := (splitRow 25 :: cx81)
private def cx78 : List Row := (splitRow 26 :: cx82)
private def cx77 : List Row := ((splitRow 32).flip :: cx78)
private def cx76 : List Row := (splitRow 32 :: cx78)
private def cx75 : List Row := (splitRow 34 :: cx89)
private def cx74 : List Row := ((splitRow 16).flip :: cx75)
private def cx73 : List Row := ((splitRow 32).flip :: cx74)
private def cx72 : List Row := (splitRow 32 :: cx74)
private def cx71 : List Row := ((splitRow 25).flip :: cx72)
private def cx70 : List Row := (splitRow 25 :: cx72)
private def cx69 : List Row := (splitRow 16 :: cx75)
private def cx68 : List Row := ((splitRow 32).flip :: cx69)
private def cx67 : List Row := ((splitRow 25).flip :: cx68)
private def cx66 : List Row := (splitRow 25 :: cx68)
private def cx65 : List Row := ((splitRow 7).flip :: cx66)
private def cx64 : List Row := (splitRow 7 :: cx66)
private def cx63 : List Row := (splitRow 32 :: cx69)
private def cx62 : List Row := ((splitRow 14).flip :: cx63)
private def cx61 : List Row := ((splitRow 11).flip :: cx62)
private def cx60 : List Row := ((splitRow 7).flip :: cx61)
private def cx59 : List Row := (splitRow 7 :: cx61)
private def cx58 : List Row := (splitRow 11 :: cx62)
private def cx57 : List Row := (splitRow 14 :: cx63)
private def cx56 : List Row := ((splitRow 28).flip :: cx57)
private def cx55 : List Row := (splitRow 28 :: cx57)
private def cx54 : List Row := ((splitRow 7).flip :: cx55)
private def cx53 : List Row := (splitRow 7 :: cx55)
private def cx52 : List Row := (splitRow 12 :: cx112)
private def cx51 : List Row := ((splitRow 28).flip :: cx52)
private def cx50 : List Row := ((splitRow 35).flip :: cx51)
private def cx49 : List Row := ((splitRow 29).flip :: cx50)
private def cx48 : List Row := ((splitRow 31).flip :: cx49)
private def cx47 : List Row := ((splitRow 34).flip :: cx48)
private def cx46 : List Row := (splitRow 34 :: cx48)
private def cx45 : List Row := (splitRow 31 :: cx49)
private def cx44 : List Row := (splitRow 29 :: cx50)
private def cx43 : List Row := ((splitRow 32).flip :: cx44)
private def cx42 : List Row := (splitRow 32 :: cx44)
private def cx41 : List Row := (splitRow 35 :: cx51)
private def cx40 : List Row := ((splitRow 32).flip :: cx41)
private def cx39 : List Row := ((splitRow 25).flip :: cx40)
private def cx38 : List Row := (splitRow 25 :: cx40)
private def cx37 : List Row := (splitRow 32 :: cx41)
private def cx36 : List Row := (splitRow 28 :: cx52)
private def cx35 : List Row := ((splitRow 35).flip :: cx36)
private def cx34 : List Row := ((splitRow 34).flip :: cx35)
private def cx33 : List Row := ((splitRow 25).flip :: cx34)
private def cx32 : List Row := (splitRow 25 :: cx34)
private def cx31 : List Row := ((splitRow 31).flip :: cx32)
private def cx30 : List Row := (splitRow 31 :: cx32)
private def cx29 : List Row := ((splitRow 32).flip :: cx30)
private def cx28 : List Row := (splitRow 32 :: cx30)
private def cx27 : List Row := (splitRow 34 :: cx35)
private def cx26 : List Row := ((splitRow 29).flip :: cx27)
private def cx25 : List Row := ((splitRow 24).flip :: cx26)
private def cx24 : List Row := (splitRow 24 :: cx26)
private def cx23 : List Row := (splitRow 29 :: cx27)
private def cx22 : List Row := ((splitRow 25).flip :: cx23)
private def cx21 : List Row := (splitRow 25 :: cx23)
private def cx20 : List Row := ((splitRow 24).flip :: cx21)
private def cx19 : List Row := (splitRow 24 :: cx21)
private def cx18 : List Row := (splitRow 35 :: cx36)
private def cx17 : List Row := ((splitRow 32).flip :: cx18)
private def cx16 : List Row := ((splitRow 25).flip :: cx17)
private def cx15 : List Row := ((splitRow 24).flip :: cx16)
private def cx14 : List Row := ((splitRow 23).flip :: cx15)
private def cx13 : List Row := (splitRow 23 :: cx15)
private def cx12 : List Row := ((splitRow 20).flip :: cx13)
private def cx11 : List Row := (splitRow 20 :: cx13)
private def cx10 : List Row := (splitRow 24 :: cx16)
private def cx9 : List Row := (splitRow 25 :: cx17)
private def cx8 : List Row := ((splitRow 20).flip :: cx9)
private def cx7 : List Row := (splitRow 20 :: cx9)
private def cx6 : List Row := (splitRow 32 :: cx18)
private def cx5 : List Row := ((splitRow 7).flip :: cx6)
private def cx4 : List Row := (splitRow 7 :: cx6)
private def cx3 : List Row := ((splitRow 25).flip :: cx4)
private def cx2 : List Row := (splitRow 25 :: cx4)
private def cx1 : List Row := ((splitRow 20).flip :: cx2)
private def cx0 : List Row := (splitRow 20 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := Bool.and_eq_true_iff.mpr ⟨v2,v3⟩
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 t7 = true := by decide +kernel
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v11,v12⟩
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v10,v15⟩
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v9,v16⟩
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v6,v17⟩
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := by decide +kernel
private theorem v21 : check cx21 t21 = true := Bool.and_eq_true_iff.mpr ⟨v19,v20⟩
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := Bool.and_eq_true_iff.mpr ⟨v21,v22⟩
private theorem v24 : check cx24 t24 = true := by decide +kernel
private theorem v25 : check cx25 t25 = true := by decide +kernel
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v24,v25⟩
private theorem v27 : check cx27 t27 = true := Bool.and_eq_true_iff.mpr ⟨v23,v26⟩
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := by decide +kernel
private theorem v30 : check cx30 t30 = true := Bool.and_eq_true_iff.mpr ⟨v28,v29⟩
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := Bool.and_eq_true_iff.mpr ⟨v30,v31⟩
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v32,v33⟩
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v27,v34⟩
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v18,v35⟩
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v38,v39⟩
private theorem v41 : check cx41 t41 = true := Bool.and_eq_true_iff.mpr ⟨v37,v40⟩
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := by decide +kernel
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v42,v43⟩
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v46,v47⟩
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v45,v48⟩
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v44,v49⟩
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v41,v50⟩
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v36,v51⟩
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := Bool.and_eq_true_iff.mpr ⟨v53,v54⟩
private theorem v56 : check cx56 t56 = true := by decide +kernel
private theorem v57 : check cx57 t57 = true := Bool.and_eq_true_iff.mpr ⟨v55,v56⟩
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := by decide +kernel
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := Bool.and_eq_true_iff.mpr ⟨v59,v60⟩
private theorem v62 : check cx62 t62 = true := Bool.and_eq_true_iff.mpr ⟨v58,v61⟩
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v57,v62⟩
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v64,v65⟩
private theorem v67 : check cx67 t67 = true := by decide +kernel
private theorem v68 : check cx68 t68 = true := Bool.and_eq_true_iff.mpr ⟨v66,v67⟩
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v63,v68⟩
private theorem v70 : check cx70 t70 = true := by decide +kernel
private theorem v71 : check cx71 t71 = true := by decide +kernel
private theorem v72 : check cx72 t72 = true := Bool.and_eq_true_iff.mpr ⟨v70,v71⟩
private theorem v73 : check cx73 t73 = true := by decide +kernel
private theorem v74 : check cx74 t74 = true := Bool.and_eq_true_iff.mpr ⟨v72,v73⟩
private theorem v75 : check cx75 t75 = true := Bool.and_eq_true_iff.mpr ⟨v69,v74⟩
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := by decide +kernel
private theorem v78 : check cx78 t78 = true := Bool.and_eq_true_iff.mpr ⟨v76,v77⟩
private theorem v79 : check cx79 t79 = true := by decide +kernel
private theorem v80 : check cx80 t80 = true := by decide +kernel
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v79,v80⟩
private theorem v82 : check cx82 t82 = true := Bool.and_eq_true_iff.mpr ⟨v78,v81⟩
private theorem v83 : check cx83 t83 = true := by decide +kernel
private theorem v84 : check cx84 t84 = true := by decide +kernel
private theorem v85 : check cx85 t85 = true := by decide +kernel
private theorem v86 : check cx86 t86 = true := Bool.and_eq_true_iff.mpr ⟨v84,v85⟩
private theorem v87 : check cx87 t87 = true := Bool.and_eq_true_iff.mpr ⟨v83,v86⟩
private theorem v88 : check cx88 t88 = true := Bool.and_eq_true_iff.mpr ⟨v82,v87⟩
private theorem v89 : check cx89 t89 = true := Bool.and_eq_true_iff.mpr ⟨v75,v88⟩
private theorem v90 : check cx90 t90 = true := by decide +kernel
private theorem v91 : check cx91 t91 = true := by decide +kernel
private theorem v92 : check cx92 t92 = true := Bool.and_eq_true_iff.mpr ⟨v90,v91⟩
private theorem v93 : check cx93 t93 = true := by decide +kernel
private theorem v94 : check cx94 t94 = true := by decide +kernel
private theorem v95 : check cx95 t95 = true := Bool.and_eq_true_iff.mpr ⟨v93,v94⟩
private theorem v96 : check cx96 t96 = true := by decide +kernel
private theorem v97 : check cx97 t97 = true := by decide +kernel
private theorem v98 : check cx98 t98 = true := by decide +kernel
private theorem v99 : check cx99 t99 = true := by decide +kernel
private theorem v100 : check cx100 t100 = true := Bool.and_eq_true_iff.mpr ⟨v98,v99⟩
private theorem v101 : check cx101 t101 = true := Bool.and_eq_true_iff.mpr ⟨v97,v100⟩
private theorem v102 : check cx102 t102 = true := by decide +kernel
private theorem v103 : check cx103 t103 = true := by decide +kernel
private theorem v104 : check cx104 t104 = true := by decide +kernel
private theorem v105 : check cx105 t105 = true := Bool.and_eq_true_iff.mpr ⟨v103,v104⟩
private theorem v106 : check cx106 t106 = true := Bool.and_eq_true_iff.mpr ⟨v102,v105⟩
private theorem v107 : check cx107 t107 = true := Bool.and_eq_true_iff.mpr ⟨v101,v106⟩
private theorem v108 : check cx108 t108 = true := Bool.and_eq_true_iff.mpr ⟨v96,v107⟩
private theorem v109 : check cx109 t109 = true := Bool.and_eq_true_iff.mpr ⟨v95,v108⟩
private theorem v110 : check cx110 t110 = true := Bool.and_eq_true_iff.mpr ⟨v92,v109⟩
private theorem v111 : check cx111 t111 = true := Bool.and_eq_true_iff.mpr ⟨v89,v110⟩
private theorem v112 : check cx112 t112 = true := Bool.and_eq_true_iff.mpr ⟨v52,v111⟩
theorem reject (x : List Int) (h : Holds (stage .c25).model.input x) : False := sound t112 v112 h
end Case25

end FleetHelpers.ElevenBroadCases
