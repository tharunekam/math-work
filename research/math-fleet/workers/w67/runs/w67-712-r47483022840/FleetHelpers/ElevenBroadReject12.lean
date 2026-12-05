import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case12
private def t0 := Certificate.leaf (weights 22 221647837931356002529007407347433564452191558787153127840234961180601341644202661485625393536191634709024158178107251968214118937141846767945058571306147840)
private def t1 := Certificate.leaf (weights 27 579842684304504176992302532924789914258966968687594838960566050997334679550900613623227016873340670309691834150255271111285718539753375704459648537500441527376113533045502834104397235516104704)
private def t2 := Certificate.leaf (weights 33 51085608215256355216622426509049945055896032580934764884204077265047120383099779199871602324383052605678596018505935578952865458825379085833518807188719979767535759000647780893238652899678404435597855889603447375170427774711027940229120)
private def t3 := Certificate.split 25 t1 t2
private def t4 := Certificate.split 29 t0 t3
private def t5 := Certificate.leaf (weights 34 430373460039394195408143119387239939332231865308127758350802776278343014121054382269406794847440350250868650470088508268412265799825912974755887501497087466860720218015133535137428515470636106875214567880379151931341979292248744726470326267904)
private def t6 := Certificate.leaf (weights 31 45950901729968249531751720661457799880629801172836374211246241839030810847406416688268797253666929926324281842517251213315626506429869700755125771568729065125542673406996402408909897941039451409289504797232359016698486784)
private def t7 := Certificate.split 25 t5 t6
private def t8 := Certificate.leaf (weights 29 323757409918484985171639924092299097528930678006653428268663167511475695207142569475045192691291933121891393957399376318159332121648268321761916031737805789373538165391127971020949577563029863212227464544256)
private def t9 := Certificate.split 7 t7 t8
private def t10 := Certificate.leaf (weights 36 1202214487228140381930380949973999215506012922538574126154483198227625695420230510045495226874139097189660719740272914861503408233340772248039081175989192171677378122932002771150182286630710033157633620016767758874428032718279300628706852216564465465752416256)
private def t11 := Certificate.leaf (weights 25 2060262366246609370762047420155221363931639047742477960210173901879507335914810175082501445347824293060695694052263342560516452344710567680366176822129906090446893205845469831168)
private def t12 := Certificate.split 25 t10 t11
private def t13 := Certificate.split 29 t9 t12
private def t14 := Certificate.leaf (weights 26 34557166693213361918629822572451355335906188255813663660015865595943306258013573674366539089393833297173547835004319385048821420036741184316640857820852878380768336427206465231452643328)
private def t15 := Certificate.split 33 t13 t14
private def t16 := Certificate.split 34 t4 t15
private def t17 := Certificate.leaf (weights 21 13211240645131826507134706336618404417316272482104191434232634397838801787749830302444022315641113238099512234303310271491271121356941139488385544192)
private def t18 := Certificate.leaf (weights 37 5558881677359662628322502189607586487086611857653939410708808747873896228518994000670383405606094664456093604191107025432060933623324993534197379286043881834838064066262994240868242960126257551988159817261323951079988837404042971508206716184969802456936939943735296)
private def t19 := Certificate.leaf (weights 27 1150147795491811093157179738131808633780914176399788678763793713228994661050130967400746311777934486615976372313213550329608318203791185134801293697664821853500163937439148036774154784502464512)
private def t20 := Certificate.split 7 t18 t19
private def t21 := Certificate.split 12 t17 t20
private def t22 := Certificate.leaf (weights 37 3543475060933614717926534709946765704967579577894327909588077461934537684536818999519198899561037591298407836456053008753779454493670384254622960408082145302914699640889683618970884782517336291395644371598282366929980730503856829521634101106658428297913522670583808)
private def t23 := Certificate.leaf (weights 30 4084495770242996114674479427971112287077457630460384405240959781057559723359007137272296887360378402508743713463145342655357064124420583655516296780507685691611484829352004967025293006786787797472562332472507904000)
private def t24 := Certificate.split 25 t22 t23
private def t25 := Certificate.split 18 t21 t24
private def t26 := Certificate.split 14 t16 t25
private def t27 := Certificate.leaf (weights 33 38365828622042208905612238903747180477323459591960671685343544706564663822827922190066291877532709573358433176196233842411605400055230781027171852998827327509760603255156435618754997821902697045086815895023727404756451714263644112994304)
private def t28 := Certificate.leaf (weights 31 91118578111524148078687250018875176060612980285431897120579635387782928318691319470529600230442326577978146231580497550497095353839735982997027066567505192113062061141366510410576813372708821568869379060256670847638454272)
private def t29 := Certificate.split 29 t27 t28
private def t30 := Certificate.leaf (weights 28 19296277425331768831000719997998657771654040251701330888873305674082655705411058649508323428246813770769730436513397219512087271641767520079684752435559039050162413757128481082286336463324811632852992)
private def t31 := Certificate.leaf (weights 22 436225139057042914127817163382341759504931768860091514193917967925800578448115905916223020747440237080455726375844031528851171079601811212310287265732501504)
private def t32 := Certificate.split 32 t30 t31
private def t33 := Certificate.leaf (weights 21 13214362393496072041032026412150601748785030751556040293090366461728999649147159355897835093881164438817045315454831350004209364359707733894333734912)
private def t34 := Certificate.leaf (weights 28 9728145675165468531029184886698540721770125095330127888908635380745104319586990112334788371553460157632825740600662035338389958053961855817207334369466578230981452935117149907388012296032635397873664)
private def t35 := Certificate.split 32 t33 t34
private def t36 := Certificate.split 33 t32 t35
private def t37 := Certificate.split 34 t29 t36
private def t38 := Certificate.leaf (weights 30 2737572060406561861941932697813112985549155097982528284022941651158529576632506913056544086306210286466008194343723400919566483494697897859736047807735005110669063946157867009652111917516793798627688606301773905920)
private def t39 := Certificate.leaf (weights 32 2286781541324055644919275967532924690387636395162004291907478325288635593231505600750775609872698085477914937256852221633753958510734709995385888125765582013930388800156430852537416962280704399214360529585750444841232503050092544)
private def t40 := Certificate.leaf (weights 27 579773049972494855927643696889974641878321738142170977759810297963774283757573187590170775527284467949688618512489164318693995117179866177856898328224187216407320596584566461709519835367481344)
private def t41 := Certificate.split 33 t39 t40
private def t42 := Certificate.split 34 t38 t41
private def t43 := Certificate.split 11 t37 t42
private def t44 := Certificate.split 35 t26 t43
private def t45 := Certificate.leaf (weights 32 2286688981243982878656524393614268186371353775105410269462189737455607231262375170202616912725003830577986156847846241580406769207923193718926840717780306792766553374228617123272748121150719795948158940642500018882386300458008576)
private def t46 := Certificate.leaf (weights 27 1150008526836095519092435805080391778781110367031774930577381729402400534947173146147268480927294960718004064601232830233627836029557444919979101079804276226380614304841346320467073333893021696)
private def t47 := Certificate.split 34 t45 t46
private def t48 := Certificate.leaf (weights 19 46924664648005216343138661478532084451048180508073994860282492262489349754212551874239884912477177455544379976265332156431918130274304)
private def t49 := Certificate.leaf (weights 31 91113062458274770551066375084040160294120831129203654596419663468673641613077006506022609769963143774707714825056331918780500282201921042189564118565835513883500107496305136164608706856865396146373193973612716749037256704)
private def t50 := Certificate.split 12 t48 t49
private def t51 := Certificate.split 14 t47 t50
private def t52 := Certificate.leaf (weights 29 644732244423410181863209288450925667423623271127248987478703467170803446066537667261820838139149294594504225372780864832068329620445738312585104377343754917921375042039688570723618303584892761611365819416576)
private def t53 := Certificate.leaf (weights 30 5430761882260166955578222356080004897360517537313025162408960058526371400371861356933152757475743414462667437441914894921105189967306837875240315297923677489163581345775431288725033226034596227773262144029061038080)
private def t54 := Certificate.leaf (weights 33 38364275344959128179414127867284963641710895669722026791288511260294752920799461683602891309988757022592996478209295686545793940915970241745199652670908929317101319878732291528460850516668888081554031959847622950698675299380445153615872)
private def t55 := Certificate.split 14 t53 t54
private def t56 := Certificate.split 33 t52 t55
private def t57 := Certificate.split 35 t51 t56
private def t58 := Certificate.split 13 t44 t57
private def t59 := Certificate.leaf (weights 26 68545848718412236147956224053269709106732465854251850549416407064538997122154592791051453828178286272173965348394107039374390062577603914432977420889335590284237946007914512065484570624)
private def t60 := Certificate.leaf (weights 29 644751849527121956340571156324311848929748799973459943509542251845273600597108937985047882861168939318417325476492741107972082635713864844935572713786001629185682771169125027380866623363923846368764425699328)
private def t61 := Certificate.split 14 t59 t60
private def t62 := Certificate.leaf (weights 33 51080951039456989207809011554830184880660774871204216298477812922089496206906111962503478736485397187940540045407188254704376256548459139017434487409764496962523170356809572348292980705957049770792496922067871075331907158559458737553408)
private def t63 := Certificate.split 35 t61 t62
private def t64 := Certificate.leaf (weights 36 541523647835198501462614687592618257998651912553605995506279591252247458409512794526253809775232199543700755402526687211481382264164473459205074460619317238692517515670984295426482475698314512721127562753619271611815784247073531854498325077159719754067402752)
private def t65 := Certificate.leaf (weights 31 91107546800422773345369628230553993865653744599969185304769714630289073540747694923837438085629765334400184883117313873314972168570118151933048485231138550495605395775095903201663370968301759966996911554477953533966565376)
private def t66 := Certificate.split 35 t64 t65
private def t67 := Certificate.split 27 t63 t66
private def t68 := Certificate.leaf (weights 27 1149938909525400068954515904311963628250934910728476088615068576169909279245767430095716151976494278399954639241123868492097929482822635278744038407393340208349015721883485920678248282610270208)
private def t69 := Certificate.leaf (weights 34 1070476798638091233750691619976454086553093130530981536786469588258834971683901947912727136953302284511890093572730836866335245090712460105619465960323500019177487184731127468393611101024475597542815983730647466968782635323366137820199484735488)
private def t70 := Certificate.leaf (weights 27 579912284606334296727168210066340396935644500822935120265156501417553016865401302735584642770320215221860507179229369480513294320898659083246484292376168379639333685130836079925938962200272896)
private def t71 := Certificate.split 33 t69 t70
private def t72 := Certificate.leaf (weights 33 51087163386762937362880492213502941246435209475992572815818234317438365400736068898834697070309293715614384353382931115984771743209100259884627731350945930277437248720168782986130626878553838131489745569046350533560816149990551121346560)
private def t73 := Certificate.leaf (weights 26 34565466739642422113807009414996911899713578485697286681156141371915058445502233307185056064056309888417991844626010932443741535783045185085574482131571364619043097789111638585570762752)
private def t74 := Certificate.split 33 t72 t73
private def t75 := Certificate.split 32 t71 t74
private def t76 := Certificate.leaf (weights 30 5431090480423370323380446494529634455923479005641201792241954230884742796367028802194206486090894150910987395391197516056533983270155956002261345699619141523524703695424444988659384808981377425226188252224107331584)
private def t77 := Certificate.split 18 t75 t76
private def t78 := Certificate.leaf (weights 33 152831435806421392758371783497472644178041151396059307966980673992395821665614493384128337673246923956564389488898236359254880405195467243290503154990681327432072882661952352950758030665848334321211670896389379065790613046723053317382144)
private def t79 := Certificate.leaf (weights 35 12590263304553105300511187347343741841314826620042999695102807802948855534763901572547148718685160312171819193512553497937093436029619722113656901854677918668598289025447453682717430307175320083665150677879179730215492086532733898389359337829400891392)
private def t80 := Certificate.leaf (weights 27 1150287030138101105557284208317523751024649688868978992385015246894650074312838518752132044557555438491539173499372692498050718559065500337812487874938294975212033601283723430716321454075428864)
private def t81 := Certificate.split 18 t79 t80
private def t82 := Certificate.leaf (weights 26 34565465726329767337462305034166198695598106164795074523233900712294338751146860710785826186626551937325670851599352029405308962739773278653900646420767038751159999348414623092962238464)
private def t83 := Certificate.split 12 t81 t82
private def t84 := Certificate.split 19 t78 t83
private def t85 := Certificate.leaf (weights 26 34561316210513616164270625003364892617899542285133971494174822693034830464233631281511085943798919319197690731238702280963773370101441723945301127788814118681886388400620767287779016704)
private def t86 := Certificate.leaf (weights 28 19296277425471020560847351944849707243996664146905100840584011662233553865119135537457599646444261981729724158439004309910540705644366285666162361326424348431603977427143020574503680611885479704412160)
private def t87 := Certificate.split 22 t85 t86
private def t88 := Certificate.split 23 t84 t87
private def t89 := Certificate.split 24 t77 t88
private def t90 := Certificate.split 29 t68 t89
private def t91 := Certificate.leaf (weights 29 484225231637705523756623233671434827432825698544591438482482744178339490685030164973090900119524690876740183221035408252719363617917935557472032747424099534996677157212438732180126702083551582378619647844352)
private def t92 := Certificate.leaf (weights 31 136297285797935169209197791041381112634804757516896246259514090279431630668251596920048165721892128529358804517539773925215574344418084419855623100641012451479505261885373379906252119789343287125059618221419144037055619072)
private def t93 := Certificate.split 19 t91 t92
private def t94 := Certificate.leaf (weights 25 6111781672954442830124063074210551421619741275421703914724198208056805489315565983747501644114580693553235403333089745082327107415565361164775361062103942827928537077060793851904)
private def t95 := Certificate.leaf (weights 34 643645740522045612122631097877861767070261700018019264436126963441582582116014155002181697224035726153267679123527456686740770430408405314914071807101069828785073357691658964490794810017766333689433717070387435095738162423176959434781087522816)
private def t96 := Certificate.split 9 t94 t95
private def t97 := Certificate.split 24 t93 t96
private def t98 := Certificate.split 34 t90 t97
private def t99 := Certificate.split 25 t67 t98
private def t100 := Certificate.split 20 t58 t99
private def cx100 : List Row := (stage .c12).model.input
private def cx99 : List Row := ((splitRow 20).flip :: cx100)
private def cx98 : List Row := ((splitRow 25).flip :: cx99)
private def cx97 : List Row := ((splitRow 34).flip :: cx98)
private def cx96 : List Row := ((splitRow 24).flip :: cx97)
private def cx95 : List Row := ((splitRow 9).flip :: cx96)
private def cx94 : List Row := (splitRow 9 :: cx96)
private def cx93 : List Row := (splitRow 24 :: cx97)
private def cx92 : List Row := ((splitRow 19).flip :: cx93)
private def cx91 : List Row := (splitRow 19 :: cx93)
private def cx90 : List Row := (splitRow 34 :: cx98)
private def cx89 : List Row := ((splitRow 29).flip :: cx90)
private def cx88 : List Row := ((splitRow 24).flip :: cx89)
private def cx87 : List Row := ((splitRow 23).flip :: cx88)
private def cx86 : List Row := ((splitRow 22).flip :: cx87)
private def cx85 : List Row := (splitRow 22 :: cx87)
private def cx84 : List Row := (splitRow 23 :: cx88)
private def cx83 : List Row := ((splitRow 19).flip :: cx84)
private def cx82 : List Row := ((splitRow 12).flip :: cx83)
private def cx81 : List Row := (splitRow 12 :: cx83)
private def cx80 : List Row := ((splitRow 18).flip :: cx81)
private def cx79 : List Row := (splitRow 18 :: cx81)
private def cx78 : List Row := (splitRow 19 :: cx84)
private def cx77 : List Row := (splitRow 24 :: cx89)
private def cx76 : List Row := ((splitRow 18).flip :: cx77)
private def cx75 : List Row := (splitRow 18 :: cx77)
private def cx74 : List Row := ((splitRow 32).flip :: cx75)
private def cx73 : List Row := ((splitRow 33).flip :: cx74)
private def cx72 : List Row := (splitRow 33 :: cx74)
private def cx71 : List Row := (splitRow 32 :: cx75)
private def cx70 : List Row := ((splitRow 33).flip :: cx71)
private def cx69 : List Row := (splitRow 33 :: cx71)
private def cx68 : List Row := (splitRow 29 :: cx90)
private def cx67 : List Row := (splitRow 25 :: cx99)
private def cx66 : List Row := ((splitRow 27).flip :: cx67)
private def cx65 : List Row := ((splitRow 35).flip :: cx66)
private def cx64 : List Row := (splitRow 35 :: cx66)
private def cx63 : List Row := (splitRow 27 :: cx67)
private def cx62 : List Row := ((splitRow 35).flip :: cx63)
private def cx61 : List Row := (splitRow 35 :: cx63)
private def cx60 : List Row := ((splitRow 14).flip :: cx61)
private def cx59 : List Row := (splitRow 14 :: cx61)
private def cx58 : List Row := (splitRow 20 :: cx100)
private def cx57 : List Row := ((splitRow 13).flip :: cx58)
private def cx56 : List Row := ((splitRow 35).flip :: cx57)
private def cx55 : List Row := ((splitRow 33).flip :: cx56)
private def cx54 : List Row := ((splitRow 14).flip :: cx55)
private def cx53 : List Row := (splitRow 14 :: cx55)
private def cx52 : List Row := (splitRow 33 :: cx56)
private def cx51 : List Row := (splitRow 35 :: cx57)
private def cx50 : List Row := ((splitRow 14).flip :: cx51)
private def cx49 : List Row := ((splitRow 12).flip :: cx50)
private def cx48 : List Row := (splitRow 12 :: cx50)
private def cx47 : List Row := (splitRow 14 :: cx51)
private def cx46 : List Row := ((splitRow 34).flip :: cx47)
private def cx45 : List Row := (splitRow 34 :: cx47)
private def cx44 : List Row := (splitRow 13 :: cx58)
private def cx43 : List Row := ((splitRow 35).flip :: cx44)
private def cx42 : List Row := ((splitRow 11).flip :: cx43)
private def cx41 : List Row := ((splitRow 34).flip :: cx42)
private def cx40 : List Row := ((splitRow 33).flip :: cx41)
private def cx39 : List Row := (splitRow 33 :: cx41)
private def cx38 : List Row := (splitRow 34 :: cx42)
private def cx37 : List Row := (splitRow 11 :: cx43)
private def cx36 : List Row := ((splitRow 34).flip :: cx37)
private def cx35 : List Row := ((splitRow 33).flip :: cx36)
private def cx34 : List Row := ((splitRow 32).flip :: cx35)
private def cx33 : List Row := (splitRow 32 :: cx35)
private def cx32 : List Row := (splitRow 33 :: cx36)
private def cx31 : List Row := ((splitRow 32).flip :: cx32)
private def cx30 : List Row := (splitRow 32 :: cx32)
private def cx29 : List Row := (splitRow 34 :: cx37)
private def cx28 : List Row := ((splitRow 29).flip :: cx29)
private def cx27 : List Row := (splitRow 29 :: cx29)
private def cx26 : List Row := (splitRow 35 :: cx44)
private def cx25 : List Row := ((splitRow 14).flip :: cx26)
private def cx24 : List Row := ((splitRow 18).flip :: cx25)
private def cx23 : List Row := ((splitRow 25).flip :: cx24)
private def cx22 : List Row := (splitRow 25 :: cx24)
private def cx21 : List Row := (splitRow 18 :: cx25)
private def cx20 : List Row := ((splitRow 12).flip :: cx21)
private def cx19 : List Row := ((splitRow 7).flip :: cx20)
private def cx18 : List Row := (splitRow 7 :: cx20)
private def cx17 : List Row := (splitRow 12 :: cx21)
private def cx16 : List Row := (splitRow 14 :: cx26)
private def cx15 : List Row := ((splitRow 34).flip :: cx16)
private def cx14 : List Row := ((splitRow 33).flip :: cx15)
private def cx13 : List Row := (splitRow 33 :: cx15)
private def cx12 : List Row := ((splitRow 29).flip :: cx13)
private def cx11 : List Row := ((splitRow 25).flip :: cx12)
private def cx10 : List Row := (splitRow 25 :: cx12)
private def cx9 : List Row := (splitRow 29 :: cx13)
private def cx8 : List Row := ((splitRow 7).flip :: cx9)
private def cx7 : List Row := (splitRow 7 :: cx9)
private def cx6 : List Row := ((splitRow 25).flip :: cx7)
private def cx5 : List Row := (splitRow 25 :: cx7)
private def cx4 : List Row := (splitRow 34 :: cx16)
private def cx3 : List Row := ((splitRow 29).flip :: cx4)
private def cx2 : List Row := ((splitRow 25).flip :: cx3)
private def cx1 : List Row := (splitRow 25 :: cx3)
private def cx0 : List Row := (splitRow 29 :: cx4)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := by decide +kernel
private theorem v3 : check cx3 t3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 t4 = true := Bool.and_eq_true_iff.mpr ⟨v0,v3⟩
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := by decide +kernel
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v10,v11⟩
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v9,v12⟩
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v4,v15⟩
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := by decide +kernel
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v18,v19⟩
private theorem v21 : check cx21 t21 = true := Bool.and_eq_true_iff.mpr ⟨v17,v20⟩
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v22,v23⟩
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v21,v24⟩
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v16,v25⟩
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v27,v28⟩
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := Bool.and_eq_true_iff.mpr ⟨v30,v31⟩
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := by decide +kernel
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v33,v34⟩
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v32,v35⟩
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v29,v36⟩
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := by decide +kernel
private theorem v41 : check cx41 t41 = true := Bool.and_eq_true_iff.mpr ⟨v39,v40⟩
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v38,v41⟩
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v37,v42⟩
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v26,v43⟩
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v45,v46⟩
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := by decide +kernel
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v48,v49⟩
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v47,v50⟩
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := Bool.and_eq_true_iff.mpr ⟨v53,v54⟩
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v52,v55⟩
private theorem v57 : check cx57 t57 = true := Bool.and_eq_true_iff.mpr ⟨v51,v56⟩
private theorem v58 : check cx58 t58 = true := Bool.and_eq_true_iff.mpr ⟨v44,v57⟩
private theorem v59 : check cx59 t59 = true := by decide +kernel
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := Bool.and_eq_true_iff.mpr ⟨v59,v60⟩
private theorem v62 : check cx62 t62 = true := by decide +kernel
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v61,v62⟩
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v64,v65⟩
private theorem v67 : check cx67 t67 = true := Bool.and_eq_true_iff.mpr ⟨v63,v66⟩
private theorem v68 : check cx68 t68 = true := by decide +kernel
private theorem v69 : check cx69 t69 = true := by decide +kernel
private theorem v70 : check cx70 t70 = true := by decide +kernel
private theorem v71 : check cx71 t71 = true := Bool.and_eq_true_iff.mpr ⟨v69,v70⟩
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := by decide +kernel
private theorem v74 : check cx74 t74 = true := Bool.and_eq_true_iff.mpr ⟨v72,v73⟩
private theorem v75 : check cx75 t75 = true := Bool.and_eq_true_iff.mpr ⟨v71,v74⟩
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := Bool.and_eq_true_iff.mpr ⟨v75,v76⟩
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := by decide +kernel
private theorem v80 : check cx80 t80 = true := by decide +kernel
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v79,v80⟩
private theorem v82 : check cx82 t82 = true := by decide +kernel
private theorem v83 : check cx83 t83 = true := Bool.and_eq_true_iff.mpr ⟨v81,v82⟩
private theorem v84 : check cx84 t84 = true := Bool.and_eq_true_iff.mpr ⟨v78,v83⟩
private theorem v85 : check cx85 t85 = true := by decide +kernel
private theorem v86 : check cx86 t86 = true := by decide +kernel
private theorem v87 : check cx87 t87 = true := Bool.and_eq_true_iff.mpr ⟨v85,v86⟩
private theorem v88 : check cx88 t88 = true := Bool.and_eq_true_iff.mpr ⟨v84,v87⟩
private theorem v89 : check cx89 t89 = true := Bool.and_eq_true_iff.mpr ⟨v77,v88⟩
private theorem v90 : check cx90 t90 = true := Bool.and_eq_true_iff.mpr ⟨v68,v89⟩
private theorem v91 : check cx91 t91 = true := by decide +kernel
private theorem v92 : check cx92 t92 = true := by decide +kernel
private theorem v93 : check cx93 t93 = true := Bool.and_eq_true_iff.mpr ⟨v91,v92⟩
private theorem v94 : check cx94 t94 = true := by decide +kernel
private theorem v95 : check cx95 t95 = true := by decide +kernel
private theorem v96 : check cx96 t96 = true := Bool.and_eq_true_iff.mpr ⟨v94,v95⟩
private theorem v97 : check cx97 t97 = true := Bool.and_eq_true_iff.mpr ⟨v93,v96⟩
private theorem v98 : check cx98 t98 = true := Bool.and_eq_true_iff.mpr ⟨v90,v97⟩
private theorem v99 : check cx99 t99 = true := Bool.and_eq_true_iff.mpr ⟨v67,v98⟩
private theorem v100 : check cx100 t100 = true := Bool.and_eq_true_iff.mpr ⟨v58,v99⟩
theorem reject (x : List Int) (h : Holds (stage .c12).model.input x) : False := sound t100 v100 h
end Case12

end FleetHelpers.ElevenBroadCases
