import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case21
private def t0 := Certificate.leaf (weights 29 484107677528961841440570564406381934126669595184839902796655342268828395764310267885445940081546365365624426973025601715490628786615042391160204539503079089561127200475008955711680910661664415734545015472128)
private def t1 := Certificate.leaf (weights 32 770187882700833320799594838196958121932506019449972948779233174921510647092527337595782154149047878213062370752933090892332731276585881860700139078101364112100280231535464479833780090968858052018042947058198279390587157108248576)
private def t2 := Certificate.leaf (weights 33 25639837057871473583084906977596971605360751839789174534986984627048318056567833743891763635659656354413189370329398916415094263137390450848661258341467667632378829979215667501969506733603624878757126843369442071840678435702835911868416)
private def t3 := Certificate.split 20 t1 t2
private def t4 := Certificate.leaf (weights 31 271827898586352435673599098140330425759442168224718028858371523803059442083960854468309204429553616208610181136893080832105044378905178334211487794160804394956900519039579339969093624196578028294579416792855958325209137152)
private def t5 := Certificate.leaf (weights 29 163132823884268616444907141447089840957497181145298411841637261589679712349386913757812512906541079213727326103123323147825176126017284429268515894430565276513528487640323324618279972809793638896912297902080)
private def t6 := Certificate.leaf (weights 31 91102031153748566556873355185946629100499009337919132845776317371622736083853919919837776155695350451806712649948444362076279726216142761481850026317169334886289879047994428730883530156890423991179674374950135636963639296)
private def t7 := Certificate.split 20 t5 t6
private def t8 := Certificate.leaf (weights 30 5429775446310804916326216138777365916174825392621221934597068543723237328380058151819581583789962322650281735312573659237360785850067359318260168834801065116977725442865138648575214899168056484232390280968866381824)
private def t9 := Certificate.split 23 t7 t8
private def t10 := Certificate.split 24 t4 t9
private def t11 := Certificate.split 25 t3 t10
private def t12 := Certificate.split 29 t0 t11
private def t13 := Certificate.leaf (weights 34 1176956685911814698904266378825996729544877423076990982304069224667964034101387326280203696470761499588172445885481240036827971502741721286259613706264162732338927121449827880192623459783668178644477622881216983834412740100141967739542543867904)
private def t14 := Certificate.leaf (weights 35 21535988357234190798479155058921353580667680262947007807684832475859219297680352853355985714501566929079654453975348681039856106681682613200549290935039766079102888174660279999875152642125970787791818847038322927124099945013378978193494283075226484736)
private def t15 := Certificate.split 14 t13 t14
private def t16 := Certificate.leaf (weights 27 579424980228705175763663894398145064163617562035893662131618695303594818059714578085760143188378154717152420954362669603673936326077090268352696852031989747268175522724917953951382849781252096)
private def t17 := Certificate.leaf (weights 24 122698008608837083294952662822047444219317374292526602161583495661108387233845236811182386375564566903584560970162928451201101759824529169245230470080994795684624267747328)
private def t18 := Certificate.split 14 t16 t17
private def t19 := Certificate.leaf (weights 29 323639846278984778918138196270030128618762715847868400821006728286900630761883603780903486434156342659375565114149377598079013213626321076433141636408965306322787876049652652388834391477646290543860613398528)
private def t20 := Certificate.leaf (weights 33 25641390337082934590669859312987160590680786371621102548402265945356200576343786848656909533073698307548197809797923212826289579955181424118087359007355625767541446957776394195337856574196771385402569409754925680704007080532156233039872)
private def t21 := Certificate.split 14 t19 t20
private def t22 := Certificate.leaf (weights 34 1283670995574158718214219343327909812171929725442861536335636359668971687441088798145165758013503372030866662319722317585760328094326163970301968075866731140325798389285679973887283931838199199773688908456690592250918870187824001224821631401984)
private def t23 := Certificate.split 33 t21 t22
private def t24 := Certificate.split 25 t18 t23
private def t25 := Certificate.split 29 t15 t24
private def t26 := Certificate.split 34 t12 t25
private def t27 := Certificate.leaf (weights 29 323581050070246526774036909336653380640754689942871225721727115616205896909314286543850521573654983759596005052658316878012128637879915591983007203400445044027947808823167937502422828417832698861623726587904)
private def t28 := Certificate.leaf (weights 30 2735928267408248582486124599455006707862903957626571452967725369747279247244803685170199724984217241681484424479484337123624618762038228685099017500738574317992039664250238154959305963749796036278633097802194894848)
private def t29 := Certificate.leaf (weights 34 1497021346902240521620639414267758903772130601595115741580691619695085452613927458620567782401233317461713305873810786847083883537967655099987353336443987264276704248624521060088926125807768893132824642639838793972823420321164828908337001193472)
private def t30 := Certificate.split 25 t28 t29
private def t31 := Certificate.split 13 t27 t30
private def t32 := Certificate.leaf (weights 30 5428789170535341152937230045218924563716585670015307072144312436786615167351283897589209584801045574795385550551033221341581579416437588465710793761267430116541338785838766609486932607577901776798605220802862301184)
private def t33 := Certificate.leaf (weights 30 21588584819695564866484925272300883106424649711957392870510416975688409686883664722230344905697285469450170460479415666936009726520401164838887547698266173898208049243571424054513629796378579452789574014052583260160)
private def t34 := Certificate.leaf (weights 34 3417435588649945100949003180207991994810932655058697342139623144125772518423590853244175646370734189958038281615338634385173994151222553038456238130287479507518370614099134667514372023926157409898087210721532489368017571302010489987767654809600)
private def t35 := Certificate.split 29 t33 t34
private def t36 := Certificate.leaf (weights 27 2290270594638376953089865907570988712785136563718195804745437569520073421937885178749580373055754658870838778426366389430024091682230899219297560971045251767792649231542618469879346958950236160)
private def t37 := Certificate.split 34 t35 t36
private def t38 := Certificate.split 31 t32 t37
private def t39 := Certificate.split 33 t31 t38
private def t40 := Certificate.split 35 t26 t39
private def t41 := Certificate.leaf (weights 33 51074740966810152099293418871446752916436328636725646889730073328883869526168488040640316497218168178081423227617020632126808893815339156434573142278160476418006635183467787356863577345409736171411801323162678642795922032794678423789568)
private def t42 := Certificate.leaf (weights 31 181459451909990624936654832533076157028454875683022861984353405241401901804325918931597794669635662466838704795997418325594740155942881080221774010736714145082830940547678902265397049224023626964016351185952261687428055040)
private def t43 := Certificate.leaf (weights 31 91091002542083185485241025329596926053956379567027297090967351259846345022109860868065451606492243507073757119874035237935632624580643459149558042474996901834528062695024079130295992851580120999717171922140684901463113728)
private def t44 := Certificate.split 20 t42 t43
private def t45 := Certificate.split 29 t41 t44
private def t46 := Certificate.leaf (weights 32 1149128105447837984990546337590688756561984054266396869923246030978253368059466409099407637282625007404509867127612607662590359428941479500644465303151454805259085814968952892562409490377391495292765070849713234128024163212890112)
private def t47 := Certificate.leaf (weights 32 2286318900061284229895975591818281550121115228693737322604481531867529448726137135160886153199151922204949396416385218166011634873132340986906343191131257918437278469285312026310450941986958021249490585441248789926485934341177344)
private def t48 := Certificate.leaf (weights 26 34536419114874296150894648838659485174531172054831493597797303195159449920353562361969717419672243394522047518100073779320975765735933804585664684893351618085766231760018549817315696640)
private def t49 := Certificate.split 31 t47 t48
private def t50 := Certificate.split 33 t46 t49
private def t51 := Certificate.split 35 t45 t50
private def t52 := Certificate.leaf (weights 32 2286411392166465225842208437679206188550921208140087900003960030515805535997329747659855044481609714625590547035796224641673317164777974888378396568794961028061568136674681412375047811697017088497080189904021196854946993432207360)
private def t53 := Certificate.leaf (weights 23 7314249911563806389333070740039575844830967358754349875357949323248325180629329700846351263150644012064876179927752307948572370348600501091988640397457983279210496)
private def t54 := Certificate.split 31 t52 t53
private def t55 := Certificate.leaf (weights 31 91090999842976030757047378190996775515546306243539261392589451735751501177558469326967620398562455154081249714491691720057149885428106576227938950329122192655504516535552896598120219250634808483230128977174358666283859968)
private def t56 := Certificate.split 35 t54 t55
private def t57 := Certificate.leaf (weights 19 46891392631507445983149250684228638967098220023536974775356303942532770587920002803446167550556370615636994154717019139550004614537216)
private def t58 := Certificate.leaf (weights 28 19290438072481714535385628783863342010560609850047606894059305754203399752540864564841415921061025577040797634459161555169401064326951181960254890590935687667686798102269159189469102750579298788196352)
private def t59 := Certificate.split 7 t57 t58
private def t60 := Certificate.leaf (weights 32 1528253380098792745456341486686769298451316825229208242809482456621854416265638642497648333930729516129367932431975348695154217061480625146668678569501598830364032186565081742217842799116471067708339450287511633567711996973957120)
private def t61 := Certificate.split 13 t59 t60
private def t62 := Certificate.split 14 t56 t61
private def t63 := Certificate.leaf (weights 29 323600645604657140872278659572261402296248145731559642294119546803637411277066737017916636207562289298587409999250038397240812241559555614899128594791419095712290681584056681544756383811942149541358676770816)
private def t64 := Certificate.leaf (weights 29 323620241174106730836502001636335678689768343508723271468142930502480482946070247441330895618066163267147305186127402205417559485100065453511727288636062718727884618438901848911857036045946621570683274051584)
private def t65 := Certificate.leaf (weights 24 122698008602686438697408505300518841575655815823996202649752589443530029294086000466421519572799544258307368684132317976626772643515307658609065358415908058328791590641664)
private def t66 := Certificate.split 35 t64 t65
private def t67 := Certificate.split 31 t63 t66
private def t68 := Certificate.split 33 t62 t67
private def t69 := Certificate.split 10 t51 t68
private def t70 := Certificate.leaf (weights 34 1710371774542801182276462998310237047921035922386536662653857030360196618548899539252746189761430376319974284331433209154695001976360589171865990501891484391366881324726396397456511941758234089434188628519167023518356187643640836890546569011200)
private def t71 := Certificate.leaf (weights 31 91090999844619903861900539499851034310502973214406628794924868979076642214460798821384514960743172047726637128320632541740909360495050558520754215223529831492985133999662430476052780899433784597484883245081549843283853312)
private def t72 := Certificate.leaf (weights 30 5429446768315413501784160519741151938123604989541606840362316402927998856590975777496037591931984556874081995530101161623152093456794331954178091918614675359693084851240109285896774555383747118513943452514963701760)
private def t73 := Certificate.split 14 t71 t72
private def t74 := Certificate.leaf (weights 31 91085482847405723303743452095420251515076306913292218061282545927951823509620830754941666237352930023665574866742251901251386924733197868864480642018809460508990173780761534875968595909180813878765720019663742344957542400)
private def t75 := Certificate.split 33 t73 t74
private def t76 := Certificate.split 15 t70 t75
private def t77 := Certificate.leaf (weights 28 19286933546529157660661794455369078839888836782796990424855524051485742331759906768623500937830560602864716636927622026714657038896186446286403105045845077602839011426520671924764067603321527572922368)
private def t78 := Certificate.leaf (weights 35 21535551362058027213173438143353009718682086108932196756687292933267551594211069935664228122308386890074265953300748837445796141431978625760469994466707315888469701911347041209283217223359479172647238673329198405447473666359191691199800933713358929920)
private def t79 := Certificate.split 35 t77 t78
private def t80 := Certificate.split 23 t76 t79
private def t81 := Certificate.split 22 t69 t80
private def t82 := Certificate.split 32 t40 t81
private def cx82 : List Row := (stage .c21).model.input
private def cx81 : List Row := ((splitRow 32).flip :: cx82)
private def cx80 : List Row := ((splitRow 22).flip :: cx81)
private def cx79 : List Row := ((splitRow 23).flip :: cx80)
private def cx78 : List Row := ((splitRow 35).flip :: cx79)
private def cx77 : List Row := (splitRow 35 :: cx79)
private def cx76 : List Row := (splitRow 23 :: cx80)
private def cx75 : List Row := ((splitRow 15).flip :: cx76)
private def cx74 : List Row := ((splitRow 33).flip :: cx75)
private def cx73 : List Row := (splitRow 33 :: cx75)
private def cx72 : List Row := ((splitRow 14).flip :: cx73)
private def cx71 : List Row := (splitRow 14 :: cx73)
private def cx70 : List Row := (splitRow 15 :: cx76)
private def cx69 : List Row := (splitRow 22 :: cx81)
private def cx68 : List Row := ((splitRow 10).flip :: cx69)
private def cx67 : List Row := ((splitRow 33).flip :: cx68)
private def cx66 : List Row := ((splitRow 31).flip :: cx67)
private def cx65 : List Row := ((splitRow 35).flip :: cx66)
private def cx64 : List Row := (splitRow 35 :: cx66)
private def cx63 : List Row := (splitRow 31 :: cx67)
private def cx62 : List Row := (splitRow 33 :: cx68)
private def cx61 : List Row := ((splitRow 14).flip :: cx62)
private def cx60 : List Row := ((splitRow 13).flip :: cx61)
private def cx59 : List Row := (splitRow 13 :: cx61)
private def cx58 : List Row := ((splitRow 7).flip :: cx59)
private def cx57 : List Row := (splitRow 7 :: cx59)
private def cx56 : List Row := (splitRow 14 :: cx62)
private def cx55 : List Row := ((splitRow 35).flip :: cx56)
private def cx54 : List Row := (splitRow 35 :: cx56)
private def cx53 : List Row := ((splitRow 31).flip :: cx54)
private def cx52 : List Row := (splitRow 31 :: cx54)
private def cx51 : List Row := (splitRow 10 :: cx69)
private def cx50 : List Row := ((splitRow 35).flip :: cx51)
private def cx49 : List Row := ((splitRow 33).flip :: cx50)
private def cx48 : List Row := ((splitRow 31).flip :: cx49)
private def cx47 : List Row := (splitRow 31 :: cx49)
private def cx46 : List Row := (splitRow 33 :: cx50)
private def cx45 : List Row := (splitRow 35 :: cx51)
private def cx44 : List Row := ((splitRow 29).flip :: cx45)
private def cx43 : List Row := ((splitRow 20).flip :: cx44)
private def cx42 : List Row := (splitRow 20 :: cx44)
private def cx41 : List Row := (splitRow 29 :: cx45)
private def cx40 : List Row := (splitRow 32 :: cx82)
private def cx39 : List Row := ((splitRow 35).flip :: cx40)
private def cx38 : List Row := ((splitRow 33).flip :: cx39)
private def cx37 : List Row := ((splitRow 31).flip :: cx38)
private def cx36 : List Row := ((splitRow 34).flip :: cx37)
private def cx35 : List Row := (splitRow 34 :: cx37)
private def cx34 : List Row := ((splitRow 29).flip :: cx35)
private def cx33 : List Row := (splitRow 29 :: cx35)
private def cx32 : List Row := (splitRow 31 :: cx38)
private def cx31 : List Row := (splitRow 33 :: cx39)
private def cx30 : List Row := ((splitRow 13).flip :: cx31)
private def cx29 : List Row := ((splitRow 25).flip :: cx30)
private def cx28 : List Row := (splitRow 25 :: cx30)
private def cx27 : List Row := (splitRow 13 :: cx31)
private def cx26 : List Row := (splitRow 35 :: cx40)
private def cx25 : List Row := ((splitRow 34).flip :: cx26)
private def cx24 : List Row := ((splitRow 29).flip :: cx25)
private def cx23 : List Row := ((splitRow 25).flip :: cx24)
private def cx22 : List Row := ((splitRow 33).flip :: cx23)
private def cx21 : List Row := (splitRow 33 :: cx23)
private def cx20 : List Row := ((splitRow 14).flip :: cx21)
private def cx19 : List Row := (splitRow 14 :: cx21)
private def cx18 : List Row := (splitRow 25 :: cx24)
private def cx17 : List Row := ((splitRow 14).flip :: cx18)
private def cx16 : List Row := (splitRow 14 :: cx18)
private def cx15 : List Row := (splitRow 29 :: cx25)
private def cx14 : List Row := ((splitRow 14).flip :: cx15)
private def cx13 : List Row := (splitRow 14 :: cx15)
private def cx12 : List Row := (splitRow 34 :: cx26)
private def cx11 : List Row := ((splitRow 29).flip :: cx12)
private def cx10 : List Row := ((splitRow 25).flip :: cx11)
private def cx9 : List Row := ((splitRow 24).flip :: cx10)
private def cx8 : List Row := ((splitRow 23).flip :: cx9)
private def cx7 : List Row := (splitRow 23 :: cx9)
private def cx6 : List Row := ((splitRow 20).flip :: cx7)
private def cx5 : List Row := (splitRow 20 :: cx7)
private def cx4 : List Row := (splitRow 24 :: cx10)
private def cx3 : List Row := (splitRow 25 :: cx11)
private def cx2 : List Row := ((splitRow 20).flip :: cx3)
private def cx1 : List Row := (splitRow 20 :: cx3)
private def cx0 : List Row := (splitRow 29 :: cx12)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := by decide +kernel
private theorem v3 : check cx3 t3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := by decide +kernel
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 t10 = true := Bool.and_eq_true_iff.mpr ⟨v4,v9⟩
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v3,v10⟩
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v0,v11⟩
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 t16 = true := by decide +kernel
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v16,v17⟩
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := by decide +kernel
private theorem v21 : check cx21 t21 = true := Bool.and_eq_true_iff.mpr ⟨v19,v20⟩
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := Bool.and_eq_true_iff.mpr ⟨v21,v22⟩
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v18,v23⟩
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v15,v24⟩
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v12,v25⟩
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := by decide +kernel
private theorem v30 : check cx30 t30 = true := Bool.and_eq_true_iff.mpr ⟨v28,v29⟩
private theorem v31 : check cx31 t31 = true := Bool.and_eq_true_iff.mpr ⟨v27,v30⟩
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := by decide +kernel
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v33,v34⟩
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v35,v36⟩
private theorem v38 : check cx38 t38 = true := Bool.and_eq_true_iff.mpr ⟨v32,v37⟩
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v31,v38⟩
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v26,v39⟩
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := by decide +kernel
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v42,v43⟩
private theorem v45 : check cx45 t45 = true := Bool.and_eq_true_iff.mpr ⟨v41,v44⟩
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v47,v48⟩
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v46,v49⟩
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v45,v50⟩
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := Bool.and_eq_true_iff.mpr ⟨v52,v53⟩
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v54,v55⟩
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v57,v58⟩
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := Bool.and_eq_true_iff.mpr ⟨v59,v60⟩
private theorem v62 : check cx62 t62 = true := Bool.and_eq_true_iff.mpr ⟨v56,v61⟩
private theorem v63 : check cx63 t63 = true := by decide +kernel
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v64,v65⟩
private theorem v67 : check cx67 t67 = true := Bool.and_eq_true_iff.mpr ⟨v63,v66⟩
private theorem v68 : check cx68 t68 = true := Bool.and_eq_true_iff.mpr ⟨v62,v67⟩
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v51,v68⟩
private theorem v70 : check cx70 t70 = true := by decide +kernel
private theorem v71 : check cx71 t71 = true := by decide +kernel
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v71,v72⟩
private theorem v74 : check cx74 t74 = true := by decide +kernel
private theorem v75 : check cx75 t75 = true := Bool.and_eq_true_iff.mpr ⟨v73,v74⟩
private theorem v76 : check cx76 t76 = true := Bool.and_eq_true_iff.mpr ⟨v70,v75⟩
private theorem v77 : check cx77 t77 = true := by decide +kernel
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := Bool.and_eq_true_iff.mpr ⟨v77,v78⟩
private theorem v80 : check cx80 t80 = true := Bool.and_eq_true_iff.mpr ⟨v76,v79⟩
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v69,v80⟩
private theorem v82 : check cx82 t82 = true := Bool.and_eq_true_iff.mpr ⟨v40,v81⟩
theorem reject (x : List Int) (h : Holds (stage .c21).model.input x) : False := sound t82 v82 h
end Case21

end FleetHelpers.ElevenBroadCases
