import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case17
private def t0 := Certificate.leaf (weights 22 221595463606707700167927652186500718863238416290707546946316694018233700195289692508826398804367672654992727435129911201506663821342924144577137679720783872)
private def t1 := Certificate.leaf (weights 24 122756980373492252758549552530618857375513804594501609665148039991661598916445412946813963676379647861567052673221074030302451181157697981640699052287136323554894424317952)
private def t2 := Certificate.split 20 t0 t1
private def t3 := Certificate.leaf (weights 27 1149938943526528623633157945796197027027429414543073286536837043500755270330834620547989672215404202110956253261735132311814636066563132363865587171674041469938246435786391708156949555379716096)
private def t4 := Certificate.split 25 t2 t3
private def t5 := Certificate.leaf (weights 30 8123293786260259753802386200531646535365477581710319009339310022051137316301614340588734821028352680814778060393638465133713406328770802536022411321248404268012187609352481973302332263598802705509831290894480859136)
private def t6 := Certificate.split 3 t4 t5
private def t7 := Certificate.leaf (weights 26 136523213780886047095577229568422184584776871679227906875919417567003782921377526927246183362115024347774833071617771280940230403121460362496268385953317094175023984849068137494043721728)
private def t8 := Certificate.leaf (weights 25 4085403693641078439330430287981968417544814201668430681761043297185798779831633907325802454538411609874913352746264798296834497163026224865673359732826952542306681653212863299584)
private def t9 := Certificate.leaf (weights 33 51080951039641950820532912376230106685765958300235368667746091622550696409718861169562932073059072882907443656140754183044627189329916071344781602631560845027597092368786267324959673200554440689188063396575015294715399929860089228328960)
private def t10 := Certificate.split 34 t8 t9
private def t11 := Certificate.split 27 t7 t10
private def t12 := Certificate.split 33 t6 t11
private def t13 := Certificate.leaf (weights 32 1528716066556821490623058920768517818224567238919073264805957016822747255661345854868445933804054174328963746529350599255400005340053735452883898986041698018298681077484867821074852519412896954616521816156240976819324674205843456)
private def t14 := Certificate.leaf (weights 36 361365235040484114485863755617576757802438174904413019930746963455948056931948163127253684629305938879654322551588447473369748741609916392430505496248153120389724917945616519191182453633946298773482058920485697871672255063268737625845399200403775468257460224)
private def t15 := Certificate.leaf (weights 28 19296277426306428330687880847332304175823099354443067773030936947294022183059256637163423054050898532728169217352355728109422031632096724498592698392735669629712141422288850474627254065203604694777856)
private def t16 := Certificate.split 6 t14 t15
private def t17 := Certificate.split 7 t13 t16
private def t18 := Certificate.leaf (weights 28 14511043993527376438814165676876141281110286147782541423556083590299449902713734178655804224815245608090960349033520402886363250292803551891180559243419108714126922032595925961255919137132992595517440)
private def t19 := Certificate.leaf (weights 25 2059767645192942738076664840294972894277157432327346343135041082195811658522742118803148332959733591900804336970715481355490222670826860293866183802866481527412755113260607348736)
private def t20 := Certificate.split 31 t18 t19
private def t21 := Certificate.split 33 t17 t20
private def t22 := Certificate.leaf (weights 30 5430761641960138052188072714648736228999152315476679887496324471608138295808727863896567323871378194429066467899922233598324957333676336269457173730766972801309770878095206116842240985096954596926418506067182891008)
private def t23 := Certificate.leaf (weights 26 68545851756866278481013017518077507836677868854164952596151307857042270050378967911099535714805814971909713039888998455492511278086500107126627871330548390544572513147856986633716908032)
private def t24 := Certificate.split 33 t22 t23
private def t25 := Certificate.split 34 t21 t24
private def t26 := Certificate.leaf (weights 36 361357903480643989693546757699169916436539224624838730181473759052850506166329252250142574863541843528635151007695380380933405464890984134218112591375909901257883473536402195906241486907704677338567370820732038532416309190979089576668524027300458737761861632)
private def t27 := Certificate.leaf (weights 31 91118580802741178590805412751516511865093409928779217059976023471980440746425558139477296687872704328080652224194241113457610087861152062236282811541744796621894795446153551517098545888828299238807799765929096310522134528)
private def t28 := Certificate.split 33 t26 t27
private def t29 := Certificate.leaf (weights 36 241237634221516766458333162513789686252000895716178874198416309154325296905781445801173594938386492124782043822714536370148436538719686184465046642502161523087598666023868399365174040943857868502603623279754883308696516094647808737882443636138212147639402496)
private def t30 := Certificate.leaf (weights 31 271855484932825424570709826209526769137470518667656321082982093306728149033799352558125196936829748706545533731412645945210803791265697070752269016368976014256282749560026892689402135248763015622545871839596585486297120768)
private def t31 := Certificate.split 33 t29 t30
private def t32 := Certificate.split 34 t28 t31
private def t33 := Certificate.leaf (weights 36 721726078622178112637978297899580702541898346527007199008911495673400240071602984782691093217601587013705653900398746360441420389931430084536696275805166515340776355545653857887035504437100941005242541422943407474647596422919982940593929912468780224803266560)
private def t34 := Certificate.leaf (weights 34 750386065301563908347259369187030136135336449829778067002095340977916947945951868795650666264218350774431787978182639327201991526231573323893293482326777015030116767229272984298261759029817837689630794863581659036070766380133067434308277399552)
private def t35 := Certificate.split 21 t33 t34
private def t36 := Certificate.leaf (weights 29 163211206061622273745046629683295131301597555928647494867026539421034443448290086030229815497927685942125219565605599537175790596456276242298973774443147248420273703977518536328807561378982789284568131194880)
private def t37 := Certificate.leaf (weights 31 181492548520375322706079871659341234703590673863755690022333863418329605505473220197522423409203741535762695104867333596062901888803291396879774985455183334452965172541648869659667826984467741500074717832794231127159111680)
private def t38 := Certificate.split 5 t36 t37
private def t39 := Certificate.split 6 t35 t38
private def t40 := Certificate.leaf (weights 25 2059767705576345114142396332826144372481601532559262452308912139385661340158187353481729185755696862915328581326049942835554270867050254293809866399158242788424021032877313507328)
private def t41 := Certificate.leaf (weights 26 68550001272682490037610709651229830392861876667737894646792466005370587270181480639497150566519908974392483344163022789923278332628975042653479586014391142478523497770447980029932486656)
private def t42 := Certificate.split 11 t40 t41
private def t43 := Certificate.split 13 t39 t42
private def t44 := Certificate.split 7 t32 t43
private def t45 := Certificate.split 14 t25 t44
private def t46 := Certificate.leaf (weights 28 28862074063239130154168068149869184909189651720982527822870272865929940463641487431703163000285201762653388485678911004850569904221551404881701998058469707323671357621441829620434466129329842309578752)
private def t47 := Certificate.leaf (weights 27 1150008560841373585382913846361568585488717970162211173886530278513171354482235418749475664914644153701739278131953042994404016303171986526963192966549498793228339019721461967416144665866420224)
private def t48 := Certificate.split 34 t46 t47
private def t49 := Certificate.leaf (weights 25 2059520375219094526492318772857027664422151945835757687261215876045241971936812174164701760655914680533998600579059438479553424158190300361188084335625119172878799209491559628800)
private def t50 := Certificate.leaf (weights 24 122756976776118390695310556904717523708631105030473972601308204624685844945559934390462066585893636929233920670539427155283428053679269021697562469956211542127583258746880)
private def t51 := Certificate.split 7 t49 t50
private def t52 := Certificate.split 14 t48 t51
private def t53 := Certificate.leaf (weights 28 28863242048176476165420317000164959547373804471342818931899421724647440777679420355009770507520375230656724939885548595472340105184321231436833738211016636643152125066535925306996280909135442704695296)
private def t54 := Certificate.leaf (weights 26 34561317222094897879575985431860139037694691897585918554466880857459729302470081769687000601381415615930474046869363382525439013190025343698395744435055006895378879292271951193177079808)
private def t55 := Certificate.leaf (weights 32 1528808603890345668803973019428731627392289577256559237306526369586687309798764165754303857945187579503999412384923079750861087990407792211480273706826609627404405462938203443074534185738463072438082750221350743528467716714283008)
private def t56 := Certificate.split 7 t54 t55
private def t57 := Certificate.split 31 t53 t56
private def t58 := Certificate.leaf (weights 29 243435314368209240888178977609445486133992590207050604886742016892132000150501854399962695263572247123090118984873562271516136390932616245938643649654845939280501956056465505340769824610264053682095224008704)
private def t59 := Certificate.split 34 t57 t58
private def t60 := Certificate.leaf (weights 21 25994801719518961912057626737611277522364197177846778461878380834748795885912893289553873721435279194494764103949064970727004517908497869567397216256)
private def t61 := Certificate.leaf (weights 32 1528808603890342976600506440375303323030363410030167165606371823656139325029439736608416062015796782072741600454630228588311880394194314809062363539327297990981494193671087587697254819418263472020216278991240482729975845434191872)
private def t62 := Certificate.leaf (weights 32 3044939688927853881343571706242813373198626782592441970539710873607212798171458948976634278807207381983018216017160139719413598023710881694311634112574669594060302469134911536994373097398516794238587723787136341999573158405898240)
private def t63 := Certificate.split 28 t61 t62
private def t64 := Certificate.leaf (weights 27 579773066964762123066033787834826460907297961663872685550355906442267329050002211832155607434256300342640959024634655609278743019986415543190933419003293262371481167668086377169133243742560256)
private def t65 := Certificate.split 26 t63 t64
private def t66 := Certificate.split 7 t60 t65
private def t67 := Certificate.split 14 t59 t66
private def t68 := Certificate.split 33 t52 t67
private def t69 := Certificate.split 35 t45 t68
private def t70 := Certificate.split 12 t12 t69
private def cx70 : List Row := (stage .c17).model.input
private def cx69 : List Row := ((splitRow 12).flip :: cx70)
private def cx68 : List Row := ((splitRow 35).flip :: cx69)
private def cx67 : List Row := ((splitRow 33).flip :: cx68)
private def cx66 : List Row := ((splitRow 14).flip :: cx67)
private def cx65 : List Row := ((splitRow 7).flip :: cx66)
private def cx64 : List Row := ((splitRow 26).flip :: cx65)
private def cx63 : List Row := (splitRow 26 :: cx65)
private def cx62 : List Row := ((splitRow 28).flip :: cx63)
private def cx61 : List Row := (splitRow 28 :: cx63)
private def cx60 : List Row := (splitRow 7 :: cx66)
private def cx59 : List Row := (splitRow 14 :: cx67)
private def cx58 : List Row := ((splitRow 34).flip :: cx59)
private def cx57 : List Row := (splitRow 34 :: cx59)
private def cx56 : List Row := ((splitRow 31).flip :: cx57)
private def cx55 : List Row := ((splitRow 7).flip :: cx56)
private def cx54 : List Row := (splitRow 7 :: cx56)
private def cx53 : List Row := (splitRow 31 :: cx57)
private def cx52 : List Row := (splitRow 33 :: cx68)
private def cx51 : List Row := ((splitRow 14).flip :: cx52)
private def cx50 : List Row := ((splitRow 7).flip :: cx51)
private def cx49 : List Row := (splitRow 7 :: cx51)
private def cx48 : List Row := (splitRow 14 :: cx52)
private def cx47 : List Row := ((splitRow 34).flip :: cx48)
private def cx46 : List Row := (splitRow 34 :: cx48)
private def cx45 : List Row := (splitRow 35 :: cx69)
private def cx44 : List Row := ((splitRow 14).flip :: cx45)
private def cx43 : List Row := ((splitRow 7).flip :: cx44)
private def cx42 : List Row := ((splitRow 13).flip :: cx43)
private def cx41 : List Row := ((splitRow 11).flip :: cx42)
private def cx40 : List Row := (splitRow 11 :: cx42)
private def cx39 : List Row := (splitRow 13 :: cx43)
private def cx38 : List Row := ((splitRow 6).flip :: cx39)
private def cx37 : List Row := ((splitRow 5).flip :: cx38)
private def cx36 : List Row := (splitRow 5 :: cx38)
private def cx35 : List Row := (splitRow 6 :: cx39)
private def cx34 : List Row := ((splitRow 21).flip :: cx35)
private def cx33 : List Row := (splitRow 21 :: cx35)
private def cx32 : List Row := (splitRow 7 :: cx44)
private def cx31 : List Row := ((splitRow 34).flip :: cx32)
private def cx30 : List Row := ((splitRow 33).flip :: cx31)
private def cx29 : List Row := (splitRow 33 :: cx31)
private def cx28 : List Row := (splitRow 34 :: cx32)
private def cx27 : List Row := ((splitRow 33).flip :: cx28)
private def cx26 : List Row := (splitRow 33 :: cx28)
private def cx25 : List Row := (splitRow 14 :: cx45)
private def cx24 : List Row := ((splitRow 34).flip :: cx25)
private def cx23 : List Row := ((splitRow 33).flip :: cx24)
private def cx22 : List Row := (splitRow 33 :: cx24)
private def cx21 : List Row := (splitRow 34 :: cx25)
private def cx20 : List Row := ((splitRow 33).flip :: cx21)
private def cx19 : List Row := ((splitRow 31).flip :: cx20)
private def cx18 : List Row := (splitRow 31 :: cx20)
private def cx17 : List Row := (splitRow 33 :: cx21)
private def cx16 : List Row := ((splitRow 7).flip :: cx17)
private def cx15 : List Row := ((splitRow 6).flip :: cx16)
private def cx14 : List Row := (splitRow 6 :: cx16)
private def cx13 : List Row := (splitRow 7 :: cx17)
private def cx12 : List Row := (splitRow 12 :: cx70)
private def cx11 : List Row := ((splitRow 33).flip :: cx12)
private def cx10 : List Row := ((splitRow 27).flip :: cx11)
private def cx9 : List Row := ((splitRow 34).flip :: cx10)
private def cx8 : List Row := (splitRow 34 :: cx10)
private def cx7 : List Row := (splitRow 27 :: cx11)
private def cx6 : List Row := (splitRow 33 :: cx12)
private def cx5 : List Row := ((splitRow 3).flip :: cx6)
private def cx4 : List Row := (splitRow 3 :: cx6)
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
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := Bool.and_eq_true_iff.mpr ⟨v8,v9⟩
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v7,v10⟩
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v6,v11⟩
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v13,v16⟩
private theorem v18 : check cx18 t18 = true := by decide +kernel
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v18,v19⟩
private theorem v21 : check cx21 t21 = true := Bool.and_eq_true_iff.mpr ⟨v17,v20⟩
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v22,v23⟩
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v21,v24⟩
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := Bool.and_eq_true_iff.mpr ⟨v26,v27⟩
private theorem v29 : check cx29 t29 = true := by decide +kernel
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := Bool.and_eq_true_iff.mpr ⟨v29,v30⟩
private theorem v32 : check cx32 t32 = true := Bool.and_eq_true_iff.mpr ⟨v28,v31⟩
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := by decide +kernel
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v33,v34⟩
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := Bool.and_eq_true_iff.mpr ⟨v36,v37⟩
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v35,v38⟩
private theorem v40 : check cx40 t40 = true := by decide +kernel
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v40,v41⟩
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v39,v42⟩
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v32,v43⟩
private theorem v45 : check cx45 t45 = true := Bool.and_eq_true_iff.mpr ⟨v25,v44⟩
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v46,v47⟩
private theorem v49 : check cx49 t49 = true := by decide +kernel
private theorem v50 : check cx50 t50 = true := by decide +kernel
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v49,v50⟩
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v48,v51⟩
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v54,v55⟩
private theorem v57 : check cx57 t57 = true := Bool.and_eq_true_iff.mpr ⟨v53,v56⟩
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v57,v58⟩
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := by decide +kernel
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v61,v62⟩
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := Bool.and_eq_true_iff.mpr ⟨v63,v64⟩
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v60,v65⟩
private theorem v67 : check cx67 t67 = true := Bool.and_eq_true_iff.mpr ⟨v59,v66⟩
private theorem v68 : check cx68 t68 = true := Bool.and_eq_true_iff.mpr ⟨v52,v67⟩
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v45,v68⟩
private theorem v70 : check cx70 t70 = true := Bool.and_eq_true_iff.mpr ⟨v12,v69⟩
theorem reject (x : List Int) (h : Holds (stage .c17).model.input x) : False := sound t70 v70 h
end Case17

end FleetHelpers.ElevenBroadCases
