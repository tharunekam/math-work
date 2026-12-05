import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case28
private def t0 := Certificate.leaf (weights 30 12162092204515010362744453652639744081355124311767784314478969166909871922215730608847853465512412151484583600023877590009036369909736978667380169643119828756009024765464636573059471366404748895728657080142979465216)
private def t1 := Certificate.leaf (weights 34 856918046431836825446077512227248936971387789443982361956110234508645876604028770371118899357891696826798739241639552194923735624499697988185939272187513398960821265908686022721278852453692287059484540086387273392097087930539589539486891016192)
private def t2 := Certificate.leaf (weights 28 28857402124116336416930994721746772247719016921603786792602738416887540120027474322936431101676836736175605091655738078519645769784746810287783722401646422731573092505405538034732703072659158195003392)
private def t3 := Certificate.split 5 t1 t2
private def t4 := Certificate.split 13 t0 t3
private def t5 := Certificate.leaf (weights 31 68498888175282681394291411820115081963496976525860773578950155255956206094082554128622197720434452779208451965587658486313713358653718552839355385986966985657045151744420422203156637522444105792041602155854085322428145664)
private def t6 := Certificate.leaf (weights 30 8122636590894043774786613564790431004511174387858168129195802005896913490553708069880571992207796242468214862150887026914045779389902077584375061909199918919122683764513793386279259389325125230729571238239247818752)
private def t7 := Certificate.split 34 t5 t6
private def t8 := Certificate.leaf (weights 29 323639836701509436006875427306226675694910774020705662365776083582860325852040999850669715381751896589689125090459929163868272875820481620704575324035358843469160181153851386170885772471868592106346653954048)
private def t9 := Certificate.leaf (weights 30 8122965349191935216871936991831599342062370846578815730404127723277030718711384032572525667495400643433768569132706181366191228722378444144496976527501190986136646477275154591901835578150277242209027030970475241472)
private def t10 := Certificate.split 13 t8 t9
private def t11 := Certificate.leaf (weights 23 3715118875719752259204536305994436134179298238845873019941821015931194466585108382729103687536116717226587445458128617635290873564127482201211588453623618466750464)
private def t12 := Certificate.leaf (weights 25 2059025714371925810205849564107210852010749757439723828014259291606838196348465806418525997048456714122886464291060557302173672026130975921861174854230473522767028175059032227840)
private def t13 := Certificate.leaf (weights 29 163132823925147800966713492534604510663805463934910546487684802626683088265549336005828516403966378760432247739505018205613238170675624064755747804716705205284692065540119509835519284899097194046996434919424)
private def t14 := Certificate.split 20 t12 t13
private def t15 := Certificate.split 34 t11 t14
private def t16 := Certificate.split 31 t10 t15
private def t17 := Certificate.split 28 t7 t16
private def t18 := Certificate.split 7 t4 t17
private def t19 := Certificate.leaf (weights 34 1497021359572341429564072639797461689355690115528042045529204062962979533235304430619654592617444833399212979423138057104882526090256722553904771555149865918609090527581715120912332977533686860682219771906086604025820219299462763954099856736256)
private def t20 := Certificate.leaf (weights 24 122698012201817473284493344391781567565504135358084225913592511625591771604729410504961367763565490958647375724261955071629686719726803785997973011288241345149395963764736)
private def t21 := Certificate.leaf (weights 29 163132823919308162267930322029890505136316809649448987498309429194138772121009591449293675491569725738159851658627471733744624206414628926597680468466449756825157756508062326563659207092830338223959261069312)
private def t22 := Certificate.leaf (weights 31 181470485910994156106254749661324335703199402844658919265372615893398324976118787347689894331578938101866148538781641514519469753044074807251973368111554539958210053260553877597442288861998528199835570567762135736542855168)
private def t23 := Certificate.split 33 t21 t22
private def t24 := Certificate.leaf (weights 21 13201875398550525340425274363408614203282189333079359675403290207747064003534820002923110285246156701500996146466723409449824304026129731966493270016)
private def t25 := Certificate.leaf (weights 30 5430104205235753445535946918128533456327335303359591090132481398008296569698718621132196116636654552076258174942959455463033067906741121779767466316612760468860193484958633935407423936756605164594968869032154906624)
private def t26 := Certificate.split 7 t24 t25
private def t27 := Certificate.split 13 t23 t26
private def t28 := Certificate.split 34 t20 t27
private def t29 := Certificate.split 18 t19 t28
private def t30 := Certificate.leaf (weights 31 68498888173967727819381995849071953207660091065334536983664920555265016535817851944043119285838715837978379885244036119821217488763311818162294302823853950962110936632028084465241996463037184115515800184131205344828346368)
private def t31 := Certificate.leaf (weights 26 51532835898570888796464260707954203662987898450348012655452125964293889470468181661986238400812116366067197551398001591632065963387607676328972824570840059394040442044206421633933520896)
private def t32 := Certificate.split 34 t30 t31
private def t33 := Certificate.leaf (weights 22 435858519234035815349806161712404399504742411443153383082701440426493527466357691406444610278789189992317565472210034604774236269903613783694707400707678208)
private def t34 := Certificate.split 18 t32 t33
private def t35 := Certificate.split 23 t29 t34
private def t36 := Certificate.split 29 t18 t35
private def t37 := Certificate.leaf (weights 32 1907193625344141638327935284980815236839522826663338272207687162721908618981102308250165888794020812846929688167287335857734995660471762189767392008019086013273683855036821930994745743813250862247345618686534885886987971017596928)
private def t38 := Certificate.leaf (weights 32 4560422832202667997604580913958724423469137135761356694276588111754168702387430363583661057025956460182825100077239244914237835775547760808815771987193512807332839213100473445585993766159280447382808904192226196260562279763853312)
private def t39 := Certificate.split 13 t37 t38
private def t40 := Certificate.leaf (weights 36 331283862903532035245150207313340668519461994042073905884077213449198541026941886089933783975132237272539858629571588927875776982911581621999632441003145304460999366961779276914653389222424457039722439079071115541461549475839971864680182520540176723902349312)
private def t41 := Certificate.leaf (weights 22 435858519271496799628234577991494037121844935741998990379086938218234775637368260094993075407099069944198814609419701624514403799834781486103148289738153984)
private def t42 := Certificate.split 32 t40 t41
private def t43 := Certificate.split 33 t39 t42
private def t44 := Certificate.leaf (weights 29 323581050097109321464128629491480784742958016721137420353548888319660165619949650338217730510918252752166479054701377623450770651128784084549633484396056769342090566008664517904113753708636597154606846345216)
private def t45 := Certificate.leaf (weights 27 1719965585388065453504119934207074825634365499288096885659439431211233095978263807381854167085461859767404835915199634136787867196773650083624136904082994323890215483176699079884788759282089984)
private def t46 := Certificate.leaf (weights 29 323600640856798938359933844454851253462518148424466947027699144109906810195104637162148549500689631868679864162825196085878362475825505020842619972067424448384726255958627312655879266972792811746779809726464)
private def t47 := Certificate.split 13 t45 t46
private def t48 := Certificate.split 32 t44 t47
private def t49 := Certificate.split 34 t43 t48
private def t50 := Certificate.split 35 t36 t49
private def t51 := Certificate.leaf (weights 23 3714240181881126802279706778547154601896403847955138418979461935830391254857393133716802517549827613832982323710683611930024082938921220349553036358775722712506368)
private def t52 := Certificate.leaf (weights 26 34536419114379635303722316725752888342834203064552298462233132235185174455695748602256549962372604840496803346839044436106503237212001598185349918218117444365309937412326061958437543936)
private def t53 := Certificate.split 32 t51 t52
private def t54 := Certificate.leaf (weights 30 6775712640150123846512188109116317109445910653705896060937541255547871371102529426760774080550834091639521283208638291460467628451444920392331661723198935679791201951438588369784931891211901932183328318841707057152)
private def t55 := Certificate.split 25 t53 t54
private def t56 := Certificate.leaf (weights 32 2286226362749822669315271329494618492498298315079564539551630077855584884855891818439290358734479144558350405923354691424515614247086033750532445389413791675028675250361538073339765544059558603839934119360277511409926613359452160)
private def t57 := Certificate.leaf (weights 30 5429117849353745012724511314233179457080658233418440899155710746324905662104257413134916981475674149922897049998007080644198610565806992638149593666160058399796447025429926226866482199343717260045308210164394901504)
private def t58 := Certificate.split 33 t56 t57
private def t59 := Certificate.split 34 t55 t58
private def t60 := Certificate.leaf (weights 30 10815497253368397383580925960684340320450032275242944606153625298159395897441656534036949947007645759016327044796267160072191716710585899911196646052206491818564196288337510635223794810097995683612981902829127041024)
private def t61 := Certificate.leaf (weights 26 51532836909904900508440958871995703815636182704555979745874201208030301162025195156289881191499952237296716068286426207035232122332558512641452600530438232361769404411344361841250807808)
private def t62 := Certificate.leaf (weights 33 25639837060092368589335946175075657002926689034537655294655555059013995383960134019967211195955560828881306352858933060490199165293493698913545004895251677495725465462931278195725459757450624820525791447267299246947597378337697706295296)
private def t63 := Certificate.split 30 t61 t62
private def t64 := Certificate.split 32 t60 t63
private def t65 := Certificate.leaf (weights 35 21535987823767001970461980035015016711693590542976060648635812215070446763466206971194678848834418774709913535531496059631149149754770461942927139233064628012045342702150016368942992978036402866531533181983220785702575720316368698019762630584103387136)
private def t66 := Certificate.leaf (weights 27 1149730074544081788363642366927685402662099435035387797825018214493398522696915005684184137968254460992977084902356139999426923847452099682418325863917049337759317984551403292765474493774733312)
private def t67 := Certificate.leaf (weights 25 2058530993126612644620007527159405305790573721297668238493475331859272697661970702888780807718461231865194767698910582903091468800994104851112327368409629779379246018877108264960)
private def t68 := Certificate.split 32 t66 t67
private def t69 := Certificate.split 24 t65 t68
private def t70 := Certificate.split 33 t64 t69
private def t71 := Certificate.split 35 t59 t70
private def t72 := Certificate.leaf (weights 33 51073189964478561288476423975376741753777735911091517527249899312889909518571179855090110511792914002425569867060426902514271154159288963021035449054486072948944835922691919653472278607787008069436685165443537329669959353063508113727488)
private def t73 := Certificate.leaf (weights 31 91085484195315468047365983742276474752350294616874761018897569246423343698249744151136179983275094254929997435361549720807453809103080838431322809003256012945208396649425526846975055230857037992655630985134370044258570240)
private def t74 := Certificate.leaf (weights 33 38358065272774999994173573091996721487990093889367234491625957753145765781626680140111361503306261810832096751593679754362798544431755314827503603120815017291623512261977877937042110969596665959619976950038528868656578953751569016840192)
private def t75 := Certificate.leaf (weights 26 34536420127445020165179804902298408617279962849802964307893380734987542407206857204965771684790338445906580248563145121786714412799093999314587197801373998027912450365104714014850555904)
private def t76 := Certificate.split 33 t74 t75
private def t77 := Certificate.split 7 t73 t76
private def t78 := Certificate.split 34 t72 t77
private def t79 := Certificate.leaf (weights 29 484127263508087682345982620130335314599566133962457600276576774470519979666397576411976705795152683349779746327327764457958553380878313103280130394716707047738354778119716336215910395707343815914666825113600)
private def t80 := Certificate.leaf (weights 29 243337336682140635883636753380439118017560096939565484238467580787460593857170355908804000472681419727689572920090724210271477121690387762666269147496041380735317910810421202389398024825122686831828693692416)
private def t81 := Certificate.split 24 t79 t80
private def t82 := Certificate.leaf (weights 37 24199394911598343316573663230603372796351264280511324876001510636120372682338180187330820913387613685750784313680970291484099957299105289367568419285627909680712414729418066677790470215715465673059418810584150384853707084482844828250361162999000061501812153866649600)
private def t83 := Certificate.leaf (weights 29 644653881424367197766037682558525369173055383145613912564081957974566583351523778637753759978519825009348112826667383855604834855056305510901177218216201158368625994088426435175123119169780237023941924782080)
private def t84 := Certificate.split 32 t82 t83
private def t85 := Certificate.split 34 t81 t84
private def t86 := Certificate.split 35 t78 t85
private def t87 := Certificate.split 18 t71 t86
private def t88 := Certificate.split 21 t50 t87
private def cx88 : List Row := (stage .c28).model.input
private def cx87 : List Row := ((splitRow 21).flip :: cx88)
private def cx86 : List Row := ((splitRow 18).flip :: cx87)
private def cx85 : List Row := ((splitRow 35).flip :: cx86)
private def cx84 : List Row := ((splitRow 34).flip :: cx85)
private def cx83 : List Row := ((splitRow 32).flip :: cx84)
private def cx82 : List Row := (splitRow 32 :: cx84)
private def cx81 : List Row := (splitRow 34 :: cx85)
private def cx80 : List Row := ((splitRow 24).flip :: cx81)
private def cx79 : List Row := (splitRow 24 :: cx81)
private def cx78 : List Row := (splitRow 35 :: cx86)
private def cx77 : List Row := ((splitRow 34).flip :: cx78)
private def cx76 : List Row := ((splitRow 7).flip :: cx77)
private def cx75 : List Row := ((splitRow 33).flip :: cx76)
private def cx74 : List Row := (splitRow 33 :: cx76)
private def cx73 : List Row := (splitRow 7 :: cx77)
private def cx72 : List Row := (splitRow 34 :: cx78)
private def cx71 : List Row := (splitRow 18 :: cx87)
private def cx70 : List Row := ((splitRow 35).flip :: cx71)
private def cx69 : List Row := ((splitRow 33).flip :: cx70)
private def cx68 : List Row := ((splitRow 24).flip :: cx69)
private def cx67 : List Row := ((splitRow 32).flip :: cx68)
private def cx66 : List Row := (splitRow 32 :: cx68)
private def cx65 : List Row := (splitRow 24 :: cx69)
private def cx64 : List Row := (splitRow 33 :: cx70)
private def cx63 : List Row := ((splitRow 32).flip :: cx64)
private def cx62 : List Row := ((splitRow 30).flip :: cx63)
private def cx61 : List Row := (splitRow 30 :: cx63)
private def cx60 : List Row := (splitRow 32 :: cx64)
private def cx59 : List Row := (splitRow 35 :: cx71)
private def cx58 : List Row := ((splitRow 34).flip :: cx59)
private def cx57 : List Row := ((splitRow 33).flip :: cx58)
private def cx56 : List Row := (splitRow 33 :: cx58)
private def cx55 : List Row := (splitRow 34 :: cx59)
private def cx54 : List Row := ((splitRow 25).flip :: cx55)
private def cx53 : List Row := (splitRow 25 :: cx55)
private def cx52 : List Row := ((splitRow 32).flip :: cx53)
private def cx51 : List Row := (splitRow 32 :: cx53)
private def cx50 : List Row := (splitRow 21 :: cx88)
private def cx49 : List Row := ((splitRow 35).flip :: cx50)
private def cx48 : List Row := ((splitRow 34).flip :: cx49)
private def cx47 : List Row := ((splitRow 32).flip :: cx48)
private def cx46 : List Row := ((splitRow 13).flip :: cx47)
private def cx45 : List Row := (splitRow 13 :: cx47)
private def cx44 : List Row := (splitRow 32 :: cx48)
private def cx43 : List Row := (splitRow 34 :: cx49)
private def cx42 : List Row := ((splitRow 33).flip :: cx43)
private def cx41 : List Row := ((splitRow 32).flip :: cx42)
private def cx40 : List Row := (splitRow 32 :: cx42)
private def cx39 : List Row := (splitRow 33 :: cx43)
private def cx38 : List Row := ((splitRow 13).flip :: cx39)
private def cx37 : List Row := (splitRow 13 :: cx39)
private def cx36 : List Row := (splitRow 35 :: cx50)
private def cx35 : List Row := ((splitRow 29).flip :: cx36)
private def cx34 : List Row := ((splitRow 23).flip :: cx35)
private def cx33 : List Row := ((splitRow 18).flip :: cx34)
private def cx32 : List Row := (splitRow 18 :: cx34)
private def cx31 : List Row := ((splitRow 34).flip :: cx32)
private def cx30 : List Row := (splitRow 34 :: cx32)
private def cx29 : List Row := (splitRow 23 :: cx35)
private def cx28 : List Row := ((splitRow 18).flip :: cx29)
private def cx27 : List Row := ((splitRow 34).flip :: cx28)
private def cx26 : List Row := ((splitRow 13).flip :: cx27)
private def cx25 : List Row := ((splitRow 7).flip :: cx26)
private def cx24 : List Row := (splitRow 7 :: cx26)
private def cx23 : List Row := (splitRow 13 :: cx27)
private def cx22 : List Row := ((splitRow 33).flip :: cx23)
private def cx21 : List Row := (splitRow 33 :: cx23)
private def cx20 : List Row := (splitRow 34 :: cx28)
private def cx19 : List Row := (splitRow 18 :: cx29)
private def cx18 : List Row := (splitRow 29 :: cx36)
private def cx17 : List Row := ((splitRow 7).flip :: cx18)
private def cx16 : List Row := ((splitRow 28).flip :: cx17)
private def cx15 : List Row := ((splitRow 31).flip :: cx16)
private def cx14 : List Row := ((splitRow 34).flip :: cx15)
private def cx13 : List Row := ((splitRow 20).flip :: cx14)
private def cx12 : List Row := (splitRow 20 :: cx14)
private def cx11 : List Row := (splitRow 34 :: cx15)
private def cx10 : List Row := (splitRow 31 :: cx16)
private def cx9 : List Row := ((splitRow 13).flip :: cx10)
private def cx8 : List Row := (splitRow 13 :: cx10)
private def cx7 : List Row := (splitRow 28 :: cx17)
private def cx6 : List Row := ((splitRow 34).flip :: cx7)
private def cx5 : List Row := (splitRow 34 :: cx7)
private def cx4 : List Row := (splitRow 7 :: cx18)
private def cx3 : List Row := ((splitRow 13).flip :: cx4)
private def cx2 : List Row := ((splitRow 5).flip :: cx3)
private def cx1 : List Row := (splitRow 5 :: cx3)
private def cx0 : List Row := (splitRow 13 :: cx4)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := by decide +kernel
private theorem v3 : check cx3 t3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 t4 = true := Bool.and_eq_true_iff.mpr ⟨v0,v3⟩
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := by decide +kernel
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := Bool.and_eq_true_iff.mpr ⟨v8,v9⟩
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := Bool.and_eq_true_iff.mpr ⟨v12,v13⟩
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v11,v14⟩
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v10,v15⟩
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v7,v16⟩
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v4,v17⟩
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := by decide +kernel
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := Bool.and_eq_true_iff.mpr ⟨v21,v22⟩
private theorem v24 : check cx24 t24 = true := by decide +kernel
private theorem v25 : check cx25 t25 = true := by decide +kernel
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v24,v25⟩
private theorem v27 : check cx27 t27 = true := Bool.and_eq_true_iff.mpr ⟨v23,v26⟩
private theorem v28 : check cx28 t28 = true := Bool.and_eq_true_iff.mpr ⟨v20,v27⟩
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v19,v28⟩
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := Bool.and_eq_true_iff.mpr ⟨v30,v31⟩
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v32,v33⟩
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v29,v34⟩
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v18,v35⟩
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v37,v38⟩
private theorem v40 : check cx40 t40 = true := by decide +kernel
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v40,v41⟩
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v39,v42⟩
private theorem v44 : check cx44 t44 = true := by decide +kernel
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v45,v46⟩
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v44,v47⟩
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v43,v48⟩
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v36,v49⟩
private theorem v51 : check cx51 t51 = true := by decide +kernel
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v51,v52⟩
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := Bool.and_eq_true_iff.mpr ⟨v53,v54⟩
private theorem v56 : check cx56 t56 = true := by decide +kernel
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := Bool.and_eq_true_iff.mpr ⟨v56,v57⟩
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v55,v58⟩
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := by decide +kernel
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v61,v62⟩
private theorem v64 : check cx64 t64 = true := Bool.and_eq_true_iff.mpr ⟨v60,v63⟩
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := by decide +kernel
private theorem v67 : check cx67 t67 = true := by decide +kernel
private theorem v68 : check cx68 t68 = true := Bool.and_eq_true_iff.mpr ⟨v66,v67⟩
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v65,v68⟩
private theorem v70 : check cx70 t70 = true := Bool.and_eq_true_iff.mpr ⟨v64,v69⟩
private theorem v71 : check cx71 t71 = true := Bool.and_eq_true_iff.mpr ⟨v59,v70⟩
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := by decide +kernel
private theorem v74 : check cx74 t74 = true := by decide +kernel
private theorem v75 : check cx75 t75 = true := by decide +kernel
private theorem v76 : check cx76 t76 = true := Bool.and_eq_true_iff.mpr ⟨v74,v75⟩
private theorem v77 : check cx77 t77 = true := Bool.and_eq_true_iff.mpr ⟨v73,v76⟩
private theorem v78 : check cx78 t78 = true := Bool.and_eq_true_iff.mpr ⟨v72,v77⟩
private theorem v79 : check cx79 t79 = true := by decide +kernel
private theorem v80 : check cx80 t80 = true := by decide +kernel
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v79,v80⟩
private theorem v82 : check cx82 t82 = true := by decide +kernel
private theorem v83 : check cx83 t83 = true := by decide +kernel
private theorem v84 : check cx84 t84 = true := Bool.and_eq_true_iff.mpr ⟨v82,v83⟩
private theorem v85 : check cx85 t85 = true := Bool.and_eq_true_iff.mpr ⟨v81,v84⟩
private theorem v86 : check cx86 t86 = true := Bool.and_eq_true_iff.mpr ⟨v78,v85⟩
private theorem v87 : check cx87 t87 = true := Bool.and_eq_true_iff.mpr ⟨v71,v86⟩
private theorem v88 : check cx88 t88 = true := Bool.and_eq_true_iff.mpr ⟨v50,v87⟩
theorem reject (x : List Int) (h : Holds (stage .c28).model.input x) : False := sound t88 v88 h
end Case28

end FleetHelpers.ElevenBroadCases
