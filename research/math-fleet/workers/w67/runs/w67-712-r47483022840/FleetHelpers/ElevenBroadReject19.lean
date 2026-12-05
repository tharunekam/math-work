import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case19
private def t0 := Certificate.leaf (weights 33 25639836681152123343984359785302396690440176470902095523341772863738802617997475237961361126163552153364798829356306637712068382874626147017711699269943920828766510900534274337307314712220454284910986744757814088617516577252008823668736)
private def t1 := Certificate.leaf (weights 33 76514305839099428778262424398484614017019309061141000715985941580710816744047578714281059238794643171357031452678916962002463021430405105909520722651307627898621640416709672361501191153290121358786965055291199251111602975245282721185792)
private def t2 := Certificate.leaf (weights 30 5429775527024806352060468654055042924377822756045220851998276929818639855591917802605355377708173021536632489548396804799641676403634562217917065137002072657422906892167689322879082627298371661125550002629804834816)
private def t3 := Certificate.split 25 t1 t2
private def t4 := Certificate.split 29 t0 t3
private def t5 := Certificate.leaf (weights 24 122698008606201214575665607580805124181559043496455973017205894875085608810040194767393910306704945927307758448854029555922762153883467739392578799278238906392088282152960)
private def t6 := Certificate.leaf (weights 29 323620241156586671554174166161563926977788901041583525932991340212934584918512156966346885779930395673062198018753869974531495631072134359594945312620954511720422463270927562117883381304339851597804229115904)
private def t7 := Certificate.split 29 t5 t6
private def t8 := Certificate.split 32 t4 t7
private def t9 := Certificate.leaf (weights 37 6061964764396372687679961050540551765852584498481722672734320031592559015024968600687579766987585836404406579173718032545602699870773715229092169252819856534094239644889894351212195158008206277653780474583277274282958054850514389499372680377458245396459305010544640)
private def t10 := Certificate.leaf (weights 29 323620241156586671554174166161563926977788901040704831884868871895755171536440773783777984496978325317348743327710782336594736398875239603722600606798327098276499859483137083801395678259248821179549206200320)
private def t11 := Certificate.split 29 t9 t10
private def t12 := Certificate.leaf (weights 23 7313371431464506758624322062171455266887889220841884669734787314674258403621037750540742888842679083731724075861441577350558548992170920541792052539364173879984128)
private def t13 := Certificate.leaf (weights 30 5429446848676690552749952372671930504941497473657671334156410776067292587858087514622356437387525760056440804630955224969697616908816197823324750906720577494612556308401659825354725284253525307260511449011590283264)
private def t14 := Certificate.split 14 t12 t13
private def t15 := Certificate.split 32 t11 t14
private def t16 := Certificate.split 34 t8 t15
private def t17 := Certificate.leaf (weights 36 241193648442339008008705710477123642936887520244895305058734982166771391994090870803037920187443230721198049291805339663277285060643030933501764927082254687401459206215944413018845501944944920864535965963973754636994304166950774116035168688758581540794957824)
private def t18 := Certificate.leaf (weights 34 1497047431961911545245134375540972777040110253625074628330712135645034889884103820334934608373066200511724305095211560941847365510736254755976068661025113577956063851196114458866199331457709599807287906373495104608348969240076500443747374440448)
private def t19 := Certificate.leaf (weights 31 91090999849222362249156608494671192835900261511633927977563823917926973094625491960588026140491105994823940058739630275294355368772888478767149182673576520407826359224294316916241025886231068820044994548696581665240137728)
private def t20 := Certificate.split 34 t18 t19
private def t21 := Certificate.split 13 t17 t20
private def t22 := Certificate.leaf (weights 35 21535987930090601268859939346354912302700671588968132406385523130007074926202865086605467353475898745726288482523588370289612172489206368626943829951251374287715483164091196354663486363037518633859687124968103603731568599394786085609574703572717699072)
private def t23 := Certificate.leaf (weights 33 25638284541074649741513076797143007895338137168991534981884817134365734329261574022266796205763499315068174683022097681210973954593875981593911405734283112069244871648616299084641905757446913376472139778742197731412322097411655326515200)
private def t24 := Certificate.split 34 t22 t23
private def t25 := Certificate.split 27 t21 t24
private def t26 := Certificate.split 33 t16 t25
private def t27 := Certificate.leaf (weights 30 5429117929362311992574116969413625784571996556145177744824297669237970778769295794800880816542505391514424263357321895336447353327276657977077632792842092833127708340077370467356206967416154976334171099450772054016)
private def t28 := Certificate.leaf (weights 33 51074740963941495956943413590691766093647224137237442978278408069031544040960667175743723994031503166937078804764785939205666262629519407726016249800546143032554970567859938379988300089918184997560170094554480821783670773941120188579840)
private def t29 := Certificate.split 29 t27 t28
private def t30 := Certificate.leaf (weights 26 68525102148686728221755509869208907821934126744748470815725810122780909396921231980248049914063206322781076409207194293090137823493487921295846683000340509200327929429825763453809213440)
private def t31 := Certificate.leaf (weights 27 864577518937980799731635975019330750657814009668939831238344983946095381800165562213784513894778826845071114804658476264851032849242301967276720266649677179851266714306191996459319168493191168)
private def t32 := Certificate.leaf (weights 27 579424963356774880360789442498262073704683547763345457523069551661574567797240895226468172234375895679445418469486777531356961451089942162605485115276925727713462205502318005486715908275576832)
private def t33 := Certificate.split 14 t31 t32
private def t34 := Certificate.split 32 t30 t33
private def t35 := Certificate.split 34 t29 t34
private def t36 := Certificate.leaf (weights 32 3044291837467418632625214941305117459026968555772623068779282672975740135369720438903600227085666913014287673506759637446695312251720247592086687947832872631544446373709452819792383689906427832785291992260963098336350889974996992)
private def t37 := Certificate.leaf (weights 27 579424963344326331428172702940755725374589781503890049005768285681601989004609637882793936339046512900101681750000217991024337439457826597533344797384157118612662103603139816817859928166244352)
private def t38 := Certificate.leaf (weights 23 14511633503414511787807480554887163328122530580991159816209838743648009938294112013795476909576199586666172465941969911455228714060053135777098443222035149887651840)
private def t39 := Certificate.split 14 t37 t38
private def t40 := Certificate.split 34 t36 t39
private def t41 := Certificate.leaf (weights 29 163093628059413006300621999589584716133691019434772439797091636777691746164229390836611767389447101830707883987266844776854903998921395097732857029163215637587838284558672329955957055439910236675094521856000)
private def t42 := Certificate.leaf (weights 31 362196342575442318314431762629417019261433559799441889223909145728578859477149619910751746654425087977404692971114716429637002666468868765188048293202758438831972226520223588594423806482052646667064010972391954212278304768)
private def t43 := Certificate.split 29 t41 t42
private def t44 := Certificate.leaf (weights 30 21588913096746736272416256756340849662994119577841286476240140279562472424232469811139671123239561283638877873975506802410165919475497723831609073355022225212548822182913931963126272521785727040589646802460616982528)
private def t45 := Certificate.leaf (weights 32 1528345962561383731461476492533180591638980012857420215940928107074419833510765233203947838751643955758090331896374920092233446146193977771208295621567133355506326396508961298741722766801201186018703953096002696277062994706317312)
private def t46 := Certificate.split 32 t44 t45
private def t47 := Certificate.leaf (weights 29 323620241174106730697267376095924533005377817592724104079321652985560365831231292633756472673028289153790995495133411252276344012070852723244976841176412984538564266642383894110575992502126971012462302740480)
private def t48 := Certificate.split 14 t46 t47
private def t49 := Certificate.split 34 t43 t48
private def t50 := Certificate.split 35 t40 t49
private def t51 := Certificate.split 33 t35 t50
private def t52 := Certificate.split 31 t26 t51
private def t53 := Certificate.leaf (weights 32 6076553691263900289776295384066598206385951386027561487824303149054259047152772580989343054766517652848062415735330622872814560846671482448445130388662291529781441596772459141530477728039631337802144882642020500951519813412438016)
private def t54 := Certificate.leaf (weights 28 9722305751105277668806065636414557611371119447194281697223280672341537709612689107329820181072816885619691461249338562560394552191296449612568033515797562956618155176103622696214123229712775267758080)
private def t55 := Certificate.leaf (weights 30 2736585784866234956197256290352484212146171548849386457793999135079202552227595435176564320165667199416860050838229856305552822641065552635127029282144297328830998538661610611131624325889224651539689497967875596288)
private def t56 := Certificate.split 34 t54 t55
private def t57 := Certificate.leaf (weights 33 51076295758728637512195817602658224716561133951967921484618970942048877108623267490481587718205957864401491813629187669926340552184282393684812761491630407526122316608244883024196888696089231980625862451519216080713252008232053739913216)
private def t58 := Certificate.split 31 t56 t57
private def t59 := Certificate.split 32 t53 t58
private def t60 := Certificate.leaf (weights 29 163093632834134860631456089194159394125682855255637310428603210526672064710308709649087705715571208975539925146746239098796292451384318167140090677921615879764262728709773908951891347174125334356510310940672)
private def t61 := Certificate.leaf (weights 27 1149730091511451961099485203917610933400084764810056344396741178942704264793517797907162818754071371362753798394623822497522344906972762064252949523847564001128682249518521431307256218756595712)
private def t62 := Certificate.split 33 t60 t61
private def t63 := Certificate.leaf (weights 27 579494597609943404627387909619588294452690136085417011281424533826451844700163819855035777436925744304794862977577146347458101549158977704324049423928708705608963630651945732740019534210023424)
private def t64 := Certificate.leaf (weights 30 2736585784827043888544012752745619433975389103906580770817224240239108141347502531832593781084872085604101267019342317549230650150867637700449504343142347200688354468597779879115906872979464212000567813740221702144)
private def t65 := Certificate.split 32 t63 t64
private def t66 := Certificate.leaf (weights 33 25639837818435410117762741819797961237087145036744949801649539079483641552721438816243046488132921238400468557560652820781195203323462316532965039335721804900782429456352010838616007380403972137709304819264986774782290427317720874762240)
private def t67 := Certificate.split 33 t65 t66
private def t68 := Certificate.split 34 t62 t67
private def t69 := Certificate.split 35 t59 t68
private def t70 := Certificate.leaf (weights 26 68525104172343952366874577927601779663271120124084653237256668766449769814321423495762578591938675922268505297668552987074062150657171491467252941176961697205407850314344889878977757184)
private def t71 := Certificate.leaf (weights 26 34544719158582782180584496233873061878570305285598929489488506567781751126554454489212456838165905524490412060317755178589483913016276471591602217912733311590752278986971333105503191040)
private def t72 := Certificate.leaf (weights 32 1528438499900423554344127091414591540587872972199197496735765118062059665475605732499467258881844761455391452164580209197840280211077881947391170623319426384533399897400140396344542118150003436343059534017208431300907942463684608)
private def t73 := Certificate.split 7 t71 t72
private def t74 := Certificate.leaf (weights 28 19290438072481680579899729125419428950907001644737040517218824023682262237110077306554497758712778868077960282198311219052406052167991779337553629911945561284068352105544079151549787309641193668755456)
private def t75 := Certificate.split 33 t73 t74
private def t76 := Certificate.leaf (weights 24 122698008606201215466027937215008333199796073940267745314820386647094475402086193118859370784475606535149457033087328468025241622794957381084866946704958313643365298610176)
private def t77 := Certificate.split 35 t75 t76
private def t78 := Certificate.split 34 t70 t77
private def t79 := Certificate.leaf (weights 28 9721137764288264144288212445958043903391471161695950609611258585811921577464355319101183175781211229577589232167989203450885998248828587305237654344975676235734701497333873764828410595000283484401664)
private def t80 := Certificate.leaf (weights 31 91090999847578569956277787258625903232119811561804700410771733746221445331730008986706890786373900969746934525990145603261632173106735337522046451620981422780645205403915377491382277731180208301918715824571321705037840384)
private def t81 := Certificate.split 12 t79 t80
private def t82 := Certificate.leaf (weights 27 1149660474196606994403241863783249927358494728657375116044129944464859741326476517794617851082052350363195151419665390561010686204679065902793429829703784104184516042649381923064273888935428096)
private def t83 := Certificate.split 35 t81 t82
private def t84 := Certificate.split 13 t78 t83
private def t85 := Certificate.split 14 t69 t84
private def t86 := Certificate.leaf (weights 27 1149660440187177392349223980631725428541275366698017981166767679240839735460117672624500968049958665514211414394174086506397411335788718879096391756223418471349748034565072903836570112701267968)
private def t87 := Certificate.leaf (weights 30 5429117929636639888671477150481163872964056211013344231831092864510239362204669750275855834757285434268056846342275007895036907151144735328368689669070912148204913852963801691979460549999320881497424141055894241280)
private def t88 := Certificate.split 12 t86 t87
private def t89 := Certificate.leaf (weights 29 323600645643200071271862628563802550959219276497931715405575677273189288174203165408105000008683869094685684675303305227340711412850085092024622656166031910343266348189970753098068638866615115927774732255232)
private def t90 := Certificate.leaf (weights 31 91085484189726653307803862672240723635310620196782289399935065298539095972656886431915676011090420264217139066718193850974418372367575429288365722893141755819865353454808365422311995293573563783802068961341086308604329984)
private def t91 := Certificate.split 35 t89 t90
private def t92 := Certificate.split 25 t88 t91
private def t93 := Certificate.leaf (weights 29 243356937013464531647017509860375320652725351716117383975307268374041447777449030416456327261559554527433177549788240544672231640784967921080100497258444898730111943679089076995515758605367268231856204582912)
private def t94 := Certificate.leaf (weights 22 435910893546197890493102852391202367702018352477719106555535697005481239968041117264460085957694069118155824058909817889445577380828623427406296440102723584)
private def t95 := Certificate.split 29 t93 t94
private def t96 := Certificate.leaf (weights 33 51076295001125849230565999283504156685750011596394269054786359249525970584202985780676809929991662342486463787714352592757997256967699871752338672523696872370996383397254802938952120459159050591148334633683496100979704042647144793939968)
private def t97 := Certificate.leaf (weights 35 14376698519129535964908098161814198354016824411407036291898833471374227957393033932851512981485442193464284310597373436409555502207870373007360838302959701847197919557039378822890562846524042619599716270229694844981017920055641806576507824179093995520)
private def t98 := Certificate.split 14 t96 t97
private def t99 := Certificate.split 34 t95 t98
private def t100 := Certificate.leaf (weights 32 3044199254971741810966661012645090605398679680728103305682552612635325321420638724617961466979616802897087296952113884117312497689395819806174098785659961109968592417460097683785025425264498490397150338068189051734791198588567552)
private def t101 := Certificate.split 35 t99 t100
private def t102 := Certificate.split 15 t92 t101
private def t103 := Certificate.split 17 t85 t102
private def t104 := Certificate.split 24 t52 t103
private def cx104 : List Row := (stage .c19).model.input
private def cx103 : List Row := ((splitRow 24).flip :: cx104)
private def cx102 : List Row := ((splitRow 17).flip :: cx103)
private def cx101 : List Row := ((splitRow 15).flip :: cx102)
private def cx100 : List Row := ((splitRow 35).flip :: cx101)
private def cx99 : List Row := (splitRow 35 :: cx101)
private def cx98 : List Row := ((splitRow 34).flip :: cx99)
private def cx97 : List Row := ((splitRow 14).flip :: cx98)
private def cx96 : List Row := (splitRow 14 :: cx98)
private def cx95 : List Row := (splitRow 34 :: cx99)
private def cx94 : List Row := ((splitRow 29).flip :: cx95)
private def cx93 : List Row := (splitRow 29 :: cx95)
private def cx92 : List Row := (splitRow 15 :: cx102)
private def cx91 : List Row := ((splitRow 25).flip :: cx92)
private def cx90 : List Row := ((splitRow 35).flip :: cx91)
private def cx89 : List Row := (splitRow 35 :: cx91)
private def cx88 : List Row := (splitRow 25 :: cx92)
private def cx87 : List Row := ((splitRow 12).flip :: cx88)
private def cx86 : List Row := (splitRow 12 :: cx88)
private def cx85 : List Row := (splitRow 17 :: cx103)
private def cx84 : List Row := ((splitRow 14).flip :: cx85)
private def cx83 : List Row := ((splitRow 13).flip :: cx84)
private def cx82 : List Row := ((splitRow 35).flip :: cx83)
private def cx81 : List Row := (splitRow 35 :: cx83)
private def cx80 : List Row := ((splitRow 12).flip :: cx81)
private def cx79 : List Row := (splitRow 12 :: cx81)
private def cx78 : List Row := (splitRow 13 :: cx84)
private def cx77 : List Row := ((splitRow 34).flip :: cx78)
private def cx76 : List Row := ((splitRow 35).flip :: cx77)
private def cx75 : List Row := (splitRow 35 :: cx77)
private def cx74 : List Row := ((splitRow 33).flip :: cx75)
private def cx73 : List Row := (splitRow 33 :: cx75)
private def cx72 : List Row := ((splitRow 7).flip :: cx73)
private def cx71 : List Row := (splitRow 7 :: cx73)
private def cx70 : List Row := (splitRow 34 :: cx78)
private def cx69 : List Row := (splitRow 14 :: cx85)
private def cx68 : List Row := ((splitRow 35).flip :: cx69)
private def cx67 : List Row := ((splitRow 34).flip :: cx68)
private def cx66 : List Row := ((splitRow 33).flip :: cx67)
private def cx65 : List Row := (splitRow 33 :: cx67)
private def cx64 : List Row := ((splitRow 32).flip :: cx65)
private def cx63 : List Row := (splitRow 32 :: cx65)
private def cx62 : List Row := (splitRow 34 :: cx68)
private def cx61 : List Row := ((splitRow 33).flip :: cx62)
private def cx60 : List Row := (splitRow 33 :: cx62)
private def cx59 : List Row := (splitRow 35 :: cx69)
private def cx58 : List Row := ((splitRow 32).flip :: cx59)
private def cx57 : List Row := ((splitRow 31).flip :: cx58)
private def cx56 : List Row := (splitRow 31 :: cx58)
private def cx55 : List Row := ((splitRow 34).flip :: cx56)
private def cx54 : List Row := (splitRow 34 :: cx56)
private def cx53 : List Row := (splitRow 32 :: cx59)
private def cx52 : List Row := (splitRow 24 :: cx104)
private def cx51 : List Row := ((splitRow 31).flip :: cx52)
private def cx50 : List Row := ((splitRow 33).flip :: cx51)
private def cx49 : List Row := ((splitRow 35).flip :: cx50)
private def cx48 : List Row := ((splitRow 34).flip :: cx49)
private def cx47 : List Row := ((splitRow 14).flip :: cx48)
private def cx46 : List Row := (splitRow 14 :: cx48)
private def cx45 : List Row := ((splitRow 32).flip :: cx46)
private def cx44 : List Row := (splitRow 32 :: cx46)
private def cx43 : List Row := (splitRow 34 :: cx49)
private def cx42 : List Row := ((splitRow 29).flip :: cx43)
private def cx41 : List Row := (splitRow 29 :: cx43)
private def cx40 : List Row := (splitRow 35 :: cx50)
private def cx39 : List Row := ((splitRow 34).flip :: cx40)
private def cx38 : List Row := ((splitRow 14).flip :: cx39)
private def cx37 : List Row := (splitRow 14 :: cx39)
private def cx36 : List Row := (splitRow 34 :: cx40)
private def cx35 : List Row := (splitRow 33 :: cx51)
private def cx34 : List Row := ((splitRow 34).flip :: cx35)
private def cx33 : List Row := ((splitRow 32).flip :: cx34)
private def cx32 : List Row := ((splitRow 14).flip :: cx33)
private def cx31 : List Row := (splitRow 14 :: cx33)
private def cx30 : List Row := (splitRow 32 :: cx34)
private def cx29 : List Row := (splitRow 34 :: cx35)
private def cx28 : List Row := ((splitRow 29).flip :: cx29)
private def cx27 : List Row := (splitRow 29 :: cx29)
private def cx26 : List Row := (splitRow 31 :: cx52)
private def cx25 : List Row := ((splitRow 33).flip :: cx26)
private def cx24 : List Row := ((splitRow 27).flip :: cx25)
private def cx23 : List Row := ((splitRow 34).flip :: cx24)
private def cx22 : List Row := (splitRow 34 :: cx24)
private def cx21 : List Row := (splitRow 27 :: cx25)
private def cx20 : List Row := ((splitRow 13).flip :: cx21)
private def cx19 : List Row := ((splitRow 34).flip :: cx20)
private def cx18 : List Row := (splitRow 34 :: cx20)
private def cx17 : List Row := (splitRow 13 :: cx21)
private def cx16 : List Row := (splitRow 33 :: cx26)
private def cx15 : List Row := ((splitRow 34).flip :: cx16)
private def cx14 : List Row := ((splitRow 32).flip :: cx15)
private def cx13 : List Row := ((splitRow 14).flip :: cx14)
private def cx12 : List Row := (splitRow 14 :: cx14)
private def cx11 : List Row := (splitRow 32 :: cx15)
private def cx10 : List Row := ((splitRow 29).flip :: cx11)
private def cx9 : List Row := (splitRow 29 :: cx11)
private def cx8 : List Row := (splitRow 34 :: cx16)
private def cx7 : List Row := ((splitRow 32).flip :: cx8)
private def cx6 : List Row := ((splitRow 29).flip :: cx7)
private def cx5 : List Row := (splitRow 29 :: cx7)
private def cx4 : List Row := (splitRow 32 :: cx8)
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
private theorem v8 : check cx8 t8 = true := Bool.and_eq_true_iff.mpr ⟨v4,v7⟩
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v9,v10⟩
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := Bool.and_eq_true_iff.mpr ⟨v12,v13⟩
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v11,v14⟩
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v8,v15⟩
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
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v31,v32⟩
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v30,v33⟩
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v29,v34⟩
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v37,v38⟩
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v36,v39⟩
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v41,v42⟩
private theorem v44 : check cx44 t44 = true := by decide +kernel
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := Bool.and_eq_true_iff.mpr ⟨v44,v45⟩
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v46,v47⟩
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v43,v48⟩
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v40,v49⟩
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v35,v50⟩
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v26,v51⟩
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v54,v55⟩
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := Bool.and_eq_true_iff.mpr ⟨v56,v57⟩
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v53,v58⟩
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := Bool.and_eq_true_iff.mpr ⟨v60,v61⟩
private theorem v63 : check cx63 t63 = true := by decide +kernel
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := Bool.and_eq_true_iff.mpr ⟨v63,v64⟩
private theorem v66 : check cx66 t66 = true := by decide +kernel
private theorem v67 : check cx67 t67 = true := Bool.and_eq_true_iff.mpr ⟨v65,v66⟩
private theorem v68 : check cx68 t68 = true := Bool.and_eq_true_iff.mpr ⟨v62,v67⟩
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v59,v68⟩
private theorem v70 : check cx70 t70 = true := by decide +kernel
private theorem v71 : check cx71 t71 = true := by decide +kernel
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v71,v72⟩
private theorem v74 : check cx74 t74 = true := by decide +kernel
private theorem v75 : check cx75 t75 = true := Bool.and_eq_true_iff.mpr ⟨v73,v74⟩
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := Bool.and_eq_true_iff.mpr ⟨v75,v76⟩
private theorem v78 : check cx78 t78 = true := Bool.and_eq_true_iff.mpr ⟨v70,v77⟩
private theorem v79 : check cx79 t79 = true := by decide +kernel
private theorem v80 : check cx80 t80 = true := by decide +kernel
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v79,v80⟩
private theorem v82 : check cx82 t82 = true := by decide +kernel
private theorem v83 : check cx83 t83 = true := Bool.and_eq_true_iff.mpr ⟨v81,v82⟩
private theorem v84 : check cx84 t84 = true := Bool.and_eq_true_iff.mpr ⟨v78,v83⟩
private theorem v85 : check cx85 t85 = true := Bool.and_eq_true_iff.mpr ⟨v69,v84⟩
private theorem v86 : check cx86 t86 = true := by decide +kernel
private theorem v87 : check cx87 t87 = true := by decide +kernel
private theorem v88 : check cx88 t88 = true := Bool.and_eq_true_iff.mpr ⟨v86,v87⟩
private theorem v89 : check cx89 t89 = true := by decide +kernel
private theorem v90 : check cx90 t90 = true := by decide +kernel
private theorem v91 : check cx91 t91 = true := Bool.and_eq_true_iff.mpr ⟨v89,v90⟩
private theorem v92 : check cx92 t92 = true := Bool.and_eq_true_iff.mpr ⟨v88,v91⟩
private theorem v93 : check cx93 t93 = true := by decide +kernel
private theorem v94 : check cx94 t94 = true := by decide +kernel
private theorem v95 : check cx95 t95 = true := Bool.and_eq_true_iff.mpr ⟨v93,v94⟩
private theorem v96 : check cx96 t96 = true := by decide +kernel
private theorem v97 : check cx97 t97 = true := by decide +kernel
private theorem v98 : check cx98 t98 = true := Bool.and_eq_true_iff.mpr ⟨v96,v97⟩
private theorem v99 : check cx99 t99 = true := Bool.and_eq_true_iff.mpr ⟨v95,v98⟩
private theorem v100 : check cx100 t100 = true := by decide +kernel
private theorem v101 : check cx101 t101 = true := Bool.and_eq_true_iff.mpr ⟨v99,v100⟩
private theorem v102 : check cx102 t102 = true := Bool.and_eq_true_iff.mpr ⟨v92,v101⟩
private theorem v103 : check cx103 t103 = true := Bool.and_eq_true_iff.mpr ⟨v85,v102⟩
private theorem v104 : check cx104 t104 = true := Bool.and_eq_true_iff.mpr ⟨v52,v103⟩
theorem reject (x : List Int) (h : Holds (stage .c19).model.input x) : False := sound t104 v104 h
end Case19

end FleetHelpers.ElevenBroadCases
