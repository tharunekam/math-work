import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case29
private def t0 := Certificate.leaf (weights 28 9721137765541375960881136315305609296359536811431589829417968922098754435069068889429199217418341819772772406158895870860142734659581767237446129234654175806039368929569537227941982806842376789721088)
private def t1 := Certificate.leaf (weights 32 2286318854816391403271382030935264831471780967240126547581924938512321096793091909829020505806647922582358706775667354870039490263405484950284770065245897341428176678787365432098625763927430002206163937704032804767806492319440896)
private def t2 := Certificate.split 32 t0 t1
private def t3 := Certificate.leaf (weights 26 34548867663559642769176340756849607365076011893597933822279661372683992034338306388775017888506643798472565607977480845833542723007723111580957257888327658910630048280189491473679396864)
private def t4 := Certificate.leaf (weights 27 579703432661800419102318085865995014953217235760236282021350637209467381086534144586042697768279979810298313538974295286310293796959165574755043225381163833980447083841530976178835875688366080)
private def t5 := Certificate.leaf (weights 28 19293942026597579105334610992528647662369779061462327654264182429542876922161315459750512395540781257649510469105779953412836587452912989858390626232275103673615740808410211522411309544427041662713856)
private def t6 := Certificate.split 7 t4 t5
private def t7 := Certificate.split 13 t3 t6
private def t8 := Certificate.leaf (weights 31 68509920827390032106072300230753064307094668669300168546351448720120393077921761603164067674148417512039628544970108659683831334064007146365047185941341317170682025309998893114068529206330348507340628821780901289021943808)
private def t9 := Certificate.split 30 t7 t8
private def t10 := Certificate.leaf (weights 22 221490715150959507239996136440766875230416477445074552211448277029752540055506064424452897089505834611797810242154190882636645341304057110793871945461932032)
private def t11 := Certificate.leaf (weights 31 45917806465520986195607556967904648287691933803085443025336589723852566874265883964968329878274625896330273412394824893955603174290844091025437497113438542833069737134267058018516307180387578814034611026258266086224961536)
private def t12 := Certificate.split 33 t10 t11
private def t13 := Certificate.split 29 t9 t12
private def t14 := Certificate.leaf (weights 24 122712750646922960244130997763299263425674123100669677063206775422957664920654435479442670643468482819915576773789361011775611091816065039947540648219020529129765258403840)
private def t15 := Certificate.leaf (weights 27 1149799674870813055009924585154855351914002844761307357977941392571241597536535092540408394441619018796350226296535496190060098583388298822686905553004067362889976324456935057594296227732668416)
private def t16 := Certificate.split 33 t14 t15
private def t17 := Certificate.split 27 t13 t16
private def t18 := Certificate.split 34 t2 t17
private def t19 := Certificate.leaf (weights 28 19290438071994393211133912187231955175518248484193619089135563351311941477996006866891295829863727189702140850682372020477660560480854065485093305686797510799813209992541777481167083932149721310707712)
private def t20 := Certificate.leaf (weights 27 579494580650872265008010697952844031000705969380309728879597053283832810603185941223744322949835359632127313444382376554775460209583582667439588289192265981545386842706096376375857222747430912)
private def t21 := Certificate.split 6 t19 t20
private def t22 := Certificate.leaf (weights 20 786707022797243576319842169860891425390908499456834515544969727970544709195869499598918328246271680827316031431010691503179551213797020540928)
private def t23 := Certificate.leaf (weights 29 163113223604335484069186562062413570181791875626854293199871421734277652762693468533678694131577061338824203013717911948284522310066504151453546236689467026627046068538062233953517009866801875432569852403712)
private def t24 := Certificate.split 32 t22 t23
private def t25 := Certificate.split 34 t21 t24
private def t26 := Certificate.leaf (weights 26 34544719160561425392369342171992658878898473296304156420850929312422866636731071658855878709994114387155496029964171503171671644977241060382788273644402536886340662912768630367576928256)
private def t27 := Certificate.leaf (weights 27 579564215016076703988923776855391549834058901337587221216700996943981839883719908764592314987802329718122540282662217855191138850482292286742977994377112666375398784911240921909415611375558656)
private def t28 := Certificate.split 6 t26 t27
private def t29 := Certificate.leaf (weights 22 221490715175933492665392692849048836716493421208479196402669184020556522775651483764474539236488110756281840187016668860043905273493548460990729872753041408)
private def t30 := Certificate.leaf (weights 28 9723473736042623709105942222801216033466733997606079973496049905598221143293824101720836407326820380182839631969509917614387069209369652117991305463982124582437626278255504000771234869157623922434048)
private def t31 := Certificate.split 31 t29 t30
private def t32 := Certificate.split 33 t28 t31
private def t33 := Certificate.leaf (weights 36 601576475965275609155255402045537463327030046618905816738288039874339658824074878189773395188660549022022084657121465804495606083748573328555735092031699018680808864137337734311542688130210534336549257693239938640482399973591586008170842864518843783933198336)
private def t34 := Certificate.leaf (weights 24 62358835937373075970164508684830626920264324581425327080381228912811938579878580561990745845326549143343654756887567628177591818874748733751807520499195996703186434924544)
private def t35 := Certificate.leaf (weights 30 2737243382176019271431642160360062649915698497208493931517648404176100384095321122694088165838718100443254324589001054435483413337018836487668401894745477143195848101295462162668590898630564677088608427053934452736)
private def t36 := Certificate.split 5 t34 t35
private def t37 := Certificate.split 6 t33 t36
private def t38 := Certificate.leaf (weights 24 62344093894893728151895612757675124793128457852907940839162227126093921171783619715244688793008735445299623078350384410226150803675796858690079891909461064227922894659584)
private def t39 := Certificate.leaf (weights 30 2736914543399272794859018085377716873143899625707212756955080549045163766757010878925178471949635564967255047301567880904356490793058182956030714539823000945832665583168702839380697797928735373823175031762838364160)
private def t40 := Certificate.split 11 t38 t39
private def t41 := Certificate.split 12 t37 t40
private def t42 := Certificate.split 13 t32 t41
private def t43 := Certificate.split 14 t25 t42
private def t44 := Certificate.split 35 t18 t43
private def t45 := Certificate.leaf (weights 31 271816860542606427941924956401261032803767529746645358729035683546899667658065212189328425643252558484723497357190058146366603126515361556983567728761570106630469865087959979092797864876037410994065398272101615828897759232)
private def t46 := Certificate.leaf (weights 21 25985435708745240531111956010788573372706513022804781425160679239381677064321101096498109487725622287299184228944587772416641714103759638052103802880)
private def t47 := Certificate.leaf (weights 29 644712648884328199295388617015926939742881256106250755185491961796715163785342409153771101775495172947669659552781720545949877496304066645877414603133117267864680798823541234484525119180552559755098677395456)
private def t48 := Certificate.leaf (weights 29 484186050128840438545260608410748836003686277985518087317320714315512508033256502510836327524695493544482906075696727605554671376419333659176673498523520397460701125539266188840352448804475337187121300529152)
private def t49 := Certificate.split 33 t47 t48
private def t50 := Certificate.split 35 t46 t49
private def t51 := Certificate.leaf (weights 32 1528438499878362290242556844769082226341132697193802902097764630388367560266762865392490638083730238907804151213201716624979332906252352774404135028612495718129609298908066692793074849464724620263914231691990744908166029419520000)
private def t52 := Certificate.leaf (weights 36 361335926702624180582203513678518915077362014798227449020954300140606806029768691980389528318076572357683059768330795904206713403621741976034990954607054232150453844486502311491463893396874384954000324973958442893047181451619853572903310534883507855740157952)
private def t53 := Certificate.split 19 t51 t52
private def t54 := Certificate.leaf (weights 30 10816483849961950519879326923983045948783032833183428788728629980779007654429131127315834686102918220374382312235082504388486114185539544252615491990559067682356239715680027779998954031622889704267310444130259197952)
private def t55 := Certificate.leaf (weights 26 34548868674398993575016133385977401268465615562896900264669291343373439705233918856781278174759534390355495758845991356680145142727748899844269931629077840050920232448353466692006862848)
private def t56 := Certificate.leaf (weights 28 9724641720910369335538774757249243959684167151794620557443502963397905305917073617996711004491304983245067201394970522983571713072754061301758505811507939800742369403323301159571195065391664838221824)
private def t57 := Certificate.split 35 t55 t56
private def t58 := Certificate.split 23 t54 t57
private def t59 := Certificate.split 33 t53 t58
private def t60 := Certificate.split 28 t50 t59
private def t61 := Certificate.leaf (weights 34 856918008275599672729762500612808767651557240112887726122147817378288036735406642398576130674185934527706949786714987234618422634680586236020565971389157242191272237895699760836894728626527944536934474761404118728250751189836480215706933174272)
private def t62 := Certificate.leaf (weights 29 644673486525740722888814749215663245475484831270954758142827828053884088724930110850892413330867870349093937996296335085290520383047964386489635183913135503309090009116384126986452269631475270418349540016128)
private def t63 := Certificate.split 32 t61 t62
private def t64 := Certificate.split 34 t60 t63
private def t65 := Certificate.split 11 t45 t64
private def t66 := Certificate.split 17 t44 t65
private def t67 := Certificate.leaf (weights 34 856918046427180788410482035267517833139262895887523305409895324273211758325946674937166176712418921617016736886804041355321143798352737675061310647160244715623034240610998878860497828532967759301828416387737099585272757158719316888526700748800)
private def t68 := Certificate.leaf (weights 28 9721137764845202704543078702986812112726026021234128104101140670623497299698753410102481406599961267639268409945074982447354347213594093829474235416422598227131286434332832855823925260144690597994496)
private def t69 := Certificate.split 34 t67 t68
private def t70 := Certificate.leaf (weights 21 13195631897728478899027456756449414637964909124713511482860633112866326381172533824610706305036369252892206791201274130413193711841301573158632955904)
private def t71 := Certificate.leaf (weights 24 122698008592141894547539736133896029472941046753852036768528961989164618240053489840390145121263806758131148557268811143945704663037153951661815680554015176510365115621376)
private def t72 := Certificate.split 34 t70 t71
private def t73 := Certificate.split 25 t69 t72
private def t74 := Certificate.leaf (weights 31 45912290807997667769118806501734140518519832803235515150542951216691641820720315049210542797430471448379320673216764000915694027826809702125035800667121196772135167985339463741706643980441988056073177584635982181021274112)
private def t75 := Certificate.leaf (weights 29 644693062918048480880490903777634871634123231257906245651366865136982292570254856430914983524251466824025877147932891200519598065943301311901211983714790451134923615753016943079903153331099261798615296802816)
private def t76 := Certificate.split 29 t74 t75
private def t77 := Certificate.leaf (weights 33 38358065272312268368473818940847005605042489275541496052110383965075231024899945053741851403386183976635583547171620122267683641168418361175640336172555768408706449222687948768010403271200160544145955192372474380373500145935679330738176)
private def t78 := Certificate.split 20 t76 t77
private def t79 := Certificate.leaf (weights 33 38358065271664507248913727776501416859579084224375708205842925530983671353047800963180134046499697313013663172972862665252669361925313848730839628421140423664936548383220591856917783071579587947923763758721042828722954980469390587240448)
private def t80 := Certificate.leaf (weights 31 91091002540110634287009210462990197780940014808384244688743188998437525858618857966486001002383515702539079814044863089840097504581899230887623907415902826338324802335200451160473587825382368606578623208052734040211472384)
private def t81 := Certificate.split 31 t79 t80
private def t82 := Certificate.split 33 t78 t81
private def t83 := Certificate.split 35 t73 t82
private def t84 := Certificate.leaf (weights 27 579355346025331850647030749206035110768149547992029587322978194269261339434119851624715312569600866282174054373266713451599225102170920776786928558858801562936553757653709755962765460295925760)
private def t85 := Certificate.leaf (weights 36 301261114632180379463728409764241565824722223064635385541027540062233773225185633880513715861570304600606291110343107370594295922412201746275376074703403834227442572074548442230032436783141836296835657024755757405590546062824039554041124288517934913400365056)
private def t86 := Certificate.leaf (weights 28 19289269515220355061087443865321569871456158410434216691320931883198278223234901159535340519526775887095215386600384009428676680068396742029813329504769709558785550500030765158742989431514509160235008)
private def t87 := Certificate.split 33 t85 t86
private def t88 := Certificate.split 34 t84 t87
private def t89 := Certificate.leaf (weights 24 122698008609715991815627757372693258408080985423318742633096239379190421167432198505792848062081942396976252511975838054378794868062385022082822052815032535659117866393600)
private def t90 := Certificate.leaf (weights 24 122698008609715991815627757372692514079777707802197559095771721796379197707082796780400381863346854014085953224082247278783578439539416008268118214332318743523464593809408)
private def t91 := Certificate.split 31 t89 t90
private def t92 := Certificate.leaf (weights 32 1528345917415772652476245874871480915567298769671406275447345180927630725016957792647001408044697474271133112573661244310110806755007140362320792141877214933214697263270359521933132503744123527846364198503605643878891259550523392)
private def t93 := Certificate.leaf (weights 31 181464962180148584861404862288848186636325155092699017479658109226779104614148310381357489144120409143084804684491580143727139627900584409985984805174225823873599559220927572168322561328588812447831450050805256916891107328)
private def t94 := Certificate.split 13 t92 t93
private def t95 := Certificate.leaf (weights 31 68504403831819724554785933200461766451965099850301482467628980914678126079355582989502584176992693569024626502981718476184242469226186452925264320211718946922572073216189354491751825552379865485291002827119173268114784256)
private def t96 := Certificate.leaf (weights 33 51077845624424589636534056254190165339674861868082190280723239653380471823090782348804526340467525545630744118880369204978509421759532697412355548250532295031446804475059690551019080436888953808180845704797308444808792208695174772064256)
private def t97 := Certificate.split 31 t95 t96
private def t98 := Certificate.split 33 t94 t97
private def t99 := Certificate.split 18 t91 t98
private def t100 := Certificate.split 35 t88 t99
private def t101 := Certificate.split 32 t83 t100
private def t102 := Certificate.split 22 t66 t101
private def cx102 : List Row := (stage .c29).model.input
private def cx101 : List Row := ((splitRow 22).flip :: cx102)
private def cx100 : List Row := ((splitRow 32).flip :: cx101)
private def cx99 : List Row := ((splitRow 35).flip :: cx100)
private def cx98 : List Row := ((splitRow 18).flip :: cx99)
private def cx97 : List Row := ((splitRow 33).flip :: cx98)
private def cx96 : List Row := ((splitRow 31).flip :: cx97)
private def cx95 : List Row := (splitRow 31 :: cx97)
private def cx94 : List Row := (splitRow 33 :: cx98)
private def cx93 : List Row := ((splitRow 13).flip :: cx94)
private def cx92 : List Row := (splitRow 13 :: cx94)
private def cx91 : List Row := (splitRow 18 :: cx99)
private def cx90 : List Row := ((splitRow 31).flip :: cx91)
private def cx89 : List Row := (splitRow 31 :: cx91)
private def cx88 : List Row := (splitRow 35 :: cx100)
private def cx87 : List Row := ((splitRow 34).flip :: cx88)
private def cx86 : List Row := ((splitRow 33).flip :: cx87)
private def cx85 : List Row := (splitRow 33 :: cx87)
private def cx84 : List Row := (splitRow 34 :: cx88)
private def cx83 : List Row := (splitRow 32 :: cx101)
private def cx82 : List Row := ((splitRow 35).flip :: cx83)
private def cx81 : List Row := ((splitRow 33).flip :: cx82)
private def cx80 : List Row := ((splitRow 31).flip :: cx81)
private def cx79 : List Row := (splitRow 31 :: cx81)
private def cx78 : List Row := (splitRow 33 :: cx82)
private def cx77 : List Row := ((splitRow 20).flip :: cx78)
private def cx76 : List Row := (splitRow 20 :: cx78)
private def cx75 : List Row := ((splitRow 29).flip :: cx76)
private def cx74 : List Row := (splitRow 29 :: cx76)
private def cx73 : List Row := (splitRow 35 :: cx83)
private def cx72 : List Row := ((splitRow 25).flip :: cx73)
private def cx71 : List Row := ((splitRow 34).flip :: cx72)
private def cx70 : List Row := (splitRow 34 :: cx72)
private def cx69 : List Row := (splitRow 25 :: cx73)
private def cx68 : List Row := ((splitRow 34).flip :: cx69)
private def cx67 : List Row := (splitRow 34 :: cx69)
private def cx66 : List Row := (splitRow 22 :: cx102)
private def cx65 : List Row := ((splitRow 17).flip :: cx66)
private def cx64 : List Row := ((splitRow 11).flip :: cx65)
private def cx63 : List Row := ((splitRow 34).flip :: cx64)
private def cx62 : List Row := ((splitRow 32).flip :: cx63)
private def cx61 : List Row := (splitRow 32 :: cx63)
private def cx60 : List Row := (splitRow 34 :: cx64)
private def cx59 : List Row := ((splitRow 28).flip :: cx60)
private def cx58 : List Row := ((splitRow 33).flip :: cx59)
private def cx57 : List Row := ((splitRow 23).flip :: cx58)
private def cx56 : List Row := ((splitRow 35).flip :: cx57)
private def cx55 : List Row := (splitRow 35 :: cx57)
private def cx54 : List Row := (splitRow 23 :: cx58)
private def cx53 : List Row := (splitRow 33 :: cx59)
private def cx52 : List Row := ((splitRow 19).flip :: cx53)
private def cx51 : List Row := (splitRow 19 :: cx53)
private def cx50 : List Row := (splitRow 28 :: cx60)
private def cx49 : List Row := ((splitRow 35).flip :: cx50)
private def cx48 : List Row := ((splitRow 33).flip :: cx49)
private def cx47 : List Row := (splitRow 33 :: cx49)
private def cx46 : List Row := (splitRow 35 :: cx50)
private def cx45 : List Row := (splitRow 11 :: cx65)
private def cx44 : List Row := (splitRow 17 :: cx66)
private def cx43 : List Row := ((splitRow 35).flip :: cx44)
private def cx42 : List Row := ((splitRow 14).flip :: cx43)
private def cx41 : List Row := ((splitRow 13).flip :: cx42)
private def cx40 : List Row := ((splitRow 12).flip :: cx41)
private def cx39 : List Row := ((splitRow 11).flip :: cx40)
private def cx38 : List Row := (splitRow 11 :: cx40)
private def cx37 : List Row := (splitRow 12 :: cx41)
private def cx36 : List Row := ((splitRow 6).flip :: cx37)
private def cx35 : List Row := ((splitRow 5).flip :: cx36)
private def cx34 : List Row := (splitRow 5 :: cx36)
private def cx33 : List Row := (splitRow 6 :: cx37)
private def cx32 : List Row := (splitRow 13 :: cx42)
private def cx31 : List Row := ((splitRow 33).flip :: cx32)
private def cx30 : List Row := ((splitRow 31).flip :: cx31)
private def cx29 : List Row := (splitRow 31 :: cx31)
private def cx28 : List Row := (splitRow 33 :: cx32)
private def cx27 : List Row := ((splitRow 6).flip :: cx28)
private def cx26 : List Row := (splitRow 6 :: cx28)
private def cx25 : List Row := (splitRow 14 :: cx43)
private def cx24 : List Row := ((splitRow 34).flip :: cx25)
private def cx23 : List Row := ((splitRow 32).flip :: cx24)
private def cx22 : List Row := (splitRow 32 :: cx24)
private def cx21 : List Row := (splitRow 34 :: cx25)
private def cx20 : List Row := ((splitRow 6).flip :: cx21)
private def cx19 : List Row := (splitRow 6 :: cx21)
private def cx18 : List Row := (splitRow 35 :: cx44)
private def cx17 : List Row := ((splitRow 34).flip :: cx18)
private def cx16 : List Row := ((splitRow 27).flip :: cx17)
private def cx15 : List Row := ((splitRow 33).flip :: cx16)
private def cx14 : List Row := (splitRow 33 :: cx16)
private def cx13 : List Row := (splitRow 27 :: cx17)
private def cx12 : List Row := ((splitRow 29).flip :: cx13)
private def cx11 : List Row := ((splitRow 33).flip :: cx12)
private def cx10 : List Row := (splitRow 33 :: cx12)
private def cx9 : List Row := (splitRow 29 :: cx13)
private def cx8 : List Row := ((splitRow 30).flip :: cx9)
private def cx7 : List Row := (splitRow 30 :: cx9)
private def cx6 : List Row := ((splitRow 13).flip :: cx7)
private def cx5 : List Row := ((splitRow 7).flip :: cx6)
private def cx4 : List Row := (splitRow 7 :: cx6)
private def cx3 : List Row := (splitRow 13 :: cx7)
private def cx2 : List Row := (splitRow 34 :: cx18)
private def cx1 : List Row := ((splitRow 32).flip :: cx2)
private def cx0 : List Row := (splitRow 32 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v3,v6⟩
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v10,v11⟩
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v9,v12⟩
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v13,v16⟩
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v2,v17⟩
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := by decide +kernel
private theorem v21 : check cx21 t21 = true := Bool.and_eq_true_iff.mpr ⟨v19,v20⟩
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
private theorem v35 : check cx35 t35 = true := by decide +kernel
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v34,v35⟩
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v33,v36⟩
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v38,v39⟩
private theorem v41 : check cx41 t41 = true := Bool.and_eq_true_iff.mpr ⟨v37,v40⟩
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v32,v41⟩
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v25,v42⟩
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v18,v43⟩
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v47,v48⟩
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v46,v49⟩
private theorem v51 : check cx51 t51 = true := by decide +kernel
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v51,v52⟩
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := by decide +kernel
private theorem v57 : check cx57 t57 = true := Bool.and_eq_true_iff.mpr ⟨v55,v56⟩
private theorem v58 : check cx58 t58 = true := Bool.and_eq_true_iff.mpr ⟨v54,v57⟩
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v53,v58⟩
private theorem v60 : check cx60 t60 = true := Bool.and_eq_true_iff.mpr ⟨v50,v59⟩
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := by decide +kernel
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v61,v62⟩
private theorem v64 : check cx64 t64 = true := Bool.and_eq_true_iff.mpr ⟨v60,v63⟩
private theorem v65 : check cx65 t65 = true := Bool.and_eq_true_iff.mpr ⟨v45,v64⟩
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v44,v65⟩
private theorem v67 : check cx67 t67 = true := by decide +kernel
private theorem v68 : check cx68 t68 = true := by decide +kernel
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v67,v68⟩
private theorem v70 : check cx70 t70 = true := by decide +kernel
private theorem v71 : check cx71 t71 = true := by decide +kernel
private theorem v72 : check cx72 t72 = true := Bool.and_eq_true_iff.mpr ⟨v70,v71⟩
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v69,v72⟩
private theorem v74 : check cx74 t74 = true := by decide +kernel
private theorem v75 : check cx75 t75 = true := by decide +kernel
private theorem v76 : check cx76 t76 = true := Bool.and_eq_true_iff.mpr ⟨v74,v75⟩
private theorem v77 : check cx77 t77 = true := by decide +kernel
private theorem v78 : check cx78 t78 = true := Bool.and_eq_true_iff.mpr ⟨v76,v77⟩
private theorem v79 : check cx79 t79 = true := by decide +kernel
private theorem v80 : check cx80 t80 = true := by decide +kernel
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v79,v80⟩
private theorem v82 : check cx82 t82 = true := Bool.and_eq_true_iff.mpr ⟨v78,v81⟩
private theorem v83 : check cx83 t83 = true := Bool.and_eq_true_iff.mpr ⟨v73,v82⟩
private theorem v84 : check cx84 t84 = true := by decide +kernel
private theorem v85 : check cx85 t85 = true := by decide +kernel
private theorem v86 : check cx86 t86 = true := by decide +kernel
private theorem v87 : check cx87 t87 = true := Bool.and_eq_true_iff.mpr ⟨v85,v86⟩
private theorem v88 : check cx88 t88 = true := Bool.and_eq_true_iff.mpr ⟨v84,v87⟩
private theorem v89 : check cx89 t89 = true := by decide +kernel
private theorem v90 : check cx90 t90 = true := by decide +kernel
private theorem v91 : check cx91 t91 = true := Bool.and_eq_true_iff.mpr ⟨v89,v90⟩
private theorem v92 : check cx92 t92 = true := by decide +kernel
private theorem v93 : check cx93 t93 = true := by decide +kernel
private theorem v94 : check cx94 t94 = true := Bool.and_eq_true_iff.mpr ⟨v92,v93⟩
private theorem v95 : check cx95 t95 = true := by decide +kernel
private theorem v96 : check cx96 t96 = true := by decide +kernel
private theorem v97 : check cx97 t97 = true := Bool.and_eq_true_iff.mpr ⟨v95,v96⟩
private theorem v98 : check cx98 t98 = true := Bool.and_eq_true_iff.mpr ⟨v94,v97⟩
private theorem v99 : check cx99 t99 = true := Bool.and_eq_true_iff.mpr ⟨v91,v98⟩
private theorem v100 : check cx100 t100 = true := Bool.and_eq_true_iff.mpr ⟨v88,v99⟩
private theorem v101 : check cx101 t101 = true := Bool.and_eq_true_iff.mpr ⟨v83,v100⟩
private theorem v102 : check cx102 t102 = true := Bool.and_eq_true_iff.mpr ⟨v66,v101⟩
theorem reject (x : List Int) (h : Holds (stage .c29).model.input x) : False := sound t102 v102 h
end Case29

end FleetHelpers.ElevenBroadCases
