import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case3
private def t0 := Certificate.leaf (weights 25 1039035077885921121347199052295182180486514325281545327169644934885725738030315365918011942883146123514584456129694454111059981685331993584246117173543941818867306210305821913088)
private def t1 := Certificate.leaf (weights 28 19258901625595409446364341925476112038902282915516209533635370735448850975294738322598824500956587145227691031209181435521336751543928813447298534194862661779733642985173120688463791504904756618346496)
private def t2 := Certificate.split 17 t0 t1
private def t3 := Certificate.leaf (weights 20 1543828755335912939096362667301067482363051289497241975579555492377079814119810072863395701945235681364818788908160375022395122189829943603200)
private def t4 := Certificate.leaf (weights 26 255386097372984049374668875455213592626002058867226214020826180610378865955184661311990853153301539452936056512352516923366610049840705438753855601229307516890492800113825975006601961472)
private def t5 := Certificate.leaf (weights 28 19260069895546025332744433258037325886313037661629810455601600056555224191187396084897907107395325486869695169683081869261346639999764603328369452239950550151374862520037870887625530666009215857868800)
private def t6 := Certificate.split 23 t4 t5
private def t7 := Certificate.split 12 t3 t6
private def t8 := Certificate.split 24 t2 t7
private def t9 := Certificate.leaf (weights 28 19260069895894145928849427285218981557701936491477986602175127952318707437884137956430250750069047253270268535171666902976196006727739352306588092568613608301383389397620202808676281661191614483185664)
private def t10 := Certificate.leaf (weights 19 92030455231962632636377938448570512344925910881915430463024628693068999524973716384358297810134845449838385529718697476833233904607232)
private def t11 := Certificate.split 24 t9 t10
private def t12 := Certificate.leaf (weights 26 170408165002137028385700362417286919703620087303168867781744664717371831506275822413575016070752192745209375209897171836810176527191583132375705377505836911634473372194711129816366628864)
private def t13 := Certificate.leaf (weights 22 434653924270768598646747629459931385831433208870803458197208731573208526440753795951117366001646175317771632290625868750651303642809898276722257133435887616)
private def t14 := Certificate.split 16 t12 t13
private def t15 := Certificate.leaf (weights 23 14489666150011731550787530949637631360371644059271789818098543582906014504232409824124951994370470655401808929000447645470010199334640801380690050492356283420655616)
private def t16 := Certificate.split 11 t14 t15
private def t17 := Certificate.split 17 t11 t16
private def t18 := Certificate.leaf (weights 25 2052347732721233997402807615979278327585107037995939196255128665294243053492280218658034245517037350040761072014299675010907925345394183168104253423396977576906864480712103305216)
private def t19 := Certificate.leaf (weights 26 102418347338963963294374488036970751758529679405818994392848408571937369556026898005440711150251236770918273371994589805064521977611880617387808637608317608560684948063818581243169103872)
private def t20 := Certificate.split 19 t18 t19
private def t21 := Certificate.leaf (weights 25 8130492409438862278573358364603541162844056779222751456118359402414821102361110561595496683196199705706295354204327657836289297334234029904272864830584467657540511470892533972992)
private def t22 := Certificate.split 24 t20 t21
private def t23 := Certificate.split 20 t17 t22
private def t24 := Certificate.split 21 t8 t23
private def t25 := Certificate.leaf (weights 28 52748530884260368254140802134221817381080185436285688809981098854561560564707149567471604385278041975283313166614323245582986923138437036285191162236377338199520707770621013384907553300146355464908800)
private def t26 := Certificate.leaf (weights 25 4078725893317483925946423317124509114424889829443744343925440436363248558225896332805004333879780665753164743649195801705748307506724980927471739895715504232124010032169503170560)
private def t27 := Certificate.leaf (weights 28 38397501953975376437681439845983463553666685468255016473400761283404691208336346041135084625083109762854013920254463380996539701171627409831041796264006696756048067917882083351293650421849899915051008)
private def t28 := Certificate.split 20 t26 t27
private def t29 := Certificate.split 21 t25 t28
private def t30 := Certificate.leaf (weights 26 34436831750576580952866294088103086070282418960423764233351732646216681247953298615890277559051097435165071386856559326002480704829081557840811012987395470470764306410417365490916667392)
private def t31 := Certificate.leaf (weights 23 10891414023107333848087247398946493460724195370104704291150236433486361854190160405842475649351125513175884958514030531394938318723752777940843441843312908218413056)
private def t32 := Certificate.split 21 t30 t31
private def t33 := Certificate.leaf (weights 26 51429098005391577548931792903979591583268421506931467103552139184802718232555534458437854123740486634148958352737415844582349770724169592210249759016901632010577389010313205264108498944)
private def t34 := Certificate.split 4 t32 t33
private def t35 := Certificate.split 13 t29 t34
private def t36 := Certificate.leaf (weights 21 25901149259474138645595738804172611137051599728707329957856432065564874512804359513007607234359691476977768227464890006116715527218136379861235687424)
private def t37 := Certificate.leaf (weights 20 782241325564264594362705409965463792256448709816698514994252352471819342489242615174338962586832185039023308912972749473471483846627759759360)
private def t38 := Certificate.leaf (weights 19 46636307003121931953919862830866428735748145622122574230376939299314113304598254746536512247956197204895325856533061485798485137567744)
private def t39 := Certificate.leaf (weights 27 2859113810079266753826154559768754129477200336619669462944569286903873660138332571399716035646174601544622287838693111860774196882740793661348215827556912748868431691226463489787415662495309824)
private def t40 := Certificate.split 5 t38 t39
private def t41 := Certificate.split 12 t37 t40
private def t42 := Certificate.leaf (weights 25 6104856662981448751762257909826497513888230308797865144662722074260132271180563332717782203530379148374407119839402326152217861909974849787665293780016432840013836150773680988160)
private def t43 := Certificate.split 21 t41 t42
private def t44 := Certificate.leaf (weights 28 76668859263521944405616956185396704393912512184822644800444967600853209501151869364706647630495820596777516428947218290542794735012769179432517513482509134565029380193302458204547413358616624079372288)
private def t45 := Certificate.split 17 t43 t44
private def t46 := Certificate.split 11 t36 t45
private def t47 := Certificate.split 24 t35 t46
private def t48 := Certificate.leaf (weights 26 136407029363420785788462387367847473982351598986930567982949151309681726341384366606381963637368810399760289997067960936987640877922842217145181913430322365523000540655071996802645409792)
private def t49 := Certificate.leaf (weights 25 4078231111438160844591733209224564814170160669689564545712223308138043335432534872030950878422140707189581672692700814399218626789511166085211389238132260382353261195289394429952)
private def t50 := Certificate.split 21 t48 t49
private def t51 := Certificate.leaf (weights 28 38395165984239919185950396470477776086236197693924604325206576230543667836794835563606993362571009669928807978248956582904926054189012077561996307640207421708263240362576847786860402322045698868002816)
private def t52 := Certificate.leaf (weights 23 7290525383961217057462287839863460721221607287574620040163460752951324643959833046460524851601594655150719666723336684608712163288231657910528208590147728055476224)
private def t53 := Certificate.split 22 t51 t52
private def t54 := Certificate.split 24 t50 t53
private def t55 := Certificate.split 25 t47 t54
private def t56 := Certificate.split 27 t24 t55
private def t57 := Certificate.leaf (weights 29 884953886424947597836761911398312931195560993591656993277856992799108287892363360541497396489099886568363790459632176717804745888906905181425203169409485060612551450470287112125035350283986234531435555926016)
private def t58 := Certificate.leaf (weights 24 363877798405160853107515327864404911916281095017107396785551345969375422617042274259125378915416122242416769129690029716594885698609722017148927765150527269252104359804928)
private def t59 := Certificate.leaf (weights 25 2052595063284865943717829918328784886994039420015490918620618637566638507800206378854333030435297210174521446404214246870077506641264743709786428005648873078232494697244883165184)
private def t60 := Certificate.split 20 t58 t59
private def t61 := Certificate.leaf (weights 28 38397502524210904319575017746010971285426232006794179311758307591755370044034724998410839687034355230902523382345070236225651839340305362415476027396307366328763237313280865573362297586833376334082048)
private def t62 := Certificate.leaf (weights 22 434653924289499091809305611254409822223814470544412364568209772867253209589664220701219971870438325345321832301227672770714243770465312196528567376639172608)
private def t63 := Certificate.split 11 t61 t62
private def t64 := Certificate.split 13 t60 t63
private def t65 := Certificate.split 21 t57 t64
private def t66 := Certificate.leaf (weights 26 68425512762957581828164201365374057364924363046788057283622951581071583624825273034468340364028850300265810273322772492179069864446803728609442741320305554530213958245115980755402510336)
private def t67 := Certificate.leaf (weights 28 57533766026771123429889384915620779677597504725333867407826540004268205740775935171913957005458396375528751150775194934892873714396545738048034364572970961108023359311013388249581542924025057454874624)
private def t68 := Certificate.leaf (weights 20 1544200896918019099553073686804507085607743885729336704163210637388071595302782566272798619657974133257927636253729982797227298475672697053184)
private def t69 := Certificate.split 2 t67 t68
private def t70 := Certificate.split 12 t66 t69
private def t71 := Certificate.leaf (weights 20 1544014871620929007277318869048531396601745832970823657441603523025892129039120155787078958350600669993467992261949139853728948265950002561024)
private def t72 := Certificate.leaf (weights 26 136411182934466380709094927594781800034382787309191829465220199048041011932428532096691675954777120206784633500416900049508378743572898024379562058808528280280196762840010435632709009408)
private def t73 := Certificate.split 10 t71 t72
private def t74 := Certificate.split 11 t70 t73
private def t75 := Certificate.split 24 t65 t74
private def t76 := Certificate.leaf (weights 29 644163973950030621016501513995163705242888433817033765659561594735219715736503027551558095197088409743448276026939606953090950785352733474218823424643370218552447286734287463472764726944396379706707817840640)
private def t77 := Certificate.leaf (weights 27 1147920007141775667175292834963802226279116949016503603878190540295333965606239218239874551931014326724206143572477659450410536744943546851748435146608525412267519390984591826956692656215834624)
private def t78 := Certificate.split 21 t76 t77
private def t79 := Certificate.leaf (weights 26 136407031391777528977207692016266981203012404713244547362166406553274464062537540474328127352249793053943341666250144829683647038368057184977625998249864645988228812921700929139199983616)
private def t80 := Certificate.leaf (weights 23 7290525384013591307188626295854396266725650393825807688288604452561766732378017753538890546451158895548412369265573756110240013117358081090067576536171719679811584)
private def t81 := Certificate.split 23 t79 t80
private def t82 := Certificate.split 24 t78 t81
private def t83 := Certificate.split 25 t75 t82
private def t84 := Certificate.leaf (weights 22 434549162987755608190777692861454225956018937866962256560952403640825680689069927014454127879287323990788705639236009010203971304070072186259422095603675136)
private def t85 := Certificate.leaf (weights 26 85417783068302623673700486130303827426817035543113654977333930814035106143509297422087105972434551125064745966769186629113428374530363686903514209757189778827218912879617683874526547968)
private def t86 := Certificate.split 24 t84 t85
private def t87 := Certificate.leaf (weights 21 25901148495653859935830902461488184879284662738481349306957406696416863333092565935469463575004421172244709608865490693658183518498544856966702833664)
private def t88 := Certificate.leaf (weights 23 14488787455858860673549912084656268272718657815703733756293771426895307881837840388689861580481958005268444634129937500217292060663421361270334838515803570825084928)
private def t89 := Certificate.split 24 t87 t88
private def t90 := Certificate.split 25 t86 t89
private def t91 := Certificate.leaf (weights 21 25901148497886754157191539526514099048976691269494354841268915971853044335842697986399068549004865305753670146779371463731886215548753400014407999488)
private def t92 := Certificate.leaf (weights 27 1147920024196283650372813638084005128971784384866656876560628682830026549256098537820094983645116532585395141032471617635914595143617573402115610600265218861761072177169236440834192356853956608)
private def t93 := Certificate.split 21 t91 t92
private def t94 := Certificate.leaf (weights 22 434549175783802917982807896540580397634503042177595032469883464165664533830476291881334610523690617331993462133213111501829218385474443873673265949714694144)
private def t95 := Certificate.leaf (weights 26 51429096992326313498498018546553055374006097703628535412948602419538543536010446831906523030346774700518332848940681354507388622388898695773207761965042509649957672985273453593921343488)
private def t96 := Certificate.leaf (weights 27 862906720241182413303833246817136512089927819455371564433312122706091856620495040997335710304956147875258726173761179958001838663246844723392916493880945597648347255208669312992178138295312384)
private def t97 := Certificate.leaf (weights 23 3694030217883947776271583845097357074808580962995122668793569706965191825936407555411126946987443420454876917491215464752560517106247106797075100654760739186159616)
private def t98 := Certificate.leaf (weights 27 577823781966524450180787381308091573595518399218273053030065633802443633398696322885562920826744236806001549203677499741784374074257622135596782629739877676780017389734489828069489624299347968)
private def t99 := Certificate.split 5 t97 t98
private def t100 := Certificate.split 9 t96 t99
private def t101 := Certificate.split 10 t95 t100
private def t102 := Certificate.split 12 t94 t101
private def t103 := Certificate.split 24 t93 t102
private def t104 := Certificate.split 11 t90 t103
private def t105 := Certificate.split 27 t83 t104
private def t106 := Certificate.split 26 t56 t105
private def cx106 : List Row := (stage .c3).model.input
private def cx105 : List Row := ((splitRow 26).flip :: cx106)
private def cx104 : List Row := ((splitRow 27).flip :: cx105)
private def cx103 : List Row := ((splitRow 11).flip :: cx104)
private def cx102 : List Row := ((splitRow 24).flip :: cx103)
private def cx101 : List Row := ((splitRow 12).flip :: cx102)
private def cx100 : List Row := ((splitRow 10).flip :: cx101)
private def cx99 : List Row := ((splitRow 9).flip :: cx100)
private def cx98 : List Row := ((splitRow 5).flip :: cx99)
private def cx97 : List Row := (splitRow 5 :: cx99)
private def cx96 : List Row := (splitRow 9 :: cx100)
private def cx95 : List Row := (splitRow 10 :: cx101)
private def cx94 : List Row := (splitRow 12 :: cx102)
private def cx93 : List Row := (splitRow 24 :: cx103)
private def cx92 : List Row := ((splitRow 21).flip :: cx93)
private def cx91 : List Row := (splitRow 21 :: cx93)
private def cx90 : List Row := (splitRow 11 :: cx104)
private def cx89 : List Row := ((splitRow 25).flip :: cx90)
private def cx88 : List Row := ((splitRow 24).flip :: cx89)
private def cx87 : List Row := (splitRow 24 :: cx89)
private def cx86 : List Row := (splitRow 25 :: cx90)
private def cx85 : List Row := ((splitRow 24).flip :: cx86)
private def cx84 : List Row := (splitRow 24 :: cx86)
private def cx83 : List Row := (splitRow 27 :: cx105)
private def cx82 : List Row := ((splitRow 25).flip :: cx83)
private def cx81 : List Row := ((splitRow 24).flip :: cx82)
private def cx80 : List Row := ((splitRow 23).flip :: cx81)
private def cx79 : List Row := (splitRow 23 :: cx81)
private def cx78 : List Row := (splitRow 24 :: cx82)
private def cx77 : List Row := ((splitRow 21).flip :: cx78)
private def cx76 : List Row := (splitRow 21 :: cx78)
private def cx75 : List Row := (splitRow 25 :: cx83)
private def cx74 : List Row := ((splitRow 24).flip :: cx75)
private def cx73 : List Row := ((splitRow 11).flip :: cx74)
private def cx72 : List Row := ((splitRow 10).flip :: cx73)
private def cx71 : List Row := (splitRow 10 :: cx73)
private def cx70 : List Row := (splitRow 11 :: cx74)
private def cx69 : List Row := ((splitRow 12).flip :: cx70)
private def cx68 : List Row := ((splitRow 2).flip :: cx69)
private def cx67 : List Row := (splitRow 2 :: cx69)
private def cx66 : List Row := (splitRow 12 :: cx70)
private def cx65 : List Row := (splitRow 24 :: cx75)
private def cx64 : List Row := ((splitRow 21).flip :: cx65)
private def cx63 : List Row := ((splitRow 13).flip :: cx64)
private def cx62 : List Row := ((splitRow 11).flip :: cx63)
private def cx61 : List Row := (splitRow 11 :: cx63)
private def cx60 : List Row := (splitRow 13 :: cx64)
private def cx59 : List Row := ((splitRow 20).flip :: cx60)
private def cx58 : List Row := (splitRow 20 :: cx60)
private def cx57 : List Row := (splitRow 21 :: cx65)
private def cx56 : List Row := (splitRow 26 :: cx106)
private def cx55 : List Row := ((splitRow 27).flip :: cx56)
private def cx54 : List Row := ((splitRow 25).flip :: cx55)
private def cx53 : List Row := ((splitRow 24).flip :: cx54)
private def cx52 : List Row := ((splitRow 22).flip :: cx53)
private def cx51 : List Row := (splitRow 22 :: cx53)
private def cx50 : List Row := (splitRow 24 :: cx54)
private def cx49 : List Row := ((splitRow 21).flip :: cx50)
private def cx48 : List Row := (splitRow 21 :: cx50)
private def cx47 : List Row := (splitRow 25 :: cx55)
private def cx46 : List Row := ((splitRow 24).flip :: cx47)
private def cx45 : List Row := ((splitRow 11).flip :: cx46)
private def cx44 : List Row := ((splitRow 17).flip :: cx45)
private def cx43 : List Row := (splitRow 17 :: cx45)
private def cx42 : List Row := ((splitRow 21).flip :: cx43)
private def cx41 : List Row := (splitRow 21 :: cx43)
private def cx40 : List Row := ((splitRow 12).flip :: cx41)
private def cx39 : List Row := ((splitRow 5).flip :: cx40)
private def cx38 : List Row := (splitRow 5 :: cx40)
private def cx37 : List Row := (splitRow 12 :: cx41)
private def cx36 : List Row := (splitRow 11 :: cx46)
private def cx35 : List Row := (splitRow 24 :: cx47)
private def cx34 : List Row := ((splitRow 13).flip :: cx35)
private def cx33 : List Row := ((splitRow 4).flip :: cx34)
private def cx32 : List Row := (splitRow 4 :: cx34)
private def cx31 : List Row := ((splitRow 21).flip :: cx32)
private def cx30 : List Row := (splitRow 21 :: cx32)
private def cx29 : List Row := (splitRow 13 :: cx35)
private def cx28 : List Row := ((splitRow 21).flip :: cx29)
private def cx27 : List Row := ((splitRow 20).flip :: cx28)
private def cx26 : List Row := (splitRow 20 :: cx28)
private def cx25 : List Row := (splitRow 21 :: cx29)
private def cx24 : List Row := (splitRow 27 :: cx56)
private def cx23 : List Row := ((splitRow 21).flip :: cx24)
private def cx22 : List Row := ((splitRow 20).flip :: cx23)
private def cx21 : List Row := ((splitRow 24).flip :: cx22)
private def cx20 : List Row := (splitRow 24 :: cx22)
private def cx19 : List Row := ((splitRow 19).flip :: cx20)
private def cx18 : List Row := (splitRow 19 :: cx20)
private def cx17 : List Row := (splitRow 20 :: cx23)
private def cx16 : List Row := ((splitRow 17).flip :: cx17)
private def cx15 : List Row := ((splitRow 11).flip :: cx16)
private def cx14 : List Row := (splitRow 11 :: cx16)
private def cx13 : List Row := ((splitRow 16).flip :: cx14)
private def cx12 : List Row := (splitRow 16 :: cx14)
private def cx11 : List Row := (splitRow 17 :: cx17)
private def cx10 : List Row := ((splitRow 24).flip :: cx11)
private def cx9 : List Row := (splitRow 24 :: cx11)
private def cx8 : List Row := (splitRow 21 :: cx24)
private def cx7 : List Row := ((splitRow 24).flip :: cx8)
private def cx6 : List Row := ((splitRow 12).flip :: cx7)
private def cx5 : List Row := ((splitRow 23).flip :: cx6)
private def cx4 : List Row := (splitRow 23 :: cx6)
private def cx3 : List Row := (splitRow 12 :: cx7)
private def cx2 : List Row := (splitRow 24 :: cx8)
private def cx1 : List Row := ((splitRow 17).flip :: cx2)
private def cx0 : List Row := (splitRow 17 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v3,v6⟩
private theorem v8 : check cx8 t8 = true := Bool.and_eq_true_iff.mpr ⟨v2,v7⟩
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v9,v10⟩
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := Bool.and_eq_true_iff.mpr ⟨v12,v13⟩
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v11,v16⟩
private theorem v18 : check cx18 t18 = true := by decide +kernel
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v18,v19⟩
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := Bool.and_eq_true_iff.mpr ⟨v20,v21⟩
private theorem v23 : check cx23 t23 = true := Bool.and_eq_true_iff.mpr ⟨v17,v22⟩
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v8,v23⟩
private theorem v25 : check cx25 t25 = true := by decide +kernel
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := Bool.and_eq_true_iff.mpr ⟨v26,v27⟩
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v25,v28⟩
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := Bool.and_eq_true_iff.mpr ⟨v30,v31⟩
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v32,v33⟩
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v29,v34⟩
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v38,v39⟩
private theorem v41 : check cx41 t41 = true := Bool.and_eq_true_iff.mpr ⟨v37,v40⟩
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v41,v42⟩
private theorem v44 : check cx44 t44 = true := by decide +kernel
private theorem v45 : check cx45 t45 = true := Bool.and_eq_true_iff.mpr ⟨v43,v44⟩
private theorem v46 : check cx46 t46 = true := Bool.and_eq_true_iff.mpr ⟨v36,v45⟩
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v35,v46⟩
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := by decide +kernel
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v48,v49⟩
private theorem v51 : check cx51 t51 = true := by decide +kernel
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v51,v52⟩
private theorem v54 : check cx54 t54 = true := Bool.and_eq_true_iff.mpr ⟨v50,v53⟩
private theorem v55 : check cx55 t55 = true := Bool.and_eq_true_iff.mpr ⟨v47,v54⟩
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v24,v55⟩
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := by decide +kernel
private theorem v60 : check cx60 t60 = true := Bool.and_eq_true_iff.mpr ⟨v58,v59⟩
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := by decide +kernel
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v61,v62⟩
private theorem v64 : check cx64 t64 = true := Bool.and_eq_true_iff.mpr ⟨v60,v63⟩
private theorem v65 : check cx65 t65 = true := Bool.and_eq_true_iff.mpr ⟨v57,v64⟩
private theorem v66 : check cx66 t66 = true := by decide +kernel
private theorem v67 : check cx67 t67 = true := by decide +kernel
private theorem v68 : check cx68 t68 = true := by decide +kernel
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v67,v68⟩
private theorem v70 : check cx70 t70 = true := Bool.and_eq_true_iff.mpr ⟨v66,v69⟩
private theorem v71 : check cx71 t71 = true := by decide +kernel
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v71,v72⟩
private theorem v74 : check cx74 t74 = true := Bool.and_eq_true_iff.mpr ⟨v70,v73⟩
private theorem v75 : check cx75 t75 = true := Bool.and_eq_true_iff.mpr ⟨v65,v74⟩
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := by decide +kernel
private theorem v78 : check cx78 t78 = true := Bool.and_eq_true_iff.mpr ⟨v76,v77⟩
private theorem v79 : check cx79 t79 = true := by decide +kernel
private theorem v80 : check cx80 t80 = true := by decide +kernel
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v79,v80⟩
private theorem v82 : check cx82 t82 = true := Bool.and_eq_true_iff.mpr ⟨v78,v81⟩
private theorem v83 : check cx83 t83 = true := Bool.and_eq_true_iff.mpr ⟨v75,v82⟩
private theorem v84 : check cx84 t84 = true := by decide +kernel
private theorem v85 : check cx85 t85 = true := by decide +kernel
private theorem v86 : check cx86 t86 = true := Bool.and_eq_true_iff.mpr ⟨v84,v85⟩
private theorem v87 : check cx87 t87 = true := by decide +kernel
private theorem v88 : check cx88 t88 = true := by decide +kernel
private theorem v89 : check cx89 t89 = true := Bool.and_eq_true_iff.mpr ⟨v87,v88⟩
private theorem v90 : check cx90 t90 = true := Bool.and_eq_true_iff.mpr ⟨v86,v89⟩
private theorem v91 : check cx91 t91 = true := by decide +kernel
private theorem v92 : check cx92 t92 = true := by decide +kernel
private theorem v93 : check cx93 t93 = true := Bool.and_eq_true_iff.mpr ⟨v91,v92⟩
private theorem v94 : check cx94 t94 = true := by decide +kernel
private theorem v95 : check cx95 t95 = true := by decide +kernel
private theorem v96 : check cx96 t96 = true := by decide +kernel
private theorem v97 : check cx97 t97 = true := by decide +kernel
private theorem v98 : check cx98 t98 = true := by decide +kernel
private theorem v99 : check cx99 t99 = true := Bool.and_eq_true_iff.mpr ⟨v97,v98⟩
private theorem v100 : check cx100 t100 = true := Bool.and_eq_true_iff.mpr ⟨v96,v99⟩
private theorem v101 : check cx101 t101 = true := Bool.and_eq_true_iff.mpr ⟨v95,v100⟩
private theorem v102 : check cx102 t102 = true := Bool.and_eq_true_iff.mpr ⟨v94,v101⟩
private theorem v103 : check cx103 t103 = true := Bool.and_eq_true_iff.mpr ⟨v93,v102⟩
private theorem v104 : check cx104 t104 = true := Bool.and_eq_true_iff.mpr ⟨v90,v103⟩
private theorem v105 : check cx105 t105 = true := Bool.and_eq_true_iff.mpr ⟨v83,v104⟩
private theorem v106 : check cx106 t106 = true := Bool.and_eq_true_iff.mpr ⟨v56,v105⟩
theorem reject (x : List Int) (h : Holds (stage .c3).model.input x) : False := sound t106 v106 h
end Case3

end FleetHelpers.ElevenBroadCases
