import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case5
private def t0 := Certificate.leaf (weights 26 136436079010362213590947994632524304205216013718123628884502568856925656881825884704785003794778285370121886512221904031418180911457003815448892449348229556931942782230696668839935016960)
private def t1 := Certificate.leaf (weights 28 47971472203344199719129854042181104105062092137427818067883592982392359970241808693727986970851509001071565257711913094265012802964615404561541484125665581234183677577814428138364847056820297619513344)
private def t2 := Certificate.split 17 t0 t1
private def t3 := Certificate.leaf (weights 28 105380262139675741011609517099705033198407837011240139266932055572791932043268052127670168668841157499538100142745967494570203545014985091731981117451570992549437927973511981588085428440292931558989824)
private def t4 := Certificate.leaf (weights 27 1148407328424529189134592409604990080037312345593878078819717559717105864928135336910881713070968349744605551926186037777634319615128576418999060590588279119702410066727444643528993486382579712)
private def t5 := Certificate.split 23 t3 t4
private def t6 := Certificate.split 24 t2 t5
private def t7 := Certificate.leaf (weights 27 2003864927261322645777347891904128578715046878838975208896784177212619272830979279181113220325748364239468209453874266409367643851558858138814446619510663176729576722234857605530151597432156160)
private def t8 := Certificate.leaf (weights 20 1545317366692501486260566309802083878529929252852079627604823238880282413437528134908320403280301984216470890232623888323716233681486366126080)
private def t9 := Certificate.leaf (weights 22 434968157023028062820942495512265963411837231225925880051668500618552257324092854006866942832057344739882594888000407293510021758741998838850381581467525120)
private def t10 := Certificate.split 17 t8 t9
private def t11 := Certificate.split 21 t7 t10
private def t12 := Certificate.leaf (weights 26 102443244433861292118076768484920195039667283881077567187724946610814741983117287993980734565273780232178912227066098576968068138279433423397939081954900180413464114418126971570369896448)
private def t13 := Certificate.leaf (weights 18 2783045793189136242122313095882760084925227496698967751371885884943005381433829872852230991983360509051494346031672788860805120)
private def t14 := Certificate.leaf (weights 27 1148546546115898595001592822868205315940144501358918384879967687322080581187196540296756662812888668830036205187761784307645433880955783074647006470417891272234844927163445602589312788174225408)
private def t15 := Certificate.split 17 t13 t14
private def t16 := Certificate.leaf (weights 20 1545317366703594877349689949052518862678008119629454507991655908275082657597108048407628407001762443085421710616043740236044491009455833489408)
private def t17 := Certificate.split 20 t15 t16
private def t18 := Certificate.split 21 t12 t17
private def t19 := Certificate.split 25 t11 t18
private def t20 := Certificate.split 27 t6 t19
private def t21 := Certificate.leaf (weights 21 13139440423450649600932559823979931564869598208723220285065669084596110429227247001871805945262705147900331526838299049296304109232481106159701340160)
private def t22 := Certificate.leaf (weights 20 1545503391923047499927755988364861120524304329513824494955089112719418862928826695298659457405754140517405840619018342306584074717312189472768)
private def t23 := Certificate.leaf (weights 26 102451545492613685439469351009546589378250668581381836588900664669144143288281668194334499428994864635059669873111245549683932727952190649567548490959894059824962253304871681418384662528)
private def t24 := Certificate.split 19 t22 t23
private def t25 := Certificate.split 24 t21 t24
private def t26 := Certificate.leaf (weights 26 238414568572285887757602726432961565455966958066447259673714848311962327554319724489991605283824977280009127910403559223227154308572864780321202075659086226406948118960069684225330176000)
private def t27 := Certificate.split 21 t25 t26
private def t28 := Certificate.leaf (weights 24 243184718215379480026262672034704672907047169603483138368363646434376111622072055338443436069757446571781005176618521909935780298496018532177181288002248200429316203380736)
private def t29 := Certificate.leaf (weights 26 136436078002738580997629429499317796830770844242280730847775903591935726966165859590119292328406015527615947446138600087191488101649767275363410946577521674085846160215078052447951814656)
private def t30 := Certificate.split 24 t28 t29
private def t31 := Certificate.split 27 t27 t30
private def t32 := Certificate.leaf (weights 23 14494059620304692559371919807842552383989559863952936982296699723301738556379026970081098008276525368374029643116398265691637734113391556480040163072297880871010304)
private def t33 := Certificate.leaf (weights 25 3066897039785039418371400185519413958606047328858575443416278856674985455353064027173965732711187722346129503468435329948313119683036616413698136020940338215159232166611640139776)
private def t34 := Certificate.leaf (weights 29 1286427190636201343055151537361009545464041693701226677931262707446610685835714879964766428816451463714570534498831363473247296916262806062806173615427804050825136309907759336606622678299731252506137068593152)
private def t35 := Certificate.leaf (weights 24 122432651868812479970582296707027947843647131388126001840735656902694961137303955011604395219555073856924159250172197734582903757971417152667167583857037413715476970741760)
private def t36 := Certificate.split 23 t34 t35
private def t37 := Certificate.split 19 t33 t36
private def t38 := Certificate.split 24 t32 t37
private def t39 := Certificate.split 25 t31 t38
private def t40 := Certificate.split 26 t20 t39
private def t41 := Certificate.leaf (weights 23 7296676029134890789238337730728920721349060666160779327268276352759894422275324530110969102710116137380162957963023290226522748845156056214592371722508646723117056)
private def t42 := Certificate.leaf (weights 19 92096999319164925724452797773460977245681413401420365145196012259568542984032194170018598957764000408205122769732154778468493037674496)
private def t43 := Certificate.split 21 t41 t42
private def t44 := Certificate.leaf (weights 22 863913300623054183796855573270014804313148652150494618900878819428068042219577724677871444103533930662905616006196216941858336028879124088758011877973311488)
private def t45 := Certificate.split 24 t43 t44
private def t46 := Certificate.leaf (weights 28 86244002060407897864931049081020969846779191969433140171036257814689927644859661580251412769619021018534643619775126376876923860815344052660219280494505402683095610531263572368159525228379186065850368)
private def t47 := Certificate.leaf (weights 24 122417913421949177017079495586448642496630324247260759503969289543368275993018361113342103015704526859798047679431797446712676016514788961213940938597724952107548713951232)
private def t48 := Certificate.split 25 t46 t47
private def t49 := Certificate.leaf (weights 23 3701059770111804795482245311029443537793997578591153340853934645199615400616738656726918920592356797943895193414589492312110062905202804363468757937904079949799424)
private def t50 := Certificate.leaf (weights 27 863533259140615064556862769960780320703747276229002606285373005468495352605863072320297623746260481054449963561800545004984250723417536852638883157927660074783986000184097429928073553936134144)
private def t51 := Certificate.split 12 t49 t50
private def t52 := Certificate.leaf (weights 22 435072918318527284960393006841578701834221702178827498566768837880633476598412400256565059218459134402293508540438781220829186793277518618989244420179632128)
private def t53 := Certificate.split 5 t51 t52
private def t54 := Certificate.leaf (weights 24 122462139549387219581536718458723227456473921350063437902634250693897918953397377951040617764357431237357889780414524283889494338060024505444280445982407925849595685392384)
private def t55 := Certificate.leaf (weights 26 51470593162811700347796808094100150084038807337030194239792188177751242331312886286181612059805009033773589643818799555820586283944231561210331161681145115947769974327020967465861537792)
private def t56 := Certificate.leaf (weights 22 435125292565131874866067950155701147710758527538293922447207983341413124927040491331509593960669529937198427098899105586145692228403524034815446124414902272)
private def t57 := Certificate.split 5 t55 t56
private def t58 := Certificate.split 12 t54 t57
private def t59 := Certificate.split 16 t53 t58
private def t60 := Certificate.leaf (weights 20 783357749811510611539252749072224824309738728283566154498342685758375847660134306083495934506662979080252317703852117990343970355782174646272)
private def t61 := Certificate.leaf (weights 27 2859461862689699550461279428627881730940691608097659930570255520465744194948689481408668706545624354213575190384477206900352639415086559428702988000463845647016374126517346955376739231822028800)
private def t62 := Certificate.split 18 t60 t61
private def t63 := Certificate.split 23 t59 t62
private def t64 := Certificate.leaf (weights 24 122432655463549830420606184477301376323847193769789318488454247463207811034233114654112653822276202545593171676010492332836357993098697620951967203076088243392453504151552)
private def t65 := Certificate.leaf (weights 23 7297554723549633027491363670430554018250594529032408007176976616497122580614338162328400019516232887275835551870708906765956586266197201463982902277809465425141760)
private def t66 := Certificate.split 23 t64 t65
private def t67 := Certificate.split 25 t63 t66
private def t68 := Certificate.split 24 t48 t67
private def t69 := Certificate.split 26 t45 t68
private def t70 := Certificate.leaf (weights 28 33621612114916048322855678482216527868944139375589283032712047973325308204348073977291522919682674230088627970998111642660297151729368500348727833076614107608230896681498922036305431854808761951596544)
private def t71 := Certificate.leaf (weights 27 1433699135689932001889394042010997326911525443970768604039236458477138968649571007269511813861608550837272414001666683081832840037341317931410444524563566728675682725671959016460475014620139520)
private def t72 := Certificate.split 12 t70 t71
private def t73 := Certificate.leaf (weights 23 7297554937969811407120239979491522968330332341034028421629114744719155274873905231109505472872477531211329464279262668792204698313671250477915555245257416287199232)
private def t74 := Certificate.split 24 t72 t73
private def t75 := Certificate.leaf (weights 21 38709684325427049677018036216576091296746308983594147169519121189259866062801239939814698024412621695906721593483450208718527312545833032994093281280)
private def t76 := Certificate.split 5 t74 t75
private def t77 := Certificate.leaf (weights 28 57541941920984594295788815507905019547935638070319630161733520002402063957289257274978054062523258913376253710571228109521852863708916830041671673822350589724282530306185550827532870104756609005715456)
private def t78 := Certificate.leaf (weights 27 1718851640306791761966693498508606477557729899342964532449193535576444507713416193159886326587129438494388895166512181350502085361005922171684243121410672754003089308984206408182085017665560576)
private def t79 := Certificate.split 23 t77 t78
private def t80 := Certificate.leaf (weights 28 19268245790525201750405430121359996161663383081300736067802980901359308114726256362862697780102236833992443569020091458707668597694685109156399145278254727589753420785900595889441055583714111190482944)
private def t81 := Certificate.split 25 t79 t80
private def t82 := Certificate.leaf (weights 27 5140612707157857825766296498669220694425791736750747354079664142894589992792398297799515733753185097666078941012263252676031460375120148419788915676077537536760825258019775590372070827478843392)
private def t83 := Certificate.leaf (weights 19 46691760412208636321327298652303157045078466821082895228158616750299687245180110061169745944908559731515619892677928109480076896120832)
private def t84 := Certificate.leaf (weights 25 2054326436640742546034325897493399422549158683300816017504882470295180716380496379599825366109107920611195170828655384675168458421995407417283135634324202258753688529673740361728)
private def t85 := Certificate.split 5 t83 t84
private def t86 := Certificate.split 6 t82 t85
private def t87 := Certificate.split 16 t81 t86
private def t88 := Certificate.split 17 t76 t87
private def t89 := Certificate.leaf (weights 21 25923000738483203484709635605873618372410488394668360071950830270056001197954187322403341253389482588488347511332758867331716006051933443802810822656)
private def t90 := Certificate.leaf (weights 26 68450410870425513914096119458007516542978434530648523921124410684848010646261880183612250922793181835750265972424260941760960153079672343153179197109111833097376657583039240834811707392)
private def t91 := Certificate.split 15 t89 t90
private def t92 := Certificate.leaf (weights 26 85446828665950718720670331635933189882674183994595135280457784355519088173902680953358287558502840813531336015958486952796912337268328527063898002667970287541522452422918510413072072704)
private def t93 := Certificate.leaf (weights 21 25926123249365277862406009953266353534296076943037305175156981292720195800092985388697095184342565820396474069100435011198676448907101400196519575552)
private def t94 := Certificate.leaf (weights 22 434968169806587613847192616429379262298357878794424675291053923508605714008620502200664035181216731495845334967372355175302139614604866933593426056938790912)
private def t95 := Certificate.split 5 t93 t94
private def t96 := Certificate.split 16 t92 t95
private def t97 := Certificate.split 24 t91 t96
private def t98 := Certificate.split 26 t88 t97
private def t99 := Certificate.split 27 t69 t98
private def t100 := Certificate.split 10 t40 t99
private def cx100 : List Row := (stage .c5).model.input
private def cx99 : List Row := ((splitRow 10).flip :: cx100)
private def cx98 : List Row := ((splitRow 27).flip :: cx99)
private def cx97 : List Row := ((splitRow 26).flip :: cx98)
private def cx96 : List Row := ((splitRow 24).flip :: cx97)
private def cx95 : List Row := ((splitRow 16).flip :: cx96)
private def cx94 : List Row := ((splitRow 5).flip :: cx95)
private def cx93 : List Row := (splitRow 5 :: cx95)
private def cx92 : List Row := (splitRow 16 :: cx96)
private def cx91 : List Row := (splitRow 24 :: cx97)
private def cx90 : List Row := ((splitRow 15).flip :: cx91)
private def cx89 : List Row := (splitRow 15 :: cx91)
private def cx88 : List Row := (splitRow 26 :: cx98)
private def cx87 : List Row := ((splitRow 17).flip :: cx88)
private def cx86 : List Row := ((splitRow 16).flip :: cx87)
private def cx85 : List Row := ((splitRow 6).flip :: cx86)
private def cx84 : List Row := ((splitRow 5).flip :: cx85)
private def cx83 : List Row := (splitRow 5 :: cx85)
private def cx82 : List Row := (splitRow 6 :: cx86)
private def cx81 : List Row := (splitRow 16 :: cx87)
private def cx80 : List Row := ((splitRow 25).flip :: cx81)
private def cx79 : List Row := (splitRow 25 :: cx81)
private def cx78 : List Row := ((splitRow 23).flip :: cx79)
private def cx77 : List Row := (splitRow 23 :: cx79)
private def cx76 : List Row := (splitRow 17 :: cx88)
private def cx75 : List Row := ((splitRow 5).flip :: cx76)
private def cx74 : List Row := (splitRow 5 :: cx76)
private def cx73 : List Row := ((splitRow 24).flip :: cx74)
private def cx72 : List Row := (splitRow 24 :: cx74)
private def cx71 : List Row := ((splitRow 12).flip :: cx72)
private def cx70 : List Row := (splitRow 12 :: cx72)
private def cx69 : List Row := (splitRow 27 :: cx99)
private def cx68 : List Row := ((splitRow 26).flip :: cx69)
private def cx67 : List Row := ((splitRow 24).flip :: cx68)
private def cx66 : List Row := ((splitRow 25).flip :: cx67)
private def cx65 : List Row := ((splitRow 23).flip :: cx66)
private def cx64 : List Row := (splitRow 23 :: cx66)
private def cx63 : List Row := (splitRow 25 :: cx67)
private def cx62 : List Row := ((splitRow 23).flip :: cx63)
private def cx61 : List Row := ((splitRow 18).flip :: cx62)
private def cx60 : List Row := (splitRow 18 :: cx62)
private def cx59 : List Row := (splitRow 23 :: cx63)
private def cx58 : List Row := ((splitRow 16).flip :: cx59)
private def cx57 : List Row := ((splitRow 12).flip :: cx58)
private def cx56 : List Row := ((splitRow 5).flip :: cx57)
private def cx55 : List Row := (splitRow 5 :: cx57)
private def cx54 : List Row := (splitRow 12 :: cx58)
private def cx53 : List Row := (splitRow 16 :: cx59)
private def cx52 : List Row := ((splitRow 5).flip :: cx53)
private def cx51 : List Row := (splitRow 5 :: cx53)
private def cx50 : List Row := ((splitRow 12).flip :: cx51)
private def cx49 : List Row := (splitRow 12 :: cx51)
private def cx48 : List Row := (splitRow 24 :: cx68)
private def cx47 : List Row := ((splitRow 25).flip :: cx48)
private def cx46 : List Row := (splitRow 25 :: cx48)
private def cx45 : List Row := (splitRow 26 :: cx69)
private def cx44 : List Row := ((splitRow 24).flip :: cx45)
private def cx43 : List Row := (splitRow 24 :: cx45)
private def cx42 : List Row := ((splitRow 21).flip :: cx43)
private def cx41 : List Row := (splitRow 21 :: cx43)
private def cx40 : List Row := (splitRow 10 :: cx100)
private def cx39 : List Row := ((splitRow 26).flip :: cx40)
private def cx38 : List Row := ((splitRow 25).flip :: cx39)
private def cx37 : List Row := ((splitRow 24).flip :: cx38)
private def cx36 : List Row := ((splitRow 19).flip :: cx37)
private def cx35 : List Row := ((splitRow 23).flip :: cx36)
private def cx34 : List Row := (splitRow 23 :: cx36)
private def cx33 : List Row := (splitRow 19 :: cx37)
private def cx32 : List Row := (splitRow 24 :: cx38)
private def cx31 : List Row := (splitRow 25 :: cx39)
private def cx30 : List Row := ((splitRow 27).flip :: cx31)
private def cx29 : List Row := ((splitRow 24).flip :: cx30)
private def cx28 : List Row := (splitRow 24 :: cx30)
private def cx27 : List Row := (splitRow 27 :: cx31)
private def cx26 : List Row := ((splitRow 21).flip :: cx27)
private def cx25 : List Row := (splitRow 21 :: cx27)
private def cx24 : List Row := ((splitRow 24).flip :: cx25)
private def cx23 : List Row := ((splitRow 19).flip :: cx24)
private def cx22 : List Row := (splitRow 19 :: cx24)
private def cx21 : List Row := (splitRow 24 :: cx25)
private def cx20 : List Row := (splitRow 26 :: cx40)
private def cx19 : List Row := ((splitRow 27).flip :: cx20)
private def cx18 : List Row := ((splitRow 25).flip :: cx19)
private def cx17 : List Row := ((splitRow 21).flip :: cx18)
private def cx16 : List Row := ((splitRow 20).flip :: cx17)
private def cx15 : List Row := (splitRow 20 :: cx17)
private def cx14 : List Row := ((splitRow 17).flip :: cx15)
private def cx13 : List Row := (splitRow 17 :: cx15)
private def cx12 : List Row := (splitRow 21 :: cx18)
private def cx11 : List Row := (splitRow 25 :: cx19)
private def cx10 : List Row := ((splitRow 21).flip :: cx11)
private def cx9 : List Row := ((splitRow 17).flip :: cx10)
private def cx8 : List Row := (splitRow 17 :: cx10)
private def cx7 : List Row := (splitRow 21 :: cx11)
private def cx6 : List Row := (splitRow 27 :: cx20)
private def cx5 : List Row := ((splitRow 24).flip :: cx6)
private def cx4 : List Row := ((splitRow 23).flip :: cx5)
private def cx3 : List Row := (splitRow 23 :: cx5)
private def cx2 : List Row := (splitRow 24 :: cx6)
private def cx1 : List Row := ((splitRow 17).flip :: cx2)
private def cx0 : List Row := (splitRow 17 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v2,v5⟩
private theorem v7 : check cx7 t7 = true := by decide +kernel
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := Bool.and_eq_true_iff.mpr ⟨v8,v9⟩
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v7,v10⟩
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 t16 = true := by decide +kernel
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v15,v16⟩
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v12,v17⟩
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v11,v18⟩
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v6,v19⟩
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v22,v23⟩
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v21,v24⟩
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := Bool.and_eq_true_iff.mpr ⟨v25,v26⟩
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := by decide +kernel
private theorem v30 : check cx30 t30 = true := Bool.and_eq_true_iff.mpr ⟨v28,v29⟩
private theorem v31 : check cx31 t31 = true := Bool.and_eq_true_iff.mpr ⟨v27,v30⟩
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := by decide +kernel
private theorem v35 : check cx35 t35 = true := by decide +kernel
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v34,v35⟩
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v33,v36⟩
private theorem v38 : check cx38 t38 = true := Bool.and_eq_true_iff.mpr ⟨v32,v37⟩
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v31,v38⟩
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v20,v39⟩
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v41,v42⟩
private theorem v44 : check cx44 t44 = true := by decide +kernel
private theorem v45 : check cx45 t45 = true := Bool.and_eq_true_iff.mpr ⟨v43,v44⟩
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v46,v47⟩
private theorem v49 : check cx49 t49 = true := by decide +kernel
private theorem v50 : check cx50 t50 = true := by decide +kernel
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v49,v50⟩
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v51,v52⟩
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := by decide +kernel
private theorem v57 : check cx57 t57 = true := Bool.and_eq_true_iff.mpr ⟨v55,v56⟩
private theorem v58 : check cx58 t58 = true := Bool.and_eq_true_iff.mpr ⟨v54,v57⟩
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v53,v58⟩
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := Bool.and_eq_true_iff.mpr ⟨v60,v61⟩
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v59,v62⟩
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v64,v65⟩
private theorem v67 : check cx67 t67 = true := Bool.and_eq_true_iff.mpr ⟨v63,v66⟩
private theorem v68 : check cx68 t68 = true := Bool.and_eq_true_iff.mpr ⟨v48,v67⟩
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v45,v68⟩
private theorem v70 : check cx70 t70 = true := by decide +kernel
private theorem v71 : check cx71 t71 = true := by decide +kernel
private theorem v72 : check cx72 t72 = true := Bool.and_eq_true_iff.mpr ⟨v70,v71⟩
private theorem v73 : check cx73 t73 = true := by decide +kernel
private theorem v74 : check cx74 t74 = true := Bool.and_eq_true_iff.mpr ⟨v72,v73⟩
private theorem v75 : check cx75 t75 = true := by decide +kernel
private theorem v76 : check cx76 t76 = true := Bool.and_eq_true_iff.mpr ⟨v74,v75⟩
private theorem v77 : check cx77 t77 = true := by decide +kernel
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := Bool.and_eq_true_iff.mpr ⟨v77,v78⟩
private theorem v80 : check cx80 t80 = true := by decide +kernel
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v79,v80⟩
private theorem v82 : check cx82 t82 = true := by decide +kernel
private theorem v83 : check cx83 t83 = true := by decide +kernel
private theorem v84 : check cx84 t84 = true := by decide +kernel
private theorem v85 : check cx85 t85 = true := Bool.and_eq_true_iff.mpr ⟨v83,v84⟩
private theorem v86 : check cx86 t86 = true := Bool.and_eq_true_iff.mpr ⟨v82,v85⟩
private theorem v87 : check cx87 t87 = true := Bool.and_eq_true_iff.mpr ⟨v81,v86⟩
private theorem v88 : check cx88 t88 = true := Bool.and_eq_true_iff.mpr ⟨v76,v87⟩
private theorem v89 : check cx89 t89 = true := by decide +kernel
private theorem v90 : check cx90 t90 = true := by decide +kernel
private theorem v91 : check cx91 t91 = true := Bool.and_eq_true_iff.mpr ⟨v89,v90⟩
private theorem v92 : check cx92 t92 = true := by decide +kernel
private theorem v93 : check cx93 t93 = true := by decide +kernel
private theorem v94 : check cx94 t94 = true := by decide +kernel
private theorem v95 : check cx95 t95 = true := Bool.and_eq_true_iff.mpr ⟨v93,v94⟩
private theorem v96 : check cx96 t96 = true := Bool.and_eq_true_iff.mpr ⟨v92,v95⟩
private theorem v97 : check cx97 t97 = true := Bool.and_eq_true_iff.mpr ⟨v91,v96⟩
private theorem v98 : check cx98 t98 = true := Bool.and_eq_true_iff.mpr ⟨v88,v97⟩
private theorem v99 : check cx99 t99 = true := Bool.and_eq_true_iff.mpr ⟨v69,v98⟩
private theorem v100 : check cx100 t100 = true := Bool.and_eq_true_iff.mpr ⟨v40,v99⟩
theorem reject (x : List Int) (h : Holds (stage .c5).model.input x) : False := sound t100 v100 h
end Case5

end FleetHelpers.ElevenBroadCases
