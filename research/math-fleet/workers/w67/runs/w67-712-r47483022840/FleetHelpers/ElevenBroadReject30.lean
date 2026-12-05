import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case30
private def t0 := Certificate.leaf (weights 22 221490715129107262363874906308501992066442294056936337191506012200271758248921217424917314459654793688273062100358271480616772848824086271342593397701484544)
private def t1 := Certificate.leaf (weights 33 38361171824812871257857775694173881703878473962781554756051968560499042835146867421481286757427016914027419813346216038810013141143118251901759886778232638311557796009857051894616748767868430237323357935545881085726663870003397515042816)
private def t2 := Certificate.split 35 t0 t1
private def t3 := Certificate.leaf (weights 31 91102033843650723051947076366378896464293084735228986417369096725809804695831342024565799904183723588179400207732189484773332303343731423787944182311520038833621924536573087790881654546758502287698197842364545075452600320)
private def t4 := Certificate.leaf (weights 32 7971995012686427484127313088235849361098237186619617708657745783324865577080411523455204944819410291644151703403554896227133342399941613944640925011078294707354675682479947995124719137151620517388326078624698313859470212238233600)
private def t5 := Certificate.split 35 t3 t4
private def t6 := Certificate.split 31 t2 t5
private def t7 := Certificate.leaf (weights 32 2286503974590443948213108168541556896623354945476081710246990135609867793882777718718632393199915634036517952705676790627442221776918200365759294570330031451711127420678245413238665349851630597909400807851910692190866004248674304)
private def t8 := Certificate.leaf (weights 25 2059272984168865905877437720850431489463302683274397117580801738906983114078474811559816413841015410663181209999835881467530392843637409261212752945888563698147679426450605232128)
private def t9 := Certificate.leaf (weights 31 136291772837875534055689656225470264937949650951463930852076813497864063075755252228283573239428420986817075766600789166263435269728491531089437960476884522846071228945977272845139673391542419900735489001660547907555713024)
private def t10 := Certificate.split 32 t8 t9
private def t11 := Certificate.split 7 t7 t10
private def t12 := Certificate.leaf (weights 32 2286596511923970817282374372422297441746783157140702300611727763591457055849656850359066894133534952028247552118675032383505992373004096237220861469586325192923797682755249339961789931965239695252879003987440679404397611555274752)
private def t13 := Certificate.leaf (weights 33 51080950660794378566179647806104278013189238340531202315300418128264687266688961720250899206170507528001869180779958084995930649695172535219728219358222030828438139715449276369849724848325015593127632917960197812626145889320294582091776)
private def t14 := Certificate.split 35 t12 t13
private def t15 := Certificate.leaf (weights 33 51079399279245021065425486880282264371631335781522882901976673927286643764191583600521551262030014450806850494774413053934129806713854476572621446184115793390327125081908475068523105644165792277672966780760314283758306620533804875415552)
private def t16 := Certificate.split 6 t14 t15
private def t17 := Certificate.split 14 t11 t16
private def t18 := Certificate.split 16 t6 t17
private def t19 := Certificate.leaf (weights 33 51079400416435815673356074262393601584789695810035459388959553918458397905438984626042857463702744879394683634394544292090701702179875423615934467036659973335034801552929617871720233807781760806340449149725134021533053423047531013668864)
private def t20 := Certificate.leaf (weights 31 68515436480639329507557763573582139736837358245088614102231376318046881347005725985883229136733286639390173346314641822400898641692817625843845383165113984524856511856303668943329886313910563927716562202873627521094529024)
private def t21 := Certificate.leaf (weights 33 51080951795579203467722328866743599118828767549514910190570776001802546813114442597079103294229507328265222193602141253837915199398168619252090155336763712286599627855743305655846895693818779499440410672911067750636985173680040888532992)
private def t22 := Certificate.split 34 t20 t21
private def t23 := Certificate.split 35 t19 t22
private def t24 := Certificate.leaf (weights 37 5054568738887476188847242445911103030383935026250536897899524151355810226867318712432159915254480941336778455045016253466265224120876002904435825649599518738945772784940140261721555148742101762299607213962626968572828872706931462834104643762961211474103205000986624)
private def t25 := Certificate.leaf (weights 34 1070346576718055204505641935666839071241356778408061493560624379246060757713061806675667449179933631854981064484972079311662812322382907551899845420956726187958681444577472004306443938564064869099728257468201361019111362275709672162279838228480)
private def t26 := Certificate.split 24 t24 t25
private def t27 := Certificate.split 27 t23 t26
private def t28 := Certificate.leaf (weights 23 3718633652645481650494229218476172757959211510860339978613179090913321539772537502766328823113724949301055630930618995303073427064144244423220726226417420819505152)
private def t29 := Certificate.leaf (weights 28 9726977690228105573154338424511347783269243663687902044447560471656578418485164557574305574339449193171009791009821075637219578684266122056012381015305145423537973814058424714635127068011867829968896)
private def t30 := Certificate.split 35 t28 t29
private def t31 := Certificate.leaf (weights 31 91113062460247321161436951042119080573649478991838379333089224206808053284665496134779068204383672063004690883306943845661024914596292963531993697913271570041927770067949888758576364147715571512138664616743852705681784832)
private def t32 := Certificate.split 25 t30 t31
private def t33 := Certificate.leaf (weights 34 1070372623641671049956986414753095255034475014329348642133231322534274731050623629826317568310639691158891952188126824918796733215853251056624525029068532787158575078184838277731115194273955247214341989784309760326144479573778149502184092377088)
private def t34 := Certificate.split 19 t32 t33
private def t35 := Certificate.leaf (weights 34 2137281056144750237366825386195509728131778499718190358017189021567101093840942983284867586766532571530474429870550680854169322298369464109282270042986560724222481251261788292759494770869173475869529355835353878814643358996509564914336887070720)
private def t36 := Certificate.leaf (weights 26 34553017179375793559078543573866168348925299195226466635436595693018421420278798390136510935265276777307861365069625686037689835848485771696683568687541024336604509090239724231669587968)
private def t37 := Certificate.split 25 t35 t36
private def t38 := Certificate.leaf (weights 29 323679022999112477861191253102775495129502093522795204219172646465907967912943631047498087027655472787950009839383006778512570000145092944507806345216872812356972895769510089361333537262320218318265032654848)
private def t39 := Certificate.split 30 t37 t38
private def t40 := Certificate.split 34 t34 t39
private def t41 := Certificate.leaf (weights 32 5318858365786634918826976032798310468517397158808800764876392215485280662213425387709042478100982360881400055873463018434696103749903760761978460709530855948129653007463226040408250191533457082385471079213123896752352221007486976)
private def t42 := Certificate.leaf (weights 32 3044661986669139659145248839817048824964029990208585835040538068446440641740806286880377613674685147868700815654768974784150095706230546249228877584310733683270024348437282477633139208264262426351737608061233057189338210833039360)
private def t43 := Certificate.split 20 t41 t42
private def t44 := Certificate.leaf (weights 26 34553018190709804976217995675465662921873836592055916124767309600426848363114111871781725115525577776265817130394451566883689642861176251322582603241123489537998215527644231513256509440)
private def t45 := Certificate.leaf (weights 28 28863242048663797427430313376115785876754474852694791687961278788324423024826083112601130609135189570989860371699923246176623734762965047691483760971040851044769516366265460927000527571521846116401152)
private def t46 := Certificate.leaf (weights 31 91118580805042568389419134956598657750361965052541438444060765914664455512284654005023110564295354888268660564875348400106972551444581380470508296843792177619592071711078230922775567729133844813084468982749650800122806272)
private def t47 := Certificate.split 18 t45 t46
private def t48 := Certificate.split 29 t44 t47
private def t49 := Certificate.leaf (weights 33 101953866162533260995901880035968870963816372759918855367711123875770698050084434903027795034261072638680610903159670185138508055687940924152730121510979635382677656388124391085792085007350990674377324054763273041150016436894012574597120)
private def t50 := Certificate.split 26 t48 t49
private def t51 := Certificate.split 35 t43 t50
private def t52 := Certificate.split 32 t40 t51
private def t53 := Certificate.split 31 t27 t52
private def t54 := Certificate.split 33 t18 t53
private def t55 := Certificate.leaf (weights 36 481448850080711339968484529678982472368925447189272864192960382846518891542018020507216990740408638825431845640848969932912663960194057236328254572702159479793660635297766399851803140702718213389594064502534213534593949133252217429794621992889049073156472832)
private def t56 := Certificate.leaf (weights 29 163152419450214819952918854595427274586120690207741796906492444193076632483168193321952027825567594812699040880620683252967720041831428309957718634280251892387551418909594271094144966499105396124996417372160)
private def t57 := Certificate.leaf (weights 28 9724641720840735003530457359358716009841811632952927153337626663059383165157422869337109977036929112690624696897053289984974774025519637116192874391416965245569408152156410761020485181157392611549184)
private def t58 := Certificate.split 25 t56 t57
private def t59 := Certificate.leaf (weights 27 579564214970432026795302997826624872164529687418538511216725784544330290084831413227619052128675438121239326979228579468128805348404206825616087646437117352952815691668100734505875211158560768)
private def t60 := Certificate.split 15 t58 t59
private def t61 := Certificate.split 34 t55 t60
private def t62 := Certificate.leaf (weights 29 484166454581581989718560739156129827652140455776420552794846259272676921728491979172349829828290967949059590564913471687243379163467047279850597225126699660678773601849864793514711982459441059012576018472960)
private def t63 := Certificate.leaf (weights 26 34544718145764727764819054947985162348730475102422945680934434879193381427016882183178139354380543210339224249434012623307989316929215194051066111286936055486690655408771963989209915392)
private def t64 := Certificate.leaf (weights 29 163132819138746098306662958585004936635460072880209394030660887491931762932592644433792219321228684391707124188889716748689668259017180132432387861923573940127377034781871635217246482059462056770050025594880)
private def t65 := Certificate.split 7 t63 t64
private def t66 := Certificate.split 18 t62 t65
private def t67 := Certificate.split 35 t61 t66
private def t68 := Certificate.leaf (weights 33 44721838070121235591069249968638136746166577967375925583405311779790403939349531895653729839625839395643307629079466294108340211841097948413340443759980340692395506051537380006926225340947049245655356059140974302094046389357994896834560)
private def t69 := Certificate.leaf (weights 31 113699659821286084282829685919503986095923542800399088207744538876717297009578875687639264751922564449624350064614437811750359430766868352012436485533013551182246985458928047628070248999152541165009773683051452203878338560)
private def t70 := Certificate.split 34 t68 t69
private def t71 := Certificate.leaf (weights 33 25644494994604970396690473574382023186298310016925002227367540840391746288017535919728569421529491131682315550591101417432976876435982799080595097762789072721646042885524214456109471631692940927793716566305361122849146848178658925891584)
private def t72 := Certificate.leaf (weights 32 1528531037189823852467134035581323341995123822969185801307645656427993268916434075682321077551406046685849804982363626534549191771927314036085241427506214967742536312580783014182609373089385328070519218828477525754918137510248448)
private def t73 := Certificate.split 33 t71 t72
private def t74 := Certificate.split 35 t70 t73
private def t75 := Certificate.leaf (weights 23 7316886208547358974014996852704872562143760538932151616775638846959749306790003357512274841613538064733457770836480542672972443467695981955373935066067643142258688)
private def t76 := Certificate.leaf (weights 30 2737572060347775279733818788010301294409167235726501208941103559487316583294828841832798647985555675073608761655342654237538606773995160983157141540015240321987922461543674873672877974060465355979191065132719415296)
private def t77 := Certificate.split 34 t75 t76
private def t78 := Certificate.leaf (weights 30 5431090641243902091524321521981916238098688104662185149760819951979427244099411574851877864295518817179175267790011091510915565026077865298158347074772378792463591216888133122707969045127191530668887098174061166592)
private def t79 := Certificate.leaf (weights 29 163191605743146211387462954343079102677926497047322280965086342316575782606973418818993933371188612116969891806745939425266411028963025025124714735270808626321305869216561240304265113546726175087409538015232)
private def t80 := Certificate.split 6 t78 t79
private def t81 := Certificate.leaf (weights 27 579703432665949935907790835466012616987600233444368504890560755631216376516900252510817631832124964913372671432942601613669322195109288906381684384038608064162894270218000954690145491166961664)
private def t82 := Certificate.split 33 t80 t81
private def t83 := Certificate.split 35 t77 t82
private def t84 := Certificate.leaf (weights 25 2059767705561603093630187759017592759256396251318867550578951249956900719341289160910558636592724546806515713681149334918811791429841742047755068594502937982023958644286541541376)
private def t85 := Certificate.leaf (weights 29 163230801591361233455295308222999711798298046974413077341987653127990029444030599490412134306868033142747087865160026941529690588983096956601324067977278363717241464126177832837383380686895153792547832209408)
private def t86 := Certificate.leaf (weights 31 91129609416708029587196464391876704925152981909474997898758026357314526056528267343043450956951073886173198548042018011767526900797784134059751823264361180188137330426837339975935185944294675082952511884173404970187505664)
private def t87 := Certificate.split 6 t85 t86
private def t88 := Certificate.leaf (weights 32 2286874168998453619594196733844235794356746977550876617117885047639185173912596569540757674794790193995491154977455375143730215498852710607253595797640727612641998420862602939632448875282939977669341561034849757816285308016156672)
private def t89 := Certificate.split 14 t87 t88
private def t90 := Certificate.split 15 t84 t89
private def t91 := Certificate.leaf (weights 34 1070424742951752734820718047404679396092843991158710311241557345709660490914862190184686146012751446987331039650253464349613100736361766044222955940960206630721256443609415719238358221935718305515416640090117515938534263558322513526301730578432)
private def t92 := Certificate.leaf (weights 29 163191610523707990056923089730793520228157109590756046580721473010743958638856996622587352586601298435836499639510747108733764885821894984154616958567240901364001438490704666897470371393523091865664323854336)
private def t93 := Certificate.split 34 t91 t92
private def t94 := Certificate.split 35 t90 t93
private def t95 := Certificate.leaf (weights 37 10093147367157114325780542377797666749098745272469625498055906699650191421122166570923314511791576524587811836258571380999145951414771364292998053161766367850957401865472687379568956008405376641788549013435237237115141917107419459089860241825724187137604360673009664)
private def t96 := Certificate.leaf (weights 32 770743106542025773180409647158225416488091015770754784452602636339000721993739313845755686879206582027205211401078230638136871775225617932312608980633906475651377681844296869058060011548379388100671930363342075753126203421114368)
private def t97 := Certificate.leaf (weights 34 643697828025689138078478219155787836418012860905028018103344409122780039537988868909885912636830722010022812584656568797653730093733206674450228918998297581513935854132350644315546901156276645718926759782994662948135843504719475770973822672896)
private def t98 := Certificate.split 5 t96 t97
private def t99 := Certificate.split 6 t95 t98
private def t100 := Certificate.leaf (weights 22 221647837921990763204463997461276721315163700114219222398251153110129267003596412217608860670550461538874571099242845522084976805821963414738930208180543488)
private def t101 := Certificate.leaf (weights 30 5431090480776089941603232818471897348418927182076645254803535537091335040645035734874291719806295629970353386726226018798693648847453377183933758709875737968300577421702381862937539735833941302821069872693029912576)
private def t102 := Certificate.split 11 t100 t101
private def t103 := Certificate.split 12 t99 t102
private def t104 := Certificate.split 7 t94 t103
private def t105 := Certificate.split 13 t83 t104
private def t106 := Certificate.split 18 t74 t105
private def t107 := Certificate.leaf (weights 33 25642942097387372395049368389002035493369649958622973393675033924903561842920091527568617189519609115464706959851336709715308388488083790907259920638112355125779120885846213490205021749061335559873506454249876139225866543153893141938176)
private def t108 := Certificate.leaf (weights 29 323679037346638024405081056833225440770873288386337290506264571919760832742992164071170996432099559555077253584568190368531721673785400396376353623682266859627433625182818786747342109780274301080558790262784)
private def t109 := Certificate.leaf (weights 33 51080952555958110685042044066251308941200858436723024114860149820496420767775273686169022690231865764105432638585323995292150062185047608914576556109141230260188920422201935331787327903465105174967020590045310605480904345657627128135680)
private def t110 := Certificate.split 7 t108 t109
private def t111 := Certificate.split 13 t107 t110
private def t112 := Certificate.leaf (weights 26 68537552726223177298042204406553484408019827700342036160269435963813713559455731447361034648780073967798511287893670205222804047245776928103926778691403254555606081851283971450224001024)
private def t113 := Certificate.leaf (weights 33 38361171825645729526266181396935753468980143783132984466589407931736151995562776354197505323751104416537223957175621487887419822721243968289051150707990732226394732732688350144619195931389037309909007977354175702831846025973860174684160)
private def t114 := Certificate.split 35 t112 t113
private def t115 := Certificate.split 24 t111 t114
private def t116 := Certificate.split 23 t106 t115
private def t117 := Certificate.split 32 t67 t116
private def t118 := Certificate.split 28 t54 t117
private def cx118 : List Row := (stage .c30).model.input
private def cx117 : List Row := ((splitRow 28).flip :: cx118)
private def cx116 : List Row := ((splitRow 32).flip :: cx117)
private def cx115 : List Row := ((splitRow 23).flip :: cx116)
private def cx114 : List Row := ((splitRow 24).flip :: cx115)
private def cx113 : List Row := ((splitRow 35).flip :: cx114)
private def cx112 : List Row := (splitRow 35 :: cx114)
private def cx111 : List Row := (splitRow 24 :: cx115)
private def cx110 : List Row := ((splitRow 13).flip :: cx111)
private def cx109 : List Row := ((splitRow 7).flip :: cx110)
private def cx108 : List Row := (splitRow 7 :: cx110)
private def cx107 : List Row := (splitRow 13 :: cx111)
private def cx106 : List Row := (splitRow 23 :: cx116)
private def cx105 : List Row := ((splitRow 18).flip :: cx106)
private def cx104 : List Row := ((splitRow 13).flip :: cx105)
private def cx103 : List Row := ((splitRow 7).flip :: cx104)
private def cx102 : List Row := ((splitRow 12).flip :: cx103)
private def cx101 : List Row := ((splitRow 11).flip :: cx102)
private def cx100 : List Row := (splitRow 11 :: cx102)
private def cx99 : List Row := (splitRow 12 :: cx103)
private def cx98 : List Row := ((splitRow 6).flip :: cx99)
private def cx97 : List Row := ((splitRow 5).flip :: cx98)
private def cx96 : List Row := (splitRow 5 :: cx98)
private def cx95 : List Row := (splitRow 6 :: cx99)
private def cx94 : List Row := (splitRow 7 :: cx104)
private def cx93 : List Row := ((splitRow 35).flip :: cx94)
private def cx92 : List Row := ((splitRow 34).flip :: cx93)
private def cx91 : List Row := (splitRow 34 :: cx93)
private def cx90 : List Row := (splitRow 35 :: cx94)
private def cx89 : List Row := ((splitRow 15).flip :: cx90)
private def cx88 : List Row := ((splitRow 14).flip :: cx89)
private def cx87 : List Row := (splitRow 14 :: cx89)
private def cx86 : List Row := ((splitRow 6).flip :: cx87)
private def cx85 : List Row := (splitRow 6 :: cx87)
private def cx84 : List Row := (splitRow 15 :: cx90)
private def cx83 : List Row := (splitRow 13 :: cx105)
private def cx82 : List Row := ((splitRow 35).flip :: cx83)
private def cx81 : List Row := ((splitRow 33).flip :: cx82)
private def cx80 : List Row := (splitRow 33 :: cx82)
private def cx79 : List Row := ((splitRow 6).flip :: cx80)
private def cx78 : List Row := (splitRow 6 :: cx80)
private def cx77 : List Row := (splitRow 35 :: cx83)
private def cx76 : List Row := ((splitRow 34).flip :: cx77)
private def cx75 : List Row := (splitRow 34 :: cx77)
private def cx74 : List Row := (splitRow 18 :: cx106)
private def cx73 : List Row := ((splitRow 35).flip :: cx74)
private def cx72 : List Row := ((splitRow 33).flip :: cx73)
private def cx71 : List Row := (splitRow 33 :: cx73)
private def cx70 : List Row := (splitRow 35 :: cx74)
private def cx69 : List Row := ((splitRow 34).flip :: cx70)
private def cx68 : List Row := (splitRow 34 :: cx70)
private def cx67 : List Row := (splitRow 32 :: cx117)
private def cx66 : List Row := ((splitRow 35).flip :: cx67)
private def cx65 : List Row := ((splitRow 18).flip :: cx66)
private def cx64 : List Row := ((splitRow 7).flip :: cx65)
private def cx63 : List Row := (splitRow 7 :: cx65)
private def cx62 : List Row := (splitRow 18 :: cx66)
private def cx61 : List Row := (splitRow 35 :: cx67)
private def cx60 : List Row := ((splitRow 34).flip :: cx61)
private def cx59 : List Row := ((splitRow 15).flip :: cx60)
private def cx58 : List Row := (splitRow 15 :: cx60)
private def cx57 : List Row := ((splitRow 25).flip :: cx58)
private def cx56 : List Row := (splitRow 25 :: cx58)
private def cx55 : List Row := (splitRow 34 :: cx61)
private def cx54 : List Row := (splitRow 28 :: cx118)
private def cx53 : List Row := ((splitRow 33).flip :: cx54)
private def cx52 : List Row := ((splitRow 31).flip :: cx53)
private def cx51 : List Row := ((splitRow 32).flip :: cx52)
private def cx50 : List Row := ((splitRow 35).flip :: cx51)
private def cx49 : List Row := ((splitRow 26).flip :: cx50)
private def cx48 : List Row := (splitRow 26 :: cx50)
private def cx47 : List Row := ((splitRow 29).flip :: cx48)
private def cx46 : List Row := ((splitRow 18).flip :: cx47)
private def cx45 : List Row := (splitRow 18 :: cx47)
private def cx44 : List Row := (splitRow 29 :: cx48)
private def cx43 : List Row := (splitRow 35 :: cx51)
private def cx42 : List Row := ((splitRow 20).flip :: cx43)
private def cx41 : List Row := (splitRow 20 :: cx43)
private def cx40 : List Row := (splitRow 32 :: cx52)
private def cx39 : List Row := ((splitRow 34).flip :: cx40)
private def cx38 : List Row := ((splitRow 30).flip :: cx39)
private def cx37 : List Row := (splitRow 30 :: cx39)
private def cx36 : List Row := ((splitRow 25).flip :: cx37)
private def cx35 : List Row := (splitRow 25 :: cx37)
private def cx34 : List Row := (splitRow 34 :: cx40)
private def cx33 : List Row := ((splitRow 19).flip :: cx34)
private def cx32 : List Row := (splitRow 19 :: cx34)
private def cx31 : List Row := ((splitRow 25).flip :: cx32)
private def cx30 : List Row := (splitRow 25 :: cx32)
private def cx29 : List Row := ((splitRow 35).flip :: cx30)
private def cx28 : List Row := (splitRow 35 :: cx30)
private def cx27 : List Row := (splitRow 31 :: cx53)
private def cx26 : List Row := ((splitRow 27).flip :: cx27)
private def cx25 : List Row := ((splitRow 24).flip :: cx26)
private def cx24 : List Row := (splitRow 24 :: cx26)
private def cx23 : List Row := (splitRow 27 :: cx27)
private def cx22 : List Row := ((splitRow 35).flip :: cx23)
private def cx21 : List Row := ((splitRow 34).flip :: cx22)
private def cx20 : List Row := (splitRow 34 :: cx22)
private def cx19 : List Row := (splitRow 35 :: cx23)
private def cx18 : List Row := (splitRow 33 :: cx54)
private def cx17 : List Row := ((splitRow 16).flip :: cx18)
private def cx16 : List Row := ((splitRow 14).flip :: cx17)
private def cx15 : List Row := ((splitRow 6).flip :: cx16)
private def cx14 : List Row := (splitRow 6 :: cx16)
private def cx13 : List Row := ((splitRow 35).flip :: cx14)
private def cx12 : List Row := (splitRow 35 :: cx14)
private def cx11 : List Row := (splitRow 14 :: cx17)
private def cx10 : List Row := ((splitRow 7).flip :: cx11)
private def cx9 : List Row := ((splitRow 32).flip :: cx10)
private def cx8 : List Row := (splitRow 32 :: cx10)
private def cx7 : List Row := (splitRow 7 :: cx11)
private def cx6 : List Row := (splitRow 16 :: cx18)
private def cx5 : List Row := ((splitRow 31).flip :: cx6)
private def cx4 : List Row := ((splitRow 35).flip :: cx5)
private def cx3 : List Row := (splitRow 35 :: cx5)
private def cx2 : List Row := (splitRow 31 :: cx6)
private def cx1 : List Row := ((splitRow 35).flip :: cx2)
private def cx0 : List Row := (splitRow 35 :: cx2)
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
private theorem v14 : check cx14 t14 = true := Bool.and_eq_true_iff.mpr ⟨v12,v13⟩
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v11,v16⟩
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v6,v17⟩
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := by decide +kernel
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := Bool.and_eq_true_iff.mpr ⟨v20,v21⟩
private theorem v23 : check cx23 t23 = true := Bool.and_eq_true_iff.mpr ⟨v19,v22⟩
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
private theorem v35 : check cx35 t35 = true := by decide +kernel
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v35,v36⟩
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v37,v38⟩
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v34,v39⟩
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v41,v42⟩
private theorem v44 : check cx44 t44 = true := by decide +kernel
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v45,v46⟩
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v44,v47⟩
private theorem v49 : check cx49 t49 = true := by decide +kernel
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v48,v49⟩
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v43,v50⟩
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v40,v51⟩
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v27,v52⟩
private theorem v54 : check cx54 t54 = true := Bool.and_eq_true_iff.mpr ⟨v18,v53⟩
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := by decide +kernel
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := Bool.and_eq_true_iff.mpr ⟨v56,v57⟩
private theorem v59 : check cx59 t59 = true := by decide +kernel
private theorem v60 : check cx60 t60 = true := Bool.and_eq_true_iff.mpr ⟨v58,v59⟩
private theorem v61 : check cx61 t61 = true := Bool.and_eq_true_iff.mpr ⟨v55,v60⟩
private theorem v62 : check cx62 t62 = true := by decide +kernel
private theorem v63 : check cx63 t63 = true := by decide +kernel
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := Bool.and_eq_true_iff.mpr ⟨v63,v64⟩
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v62,v65⟩
private theorem v67 : check cx67 t67 = true := Bool.and_eq_true_iff.mpr ⟨v61,v66⟩
private theorem v68 : check cx68 t68 = true := by decide +kernel
private theorem v69 : check cx69 t69 = true := by decide +kernel
private theorem v70 : check cx70 t70 = true := Bool.and_eq_true_iff.mpr ⟨v68,v69⟩
private theorem v71 : check cx71 t71 = true := by decide +kernel
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v71,v72⟩
private theorem v74 : check cx74 t74 = true := Bool.and_eq_true_iff.mpr ⟨v70,v73⟩
private theorem v75 : check cx75 t75 = true := by decide +kernel
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := Bool.and_eq_true_iff.mpr ⟨v75,v76⟩
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := by decide +kernel
private theorem v80 : check cx80 t80 = true := Bool.and_eq_true_iff.mpr ⟨v78,v79⟩
private theorem v81 : check cx81 t81 = true := by decide +kernel
private theorem v82 : check cx82 t82 = true := Bool.and_eq_true_iff.mpr ⟨v80,v81⟩
private theorem v83 : check cx83 t83 = true := Bool.and_eq_true_iff.mpr ⟨v77,v82⟩
private theorem v84 : check cx84 t84 = true := by decide +kernel
private theorem v85 : check cx85 t85 = true := by decide +kernel
private theorem v86 : check cx86 t86 = true := by decide +kernel
private theorem v87 : check cx87 t87 = true := Bool.and_eq_true_iff.mpr ⟨v85,v86⟩
private theorem v88 : check cx88 t88 = true := by decide +kernel
private theorem v89 : check cx89 t89 = true := Bool.and_eq_true_iff.mpr ⟨v87,v88⟩
private theorem v90 : check cx90 t90 = true := Bool.and_eq_true_iff.mpr ⟨v84,v89⟩
private theorem v91 : check cx91 t91 = true := by decide +kernel
private theorem v92 : check cx92 t92 = true := by decide +kernel
private theorem v93 : check cx93 t93 = true := Bool.and_eq_true_iff.mpr ⟨v91,v92⟩
private theorem v94 : check cx94 t94 = true := Bool.and_eq_true_iff.mpr ⟨v90,v93⟩
private theorem v95 : check cx95 t95 = true := by decide +kernel
private theorem v96 : check cx96 t96 = true := by decide +kernel
private theorem v97 : check cx97 t97 = true := by decide +kernel
private theorem v98 : check cx98 t98 = true := Bool.and_eq_true_iff.mpr ⟨v96,v97⟩
private theorem v99 : check cx99 t99 = true := Bool.and_eq_true_iff.mpr ⟨v95,v98⟩
private theorem v100 : check cx100 t100 = true := by decide +kernel
private theorem v101 : check cx101 t101 = true := by decide +kernel
private theorem v102 : check cx102 t102 = true := Bool.and_eq_true_iff.mpr ⟨v100,v101⟩
private theorem v103 : check cx103 t103 = true := Bool.and_eq_true_iff.mpr ⟨v99,v102⟩
private theorem v104 : check cx104 t104 = true := Bool.and_eq_true_iff.mpr ⟨v94,v103⟩
private theorem v105 : check cx105 t105 = true := Bool.and_eq_true_iff.mpr ⟨v83,v104⟩
private theorem v106 : check cx106 t106 = true := Bool.and_eq_true_iff.mpr ⟨v74,v105⟩
private theorem v107 : check cx107 t107 = true := by decide +kernel
private theorem v108 : check cx108 t108 = true := by decide +kernel
private theorem v109 : check cx109 t109 = true := by decide +kernel
private theorem v110 : check cx110 t110 = true := Bool.and_eq_true_iff.mpr ⟨v108,v109⟩
private theorem v111 : check cx111 t111 = true := Bool.and_eq_true_iff.mpr ⟨v107,v110⟩
private theorem v112 : check cx112 t112 = true := by decide +kernel
private theorem v113 : check cx113 t113 = true := by decide +kernel
private theorem v114 : check cx114 t114 = true := Bool.and_eq_true_iff.mpr ⟨v112,v113⟩
private theorem v115 : check cx115 t115 = true := Bool.and_eq_true_iff.mpr ⟨v111,v114⟩
private theorem v116 : check cx116 t116 = true := Bool.and_eq_true_iff.mpr ⟨v106,v115⟩
private theorem v117 : check cx117 t117 = true := Bool.and_eq_true_iff.mpr ⟨v67,v116⟩
private theorem v118 : check cx118 t118 = true := Bool.and_eq_true_iff.mpr ⟨v54,v117⟩
theorem reject (x : List Int) (h : Holds (stage .c30).model.input x) : False := sound t118 v118 h
end Case30

end FleetHelpers.ElevenBroadCases
