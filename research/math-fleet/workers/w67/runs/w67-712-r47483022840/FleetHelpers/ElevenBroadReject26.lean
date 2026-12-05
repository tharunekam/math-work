import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case26
private def t0 := Certificate.leaf (weights 30 5431090641243906876757183438967010186510353313234057569372776154712531767751670052784922678417744488473668729389196074109965307579442987681654958371284006721309845414458218646420513845170121797880404635913107296256)
private def t1 := Certificate.leaf (weights 32 3044847106437676548537009990326069940968569328831531567814087596089414021136945778595701944158701853804903621942104007697504183609151559081306214829105384072684609513623925716558816846894455160065796187303815113535056422929203200)
private def t2 := Certificate.split 25 t0 t1
private def t3 := Certificate.leaf (weights 24 62388320017059605851488460837606337556145967297918690856161208084006458713834409946684369585525861266624529349469485344473046903098841406650508951515011720495096156659712)
private def t4 := Certificate.leaf (weights 33 25647600030604474632622587145243703469859532752095165047994722622737777427602153762599203644282504824814954428043710238743637243796304273287226421398281878229005631756300603168433076920885626727423965088587779742840839860400544395837440)
private def t5 := Certificate.split 14 t3 t4
private def t6 := Certificate.split 15 t2 t5
private def t7 := Certificate.leaf (weights 32 3044661918694249237396151762255635973872963406280671305057737026548210178412979559919097528315193233051451051107528001507143420919630405316593793739339372746144499501762292114964668188046225976403759763358156026209740729173966848)
private def t8 := Certificate.split 34 t6 t7
private def t9 := Certificate.leaf (weights 26 68550001263284054988239951718938805700106406492893510709068668515187134211948177280512550263963289716265716968184096749715090766626294469788399629195358753924730714966877928641695596544)
private def t10 := Certificate.leaf (weights 25 2059767705650055344113016910349675959169906547556084557203389469680646779368018538225347282518846825379773537793845816151397486708928087242733981932832153224481440987405531226112)
private def t11 := Certificate.split 25 t9 t10
private def t12 := Certificate.leaf (weights 27 1150008526848544070745807550738729912364330429478807786974825424235552540872725976196972975886846854787553245174414084279303152955298708476399823925878372664448653261774414173229018407828996096)
private def t13 := Certificate.split 1 t11 t12
private def t14 := Certificate.leaf (weights 28 14511043422247673700142593673737011816290577646913775568896235452888274069112581947126132472242866346843004650911987053893847836730291311188345562648955043053036204665543733906953807577757599443996672)
private def t15 := Certificate.leaf (weights 33 38365829380015168953501882746269486072502156704550047340844251273599206222840832156165242264104705413867791248472694477167866116958229601541488902312305831415036987691977044924695855037441936507223332196117670156433889405465827590823936)
private def t16 := Certificate.split 25 t14 t15
private def t17 := Certificate.leaf (weights 29 243454914684349618384374772268535952146804105074878549884408418935619763849429960065626460094541504612443220451178939222321348921295495265394908719388917094536856990925011908068620923851006182232029277474816)
private def t18 := Certificate.leaf (weights 33 70161400668584440625912446005417356117522867937481487163672789479097801901811831180312855807627297959501175994948905223245475805048040743668220318125940672345767449735817651315433314196066899067088119889601742941477167842780827416047616)
private def t19 := Certificate.split 25 t17 t18
private def t20 := Certificate.split 33 t16 t19
private def t21 := Certificate.split 9 t13 t20
private def t22 := Certificate.split 35 t8 t21
private def t23 := Certificate.leaf (weights 33 38365828621394470438837339223213818796729183440483663744008450370490406241477210482839055269960919210824475141005769107518009758326006703191367105619805023177359621408731810641149326353067872893372314949681077141672764439285571455574016)
private def t24 := Certificate.leaf (weights 27 579842667279040786292186413787141126181901988348490107670763086530479241615668504196519093567835344880901581406383421322148374450601190162336295263965302412419460331717739705471494609784807424)
private def t25 := Certificate.leaf (weights 30 4085153287152312327642189474561886856621728861107408608092430054115508223100804829472199897072387817831024902826730143034347235360658041541415837231831918855920551487209355769435310636958410743135558440746963980288)
private def t26 := Certificate.leaf (weights 21 26004166203582480161468852231210222703255655707361000990591724652163243259987406549403491565956933725205580794482061093165789020546215589223233232896)
private def t27 := Certificate.split 34 t25 t26
private def t28 := Certificate.split 19 t24 t27
private def t29 := Certificate.split 35 t23 t28
private def t30 := Certificate.leaf (weights 28 19295109441786786428427714623282280683929347589614859006556436313399794093709241633325773906636642829929173463367866929028772477251873964670510902416127810328551197547907930365340168805822581694308352)
private def t31 := Certificate.leaf (weights 34 2137333111854379541424121664455570613358139192974554731449501829206480350906441662804522631658875347267340836376466953549408079459854394378621690163162711021606781458229159960919031892347328705039379002289345469566622205077664321361069941555200)
private def t32 := Certificate.leaf (weights 32 2286874169014999230446228926246201364397195437840384465884239858613981184730116901959430231280361804099929490784541921112860555164349490609989037905638679292035042350273651887615016484810139004952463771308152766242117299938025472)
private def t33 := Certificate.split 14 t31 t32
private def t34 := Certificate.split 35 t30 t33
private def t35 := Certificate.split 7 t29 t34
private def t36 := Certificate.leaf (weights 36 181199492480667936985867084163602088852768985871030921361624671661861151109290942099656209070135345281675044134513941790929540039129807452734740763228388684181686931253665723945155360627122936051553446222838370325731920639718626290524040795070246404323565568)
private def t37 := Certificate.leaf (weights 36 241259628903659323836413355494236992812993075731097076689569282885833591229090242772706189602768980254793577570017429171227668581121743387236356919758496989117390450900141306285063834784534852968798899784016729195464704793064641808281991291276053713095000064)
private def t38 := Certificate.split 29 t36 t37
private def t39 := Certificate.leaf (weights 29 323777010228785722298236817688896347578831086977607108732873164107483757015895806847034479898401612164337291882632785470666174051930530587094768996390954349479100435198198842775449296498332177784806939054080)
private def t40 := Certificate.leaf (weights 30 5432405675238894290946596154156311281076392201454489066258923551239749766503199350210554600421408494800667689062279761504814278651560473038712023755225249728996180516244135078844585033608771868280161289263116206080)
private def t41 := Certificate.leaf (weights 29 163269992659014192049232545761767772203534055085707334856896851283469699587200576973230098400515182842803595250263489144492699484012700234319137362235566483864111018724396003954585188620466769628870272360448)
private def t42 := Certificate.split 14 t40 t41
private def t43 := Certificate.split 19 t39 t42
private def t44 := Certificate.split 25 t38 t43
private def t45 := Certificate.leaf (weights 37 4047664936153285591555108613090294788392687920472526156446844725544530866305764909639621079572375735944342671138193079493984438668300573839921283111166958492473771080662631873585686376585048998296295127915068022579002879335198154435889770415285682449142507708125184)
private def t46 := Certificate.leaf (weights 33 25652257207606825304341970596154158274058583698020947802838982100156134260786254887913131595444540935140166122607306238765619293297437680405333669508494539258468743767584544591733147640449494441829243608352288615902476889875492022272000)
private def t47 := Certificate.split 31 t45 t46
private def t48 := Certificate.leaf (weights 27 579912301598600553520747575546121593927442841302924025605028156797235815510048045896753188026781071440990209761701159149192699691636815960144548995825371784752631236511640603536763478383534080)
private def t49 := Certificate.split 29 t47 t48
private def t50 := Certificate.split 32 t44 t49
private def t51 := Certificate.leaf (weights 30 8124608820764726279770875168180038747114689061213919331739957735146760628313615651166916007268855010362951925753230937745111263203841041517361955303936746008841022421547652020554729152254903791953964275416571076608)
private def t52 := Certificate.leaf (weights 35 21539046895724946743752688204121564632793193369895582955114220671765759186584951674247193549096417746984731683599746785180307442148066410898231034101942065850559428600248319910148318801025627555068418702383399419196303788730382400791966955137879031808)
private def t53 := Certificate.split 14 t51 t52
private def t54 := Certificate.split 35 t50 t53
private def t55 := Certificate.leaf (weights 32 3044939688911306917650657780133182716519832557281266848492094703218627056274771588282913417096216488499612711091676200727953501528925765035571233276889095301725589237215562671849497566550389694236124515107100089095015499196030976)
private def t56 := Certificate.leaf (weights 33 25649151790631277998754837386671003748001762392022876692398435565657587219497188778950581507463021986734325994480965979349254050394482366096412649244854064779053257404304831282266180973560267471660686953007592762909585922933786329235456)
private def t57 := Certificate.split 14 t55 t56
private def t58 := Certificate.leaf (weights 28 19296277996541854304626577952809688638846581010824403907851704206090257676034303765544761875529918923669110204367733798426245492490502082406875929300511900072136803579724885264201040761133535561007104)
private def t59 := Certificate.leaf (weights 28 9728145675374303508194915659205252684883494179918523868379792860489365954719326706476328189609541298830046056977712371078580625712716078199431601129427170272025738701481747535158412228401990777970688)
private def t60 := Certificate.split 14 t58 t59
private def t61 := Certificate.split 35 t57 t60
private def t62 := Certificate.split 24 t54 t61
private def t63 := Certificate.split 13 t35 t62
private def t64 := Certificate.leaf (weights 36 271289706954534565888285458510630541201256759171079544193427461573580329972396457410992718393881693601942120273918960399774829784125191995069996232177075842959977627189843867009384415457976744292532870891401641724018534887312696137317985896774806302133141504)
private def t65 := Certificate.leaf (weights 31 91135125068313614528005465724206216902667669761295468888916779338242189916411748219357882324372179392404051784944162853740539599575153751797897578511083465727007033150994972996657876945983882722085926840087021690485227520)
private def t66 := Certificate.split 8 t64 t65
private def t67 := Certificate.leaf (weights 31 91129612107924899435532776228431851499478851789166995801245639432906569460930723784574552394689278463517396891914527752167837070526346931735537357807169800284604559003252569310819157514100091578996331953914406268542402560)
private def t68 := Certificate.split 29 t66 t67
private def t69 := Certificate.leaf (weights 30 8124608981291325023579358033386430757807248569669915905368959031762130836795741716266760448317526322702246938082116307015362762800347615240547361078332562660836921624878209730329024606947130208050298359656893931520)
private def t70 := Certificate.split 34 t68 t69
private def t71 := Certificate.leaf (weights 36 241266967620603671400185753423917999368160729099227305069811646528414625867561858717317168099198107859139482073135757773823438971162273414935968193961430811662897250943054295834561752772415392669066937952818317274659686344478907369122606966744251911039426560)
private def t72 := Certificate.leaf (weights 31 45956417382888788321821981254507689676241393300016376245700080547517686693363148104106560802258869937694084474934554673324978198545797240966252019107717919628544323745861540753152310593535148719542689650561366447741739008)
private def t73 := Certificate.split 14 t71 t72
private def t74 := Certificate.leaf (weights 24 122815944942521218467724349812859327962613473767024382807810847160020573729529858696671679226053925198234176811246865756814576477190772980987288984132254605081334368968704)
private def t75 := Certificate.split 23 t73 t74
private def t76 := Certificate.leaf (weights 31 45945386077705067320335124222441012828001555853636153129139531224267864186307349126154840429164756984134486267623461652447717613421174903681634778715093232478661060212793093744443720856592968968799430026756104787385655296)
private def t77 := Certificate.split 24 t75 t76
private def t78 := Certificate.leaf (weights 32 1149775866512240209230230422449910532880089308426153346793549826937045174498633904236638718754927183266110890924708750093835068777818444238555537354417430565080146283931717186186738233683760574827732107369351540042394933435314176)
private def t79 := Certificate.split 2 t77 t78
private def t80 := Certificate.split 25 t70 t79
private def t81 := Certificate.leaf (weights 36 481492834084379291817103118198037115362901797139411580324786051801428155293727790978746728097912910641145129926691969067270010326566049377815609436007699177430126560591465784198950965671260099331853666020760345261605625293388300221219882059925266210754813952)
private def t82 := Certificate.leaf (weights 33 57446277871489229453459816800821631175263128203133468421660054100399569890035986154206266201131897961580096423828747253472205524636564174580185309264804151381035088210298105565279746421198188535468451245900727505499158752721233579642880)
private def t83 := Certificate.split 7 t81 t82
private def t84 := Certificate.leaf (weights 33 51085609352076955576509401164081066828105338861482017294428186825301609332456926993305200885404799844023625693590626433200340286073003669607944882414334237222993848521552443717008788487290427746920587590467727472173628639982749487235072)
private def t85 := Certificate.split 34 t83 t84
private def t86 := Certificate.leaf (weights 34 1497203713590549534891537312439080794565122155645445065952274529028775436192726061971273731031476114589136738310625498139512539920310774441181444429614846478535961847432254478802620253613991516425930872056160271840497169601583679334223267897344)
private def t87 := Certificate.leaf (weights 33 19291590581877709463846414115289596754688119813941813607070877718099330651634298049221415008815186875184902688630157678230350078397319498189125752272773457690755210258792591664237952609474554167978496065774548657045422681952569169833984)
private def t88 := Certificate.leaf (weights 32 1528901163777371943576145584364715008774088101431884286369474889820058631382283255230881832511670894320229959279564879343809401391277340665202760612585775679142828645720807644686111437169291694446345481098718265747229122488188928)
private def t89 := Certificate.split 25 t87 t88
private def t90 := Certificate.split 12 t86 t89
private def t91 := Certificate.split 14 t85 t90
private def t92 := Certificate.split 35 t80 t91
private def t93 := Certificate.leaf (weights 20 787451305617650252684266329157440711983722438155872605633076783874772915068894226769145895984927188847899513780508420578121378498389823467520)
private def t94 := Certificate.leaf (weights 37 7070590521301148518667732670864842473001263495466507791995403696852823724107203447180766460313767379293082564614742802474972526758094656925100518683764526552660888957875124853198924224415932763093068660869934683777340911807105019906256005744465751407241712881516544)
private def t95 := Certificate.leaf (weights 27 579981918938343624469627841433796739563585334617091677454699044703899898786306162622520572819501602716934350128227979583481850805623590376310885378324109736959514615056776495276803553159553024)
private def t96 := Certificate.split 7 t94 t95
private def t97 := Certificate.leaf (weights 32 1528901186347421002545765326450827112024968915701042918490260766214117853686047265876670227637267488594449057530730404286302981299922462266456409958123116859423861732576886430745017197883721010184265559042530853429456275698106368)
private def t98 := Certificate.split 32 t96 t97
private def t99 := Certificate.leaf (weights 34 643697853457487249620835148366237875380571299162646344634935238741058687539778537890968915386849318739779318540991158797918276190397241594821793757969270636130579055089198292282429645728366700898334017555223995401424257665095577356899180371968)
private def t100 := Certificate.split 34 t98 t99
private def t101 := Certificate.split 5 t93 t100
private def t102 := Certificate.leaf (weights 25 2059767645266652946958410857394164889401904641589388914630418400633338270376481803903327614882125244551607623943439250526346030894962799491145579269966771535423533708371206103040)
private def t103 := Certificate.leaf (weights 27 579842667312236914553190585940410140631092462375830905737903113410363802944205371951432549555501165792486186796274456708381937205040730913728298910459618382188323121017126949361756268371394560)
private def t104 := Certificate.leaf (weights 29 323737814385242070649387532431027014084788989787603282035041470268787736460794913915633721308451811871934582071105141931585580589340617971480234124444008351125657378000058949361917840607687873866610405031936)
private def t105 := Certificate.split 11 t103 t104
private def t106 := Certificate.split 12 t102 t105
private def t107 := Certificate.split 14 t101 t106
private def t108 := Certificate.split 31 t92 t107
private def t109 := Certificate.split 33 t63 t108
private def t110 := Certificate.split 28 t22 t109
private def cx110 : List Row := (stage .c26).model.input
private def cx109 : List Row := ((splitRow 28).flip :: cx110)
private def cx108 : List Row := ((splitRow 33).flip :: cx109)
private def cx107 : List Row := ((splitRow 31).flip :: cx108)
private def cx106 : List Row := ((splitRow 14).flip :: cx107)
private def cx105 : List Row := ((splitRow 12).flip :: cx106)
private def cx104 : List Row := ((splitRow 11).flip :: cx105)
private def cx103 : List Row := (splitRow 11 :: cx105)
private def cx102 : List Row := (splitRow 12 :: cx106)
private def cx101 : List Row := (splitRow 14 :: cx107)
private def cx100 : List Row := ((splitRow 5).flip :: cx101)
private def cx99 : List Row := ((splitRow 34).flip :: cx100)
private def cx98 : List Row := (splitRow 34 :: cx100)
private def cx97 : List Row := ((splitRow 32).flip :: cx98)
private def cx96 : List Row := (splitRow 32 :: cx98)
private def cx95 : List Row := ((splitRow 7).flip :: cx96)
private def cx94 : List Row := (splitRow 7 :: cx96)
private def cx93 : List Row := (splitRow 5 :: cx101)
private def cx92 : List Row := (splitRow 31 :: cx108)
private def cx91 : List Row := ((splitRow 35).flip :: cx92)
private def cx90 : List Row := ((splitRow 14).flip :: cx91)
private def cx89 : List Row := ((splitRow 12).flip :: cx90)
private def cx88 : List Row := ((splitRow 25).flip :: cx89)
private def cx87 : List Row := (splitRow 25 :: cx89)
private def cx86 : List Row := (splitRow 12 :: cx90)
private def cx85 : List Row := (splitRow 14 :: cx91)
private def cx84 : List Row := ((splitRow 34).flip :: cx85)
private def cx83 : List Row := (splitRow 34 :: cx85)
private def cx82 : List Row := ((splitRow 7).flip :: cx83)
private def cx81 : List Row := (splitRow 7 :: cx83)
private def cx80 : List Row := (splitRow 35 :: cx92)
private def cx79 : List Row := ((splitRow 25).flip :: cx80)
private def cx78 : List Row := ((splitRow 2).flip :: cx79)
private def cx77 : List Row := (splitRow 2 :: cx79)
private def cx76 : List Row := ((splitRow 24).flip :: cx77)
private def cx75 : List Row := (splitRow 24 :: cx77)
private def cx74 : List Row := ((splitRow 23).flip :: cx75)
private def cx73 : List Row := (splitRow 23 :: cx75)
private def cx72 : List Row := ((splitRow 14).flip :: cx73)
private def cx71 : List Row := (splitRow 14 :: cx73)
private def cx70 : List Row := (splitRow 25 :: cx80)
private def cx69 : List Row := ((splitRow 34).flip :: cx70)
private def cx68 : List Row := (splitRow 34 :: cx70)
private def cx67 : List Row := ((splitRow 29).flip :: cx68)
private def cx66 : List Row := (splitRow 29 :: cx68)
private def cx65 : List Row := ((splitRow 8).flip :: cx66)
private def cx64 : List Row := (splitRow 8 :: cx66)
private def cx63 : List Row := (splitRow 33 :: cx109)
private def cx62 : List Row := ((splitRow 13).flip :: cx63)
private def cx61 : List Row := ((splitRow 24).flip :: cx62)
private def cx60 : List Row := ((splitRow 35).flip :: cx61)
private def cx59 : List Row := ((splitRow 14).flip :: cx60)
private def cx58 : List Row := (splitRow 14 :: cx60)
private def cx57 : List Row := (splitRow 35 :: cx61)
private def cx56 : List Row := ((splitRow 14).flip :: cx57)
private def cx55 : List Row := (splitRow 14 :: cx57)
private def cx54 : List Row := (splitRow 24 :: cx62)
private def cx53 : List Row := ((splitRow 35).flip :: cx54)
private def cx52 : List Row := ((splitRow 14).flip :: cx53)
private def cx51 : List Row := (splitRow 14 :: cx53)
private def cx50 : List Row := (splitRow 35 :: cx54)
private def cx49 : List Row := ((splitRow 32).flip :: cx50)
private def cx48 : List Row := ((splitRow 29).flip :: cx49)
private def cx47 : List Row := (splitRow 29 :: cx49)
private def cx46 : List Row := ((splitRow 31).flip :: cx47)
private def cx45 : List Row := (splitRow 31 :: cx47)
private def cx44 : List Row := (splitRow 32 :: cx50)
private def cx43 : List Row := ((splitRow 25).flip :: cx44)
private def cx42 : List Row := ((splitRow 19).flip :: cx43)
private def cx41 : List Row := ((splitRow 14).flip :: cx42)
private def cx40 : List Row := (splitRow 14 :: cx42)
private def cx39 : List Row := (splitRow 19 :: cx43)
private def cx38 : List Row := (splitRow 25 :: cx44)
private def cx37 : List Row := ((splitRow 29).flip :: cx38)
private def cx36 : List Row := (splitRow 29 :: cx38)
private def cx35 : List Row := (splitRow 13 :: cx63)
private def cx34 : List Row := ((splitRow 7).flip :: cx35)
private def cx33 : List Row := ((splitRow 35).flip :: cx34)
private def cx32 : List Row := ((splitRow 14).flip :: cx33)
private def cx31 : List Row := (splitRow 14 :: cx33)
private def cx30 : List Row := (splitRow 35 :: cx34)
private def cx29 : List Row := (splitRow 7 :: cx35)
private def cx28 : List Row := ((splitRow 35).flip :: cx29)
private def cx27 : List Row := ((splitRow 19).flip :: cx28)
private def cx26 : List Row := ((splitRow 34).flip :: cx27)
private def cx25 : List Row := (splitRow 34 :: cx27)
private def cx24 : List Row := (splitRow 19 :: cx28)
private def cx23 : List Row := (splitRow 35 :: cx29)
private def cx22 : List Row := (splitRow 28 :: cx110)
private def cx21 : List Row := ((splitRow 35).flip :: cx22)
private def cx20 : List Row := ((splitRow 9).flip :: cx21)
private def cx19 : List Row := ((splitRow 33).flip :: cx20)
private def cx18 : List Row := ((splitRow 25).flip :: cx19)
private def cx17 : List Row := (splitRow 25 :: cx19)
private def cx16 : List Row := (splitRow 33 :: cx20)
private def cx15 : List Row := ((splitRow 25).flip :: cx16)
private def cx14 : List Row := (splitRow 25 :: cx16)
private def cx13 : List Row := (splitRow 9 :: cx21)
private def cx12 : List Row := ((splitRow 1).flip :: cx13)
private def cx11 : List Row := (splitRow 1 :: cx13)
private def cx10 : List Row := ((splitRow 25).flip :: cx11)
private def cx9 : List Row := (splitRow 25 :: cx11)
private def cx8 : List Row := (splitRow 35 :: cx22)
private def cx7 : List Row := ((splitRow 34).flip :: cx8)
private def cx6 : List Row := (splitRow 34 :: cx8)
private def cx5 : List Row := ((splitRow 15).flip :: cx6)
private def cx4 : List Row := ((splitRow 14).flip :: cx5)
private def cx3 : List Row := (splitRow 14 :: cx5)
private def cx2 : List Row := (splitRow 15 :: cx6)
private def cx1 : List Row := ((splitRow 25).flip :: cx2)
private def cx0 : List Row := (splitRow 25 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v2,v5⟩
private theorem v7 : check cx7 t7 = true := by decide +kernel
private theorem v8 : check cx8 t8 = true := Bool.and_eq_true_iff.mpr ⟨v6,v7⟩
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v9,v10⟩
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v11,v12⟩
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := by decide +kernel
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v17,v18⟩
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v16,v19⟩
private theorem v21 : check cx21 t21 = true := Bool.and_eq_true_iff.mpr ⟨v13,v20⟩
private theorem v22 : check cx22 t22 = true := Bool.and_eq_true_iff.mpr ⟨v8,v21⟩
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := by decide +kernel
private theorem v25 : check cx25 t25 = true := by decide +kernel
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := Bool.and_eq_true_iff.mpr ⟨v25,v26⟩
private theorem v28 : check cx28 t28 = true := Bool.and_eq_true_iff.mpr ⟨v24,v27⟩
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v23,v28⟩
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v31,v32⟩
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v30,v33⟩
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v29,v34⟩
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := Bool.and_eq_true_iff.mpr ⟨v36,v37⟩
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := by decide +kernel
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v40,v41⟩
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v39,v42⟩
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v38,v43⟩
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v45,v46⟩
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v47,v48⟩
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v44,v49⟩
private theorem v51 : check cx51 t51 = true := by decide +kernel
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v51,v52⟩
private theorem v54 : check cx54 t54 = true := Bool.and_eq_true_iff.mpr ⟨v50,v53⟩
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := by decide +kernel
private theorem v57 : check cx57 t57 = true := Bool.and_eq_true_iff.mpr ⟨v55,v56⟩
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := by decide +kernel
private theorem v60 : check cx60 t60 = true := Bool.and_eq_true_iff.mpr ⟨v58,v59⟩
private theorem v61 : check cx61 t61 = true := Bool.and_eq_true_iff.mpr ⟨v57,v60⟩
private theorem v62 : check cx62 t62 = true := Bool.and_eq_true_iff.mpr ⟨v54,v61⟩
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v35,v62⟩
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v64,v65⟩
private theorem v67 : check cx67 t67 = true := by decide +kernel
private theorem v68 : check cx68 t68 = true := Bool.and_eq_true_iff.mpr ⟨v66,v67⟩
private theorem v69 : check cx69 t69 = true := by decide +kernel
private theorem v70 : check cx70 t70 = true := Bool.and_eq_true_iff.mpr ⟨v68,v69⟩
private theorem v71 : check cx71 t71 = true := by decide +kernel
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v71,v72⟩
private theorem v74 : check cx74 t74 = true := by decide +kernel
private theorem v75 : check cx75 t75 = true := Bool.and_eq_true_iff.mpr ⟨v73,v74⟩
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := Bool.and_eq_true_iff.mpr ⟨v75,v76⟩
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := Bool.and_eq_true_iff.mpr ⟨v77,v78⟩
private theorem v80 : check cx80 t80 = true := Bool.and_eq_true_iff.mpr ⟨v70,v79⟩
private theorem v81 : check cx81 t81 = true := by decide +kernel
private theorem v82 : check cx82 t82 = true := by decide +kernel
private theorem v83 : check cx83 t83 = true := Bool.and_eq_true_iff.mpr ⟨v81,v82⟩
private theorem v84 : check cx84 t84 = true := by decide +kernel
private theorem v85 : check cx85 t85 = true := Bool.and_eq_true_iff.mpr ⟨v83,v84⟩
private theorem v86 : check cx86 t86 = true := by decide +kernel
private theorem v87 : check cx87 t87 = true := by decide +kernel
private theorem v88 : check cx88 t88 = true := by decide +kernel
private theorem v89 : check cx89 t89 = true := Bool.and_eq_true_iff.mpr ⟨v87,v88⟩
private theorem v90 : check cx90 t90 = true := Bool.and_eq_true_iff.mpr ⟨v86,v89⟩
private theorem v91 : check cx91 t91 = true := Bool.and_eq_true_iff.mpr ⟨v85,v90⟩
private theorem v92 : check cx92 t92 = true := Bool.and_eq_true_iff.mpr ⟨v80,v91⟩
private theorem v93 : check cx93 t93 = true := by decide +kernel
private theorem v94 : check cx94 t94 = true := by decide +kernel
private theorem v95 : check cx95 t95 = true := by decide +kernel
private theorem v96 : check cx96 t96 = true := Bool.and_eq_true_iff.mpr ⟨v94,v95⟩
private theorem v97 : check cx97 t97 = true := by decide +kernel
private theorem v98 : check cx98 t98 = true := Bool.and_eq_true_iff.mpr ⟨v96,v97⟩
private theorem v99 : check cx99 t99 = true := by decide +kernel
private theorem v100 : check cx100 t100 = true := Bool.and_eq_true_iff.mpr ⟨v98,v99⟩
private theorem v101 : check cx101 t101 = true := Bool.and_eq_true_iff.mpr ⟨v93,v100⟩
private theorem v102 : check cx102 t102 = true := by decide +kernel
private theorem v103 : check cx103 t103 = true := by decide +kernel
private theorem v104 : check cx104 t104 = true := by decide +kernel
private theorem v105 : check cx105 t105 = true := Bool.and_eq_true_iff.mpr ⟨v103,v104⟩
private theorem v106 : check cx106 t106 = true := Bool.and_eq_true_iff.mpr ⟨v102,v105⟩
private theorem v107 : check cx107 t107 = true := Bool.and_eq_true_iff.mpr ⟨v101,v106⟩
private theorem v108 : check cx108 t108 = true := Bool.and_eq_true_iff.mpr ⟨v92,v107⟩
private theorem v109 : check cx109 t109 = true := Bool.and_eq_true_iff.mpr ⟨v63,v108⟩
private theorem v110 : check cx110 t110 = true := Bool.and_eq_true_iff.mpr ⟨v22,v109⟩
theorem reject (x : List Int) (h : Holds (stage .c26).model.input x) : False := sound t110 v110 h
end Case26

end FleetHelpers.ElevenBroadCases
