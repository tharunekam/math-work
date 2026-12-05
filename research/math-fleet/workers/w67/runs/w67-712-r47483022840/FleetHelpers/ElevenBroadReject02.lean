import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case2
private def t0 := Certificate.leaf (weights 24 122712750657467504551135287183781263625644936376475200911871707848724281845906641607488214002704605916189620223358754329783810794096211001290340476653728053203654554959872)
private def t1 := Certificate.leaf (weights 26 34540568633411142212141526371399910153934987920244966949854284294875613118560018483743687000523225233005055785132956854965982880306143884092764885969313905400935554900494937445351038976)
private def t2 := Certificate.split 12 t0 t1
private def t3 := Certificate.leaf (weights 24 122727496298198978959530870280544321532762041657850513113208158674231281618733296458603230805867050232972190456697533400139343239021095603290881066711332682005404043976704)
private def t4 := Certificate.leaf (weights 23 7315128606397542641006312388137933580544452289652990053119030481310410756993445242712599739168358914234241635330329875232528118674517932944056175100251487298658304)
private def t5 := Certificate.split 12 t3 t4
private def t6 := Certificate.leaf (weights 23 7315128606502303917775804627052148644195781596724600639530897639521209070475012432242727391008142405094271862485401939976381297789596874740277598863601824459399168)
private def t7 := Certificate.leaf (weights 26 102530385282035081375105528709647945375321920067050393835222194378747821956071398187173867921592111994932486850003100404316876693910810155465646262876891252811973323673005195364948533248)
private def t8 := Certificate.split 24 t6 t7
private def t9 := Certificate.split 14 t5 t8
private def t10 := Certificate.split 18 t2 t9
private def t11 := Certificate.leaf (weights 23 14513391321346224184795539051692113042774446398392792511255608961836770930375821628101983234993924975126871496708380670960274154318144248175475036080678274506702848)
private def t12 := Certificate.leaf (weights 22 865065534195077345819404289187480523896108922088290225445983798521301246190926462488343453071331749282868429941034669637896725902122614000285711518044012544)
private def t13 := Certificate.split 20 t11 t12
private def t14 := Certificate.leaf (weights 25 4084909032985549076134927891587875176837501668989623034447517214058195343342895230585462383231525098747546087751511227862107652228310795975886579780747040463054704930207450546176)
private def t15 := Certificate.split 13 t13 t14
private def t16 := Certificate.leaf (weights 21 51555678850995008081513567597171994225200464572877214093165731135509367063485325831749506175886026643712151285761135116309215925309215962639265447936)
private def t17 := Certificate.split 12 t15 t16
private def t18 := Certificate.split 27 t10 t17
private def t19 := Certificate.leaf (weights 25 1046207660133064857583044670064271240958025069594889189051331264881371022839926393371199854959068705664022146931967726320434038317677920636548856920573034511926146565829740732416)
private def t20 := Certificate.leaf (weights 26 34548867665043564986262718654383302010087388330736222775887017736809140375586126539789682331208498514075453587850342185971524140830705179618937416594837065935051195956975507038483259392)
private def t21 := Certificate.split 18 t19 t20
private def t22 := Certificate.leaf (weights 28 14508707739614023176100056489599256464949606013790463028285619062676928406359724182064626915635438949581988073555809603091877841806632361595706339418255532939701895139148594434248361607794295503331328)
private def t23 := Certificate.leaf (weights 23 7316007300655162086375841022594551957712525232726185952933255693542866589011208781107001473971165904244897103186817497368754399593245289181587958340738722752897024)
private def t24 := Certificate.split 18 t22 t23
private def t25 := Certificate.split 17 t21 t24
private def t26 := Certificate.leaf (weights 28 28859738094547898897840847892929062634112951124019576646686023573864549954165529424446240673287916305201857611364359406322914579198465184000154423153692735013940480869234172703866085321801579269996544)
private def t27 := Certificate.leaf (weights 24 122742238339799632258321843279034059462915824938414980885058891856247950325113500267835394143219300499299160494836799292600298653145122535455401040308263391700574489554944)
private def t28 := Certificate.leaf (weights 27 1149938943563876291615169843179536418505212356577287969831402322267426094176571742438837112204639904021458915605490047959796089001772146992888612511316695503289183674847692627614492992645120000)
private def t29 := Certificate.split 20 t27 t28
private def t30 := Certificate.split 24 t26 t29
private def t31 := Certificate.split 27 t25 t30
private def t32 := Certificate.leaf (weights 21 25988558223534799446994340127273438224480346268192041989876138815149224989442906332240885184950695003207296158142071438031421754061930046022551093248)
private def t33 := Certificate.leaf (weights 24 243494301090750587972965834380690070006550702035531164534437138695839793982201335598799514329565284009313272322377565176918713454372791003908700047787973160451514761756672)
private def t34 := Certificate.split 5 t32 t33
private def t35 := Certificate.leaf (weights 22 865013159942229256394178086954813168321069721949342843042250715806381288702639207573895001706989606317241340920036977443850998031459506802421646535721762816)
private def t36 := Certificate.split 27 t34 t35
private def t37 := Certificate.split 6 t31 t36
private def t38 := Certificate.leaf (weights 24 243464809787320069028684936620735432941753213306333630778701397148061465446163765175904953766907030730104166860513235016852996154327532488767044863615443056984200784683008)
private def t39 := Certificate.leaf (weights 24 243479559049149933521941214434793177356663887040360672246826341525565349348928500358739892809903818470451938307015652180864565055310366970210879127474106210891340393242624)
private def t40 := Certificate.leaf (weights 25 4084909033015036758467055860658475949571985736341004726930057949118636436187168674525140059150531883138053689567068383827829193105508141925353434856689686084269045568229601198080)
private def t41 := Certificate.split 10 t39 t40
private def t42 := Certificate.split 11 t38 t41
private def t43 := Certificate.split 12 t37 t42
private def t44 := Certificate.split 21 t18 t43
private def t45 := Certificate.leaf (weights 24 243494301090750587501597412025726450887670682361290173673614879472444384675946912900457069153807920211096601122667083019172667814613313352837948148100416464821175973855232)
private def t46 := Certificate.leaf (weights 27 4001464499541912083270771492967439414695781906760578051775535222083140637238275152629824673597365845234392034617828137326924496787088426098080155088459729310158474315980463463267278848482426880)
private def t47 := Certificate.leaf (weights 23 14514270015499095342990542144653665326142017807844641831282450662505614393830466625693139894024346579193087384155868840364925742929585074007667405549077331158515712)
private def t48 := Certificate.split 19 t46 t47
private def t49 := Certificate.split 24 t45 t48
private def t50 := Certificate.leaf (weights 25 4084909032985549075256233738716907406981734517220679908196962954698964946952405905511329805671681597599970168647743750911896144615549330250659669852339278682950597859081183051776)
private def t51 := Certificate.split 13 t49 t50
private def t52 := Certificate.leaf (weights 21 51555678850808937379184571670730634960947238952466763197158776505002270580171881410956982527949436793367032377020014566452825232840034485520912367616)
private def t53 := Certificate.split 12 t51 t52
private def t54 := Certificate.leaf (weights 25 4084909153752339471283271478302396903000873017941520754599271024715167943114506371780294143736327844454481158076067296162478960129279167015624852552842790481518388927293626011648)
private def t55 := Certificate.leaf (weights 24 122712754256598325346507182484330506938563290480586920534117089454015693662179708604156597132251974548300738659962206505867860951781861479419033564431311957121438071136256)
private def t56 := Certificate.split 19 t54 t55
private def t57 := Certificate.leaf (weights 22 864960760106653327561013436470506676438588379018895096618055554025036489215965068375491541890276829409945956820567945416733537268169166552802156869767413760)
private def t58 := Certificate.split 12 t56 t57
private def t59 := Certificate.split 21 t53 t58
private def t60 := Certificate.leaf (weights 21 13214362394798567301146063105179988040939008401972952241177016147047966145585845360622163288981715577125916769099908557304092400002870118241567518720)
private def t61 := Certificate.leaf (weights 23 10917774633273259031208395199981924310467549874827304913640266002095620485727540507408206058918101529627207483949894479106592222157672198564464428842963423624966144)
private def t62 := Certificate.split 11 t60 t61
private def t63 := Certificate.leaf (weights 28 24080343730510724451164362754869932231623370677001210265924025662884915830999416543904653869831374356479912934895333662569970434318203944332111787289014351967097289508137275205847869619268389926121472)
private def t64 := Certificate.leaf (weights 25 1047196981753699317319939874178002354234843808119132492698761631200947070078498152122010135840762362332318313530703289853781718029556851035933353176592075414242461230976248852480)
private def t65 := Certificate.leaf (weights 22 221804960714874260509709345098673063101419186662670494773522204776317817271347350603075514408510861064706238062760283245056889195362487984656713244676726784)
private def t66 := Certificate.leaf (weights 26 17581498505620497721895587286665149720785360159524297714396415713177296369644646327274894078938638503380533085120618489859079794366732513382148465952337887997337995149387501557621202944)
private def t67 := Certificate.leaf (weights 29 805396016682814533569012051081773769405983613781901010372842767652683476174451878455005422391465277405011530598844336690429762765990159477838278733339009344817903714938780319943111574484118675670616814690304)
private def t68 := Certificate.split 11 t66 t67
private def t69 := Certificate.leaf (weights 28 14515715363667856205432658597007075815417025965789467279482861641325921183107079916065922282645721915473288038234260123405330242554180260093709894839824251975070173721933791435102497746117469480693760)
private def t70 := Certificate.split 12 t68 t69
private def t71 := Certificate.split 4 t65 t70
private def t72 := Certificate.split 5 t64 t71
private def t73 := Certificate.split 10 t63 t72
private def t74 := Certificate.split 0 t62 t73
private def t75 := Certificate.leaf (weights 20 787823447266303201417795434767747403384887558897609583449206840495219946074872655308025062193017841045784691013035074425474723578182518185984)
private def t76 := Certificate.leaf (weights 26 68562447797463101165503209436343230430290252735045557047746127674437110549092513838987813712557761931754667774162860457204640377676763977779292543302160756048824628580769151418831495168)
private def t77 := Certificate.leaf (weights 22 436329900390003122220332877760226662548131392515342685358816543898603639611836176959777839536586753273012202319653340710198763200801540357399632701944766464)
private def t78 := Certificate.split 3 t76 t77
private def t79 := Certificate.split 11 t75 t78
private def t80 := Certificate.leaf (weights 28 24080343730649925141966454064977524534755431587849012794690283812041854963047523829590029008759941887732222449245903372169536585397773128719956777035352486695158224879115531126895104980553830414438400)
private def t81 := Certificate.split 19 t79 t80
private def t82 := Certificate.leaf (weights 20 787637376541792848599445810733481899750930364162308859158523666486046021368518602335432104418929013479993603460058564193758516085010894692352)
private def t83 := Certificate.leaf (weights 26 170532645412780851593637249097091314688226738018670210382571379654499327921763118740617589079262110108582513461830468687129482378937792967291500135814478345931994490642739141688135032832)
private def t84 := Certificate.split 19 t82 t83
private def t85 := Certificate.split 22 t81 t84
private def t86 := Certificate.split 16 t74 t85
private def t87 := Certificate.leaf (weights 27 2005466210684012413721694761253246719302558182216938328763772882071363793641961204134120656864503079346096596920211751479648073706460153518708195917787330732687205572658856170729065789341585408)
private def t88 := Certificate.leaf (weights 24 243523777975690037145456756184285463283194120977110440646418910226381521452213655632422229569491692957135335092993389200492732414386080382102381206187831662943301875548160)
private def t89 := Certificate.split 2 t87 t88
private def t90 := Certificate.split 23 t86 t89
private def t91 := Certificate.leaf (weights 20 1549224851896130935592672662803833868796914515132048132399918766268080136462774139820371160763224839378438380183439047812973015357911835099136)
private def t92 := Certificate.leaf (weights 26 136527368364255036115509195026043268057774008906273761938058105167135894191019499766078415103039484816957116946266608028637023767483350418912794442669337093640177547238728205503660326912)
private def t93 := Certificate.split 11 t91 t92
private def t94 := Certificate.split 17 t90 t93
private def t95 := Certificate.leaf (weights 29 965785499357192600110216672939031912511972581389823101660162758856755918990914167841909192618327842649828802330182535321196347875828233770265108102681235875902881055603493934960142567952940305372231449530368)
private def t96 := Certificate.leaf (weights 20 787451305817282491814757734023302598347345808875489697434648936334881204115872625643467511965137180960959481818481227738804354417722029776896)
private def t97 := Certificate.leaf (weights 20 787637376541792846616277628548807806720805824094727357240927664037542802879813170470423393945533556745269262316566925419480980658132078305280)
private def t98 := Certificate.leaf (weights 27 1150147778536891494000680777765530014372354734757671999819851395581640917995611886129143433659624362334992161241745675381547889544352841116173297539388895402570162609339329062407886660708614144)
private def t99 := Certificate.split 5 t97 t98
private def t100 := Certificate.split 11 t96 t99
private def t101 := Certificate.leaf (weights 28 38430204389800857613484730122841076557597039598977597255419979354402683020357221456980568799526388387636369406466442760134534181363658884022143697224468485897899216268494725036393582726904624149725184)
private def t102 := Certificate.split 22 t100 t101
private def t103 := Certificate.split 19 t95 t102
private def t104 := Certificate.leaf (weights 28 71917496821532429390302907865501849185316524774168768653130328706181578778034457937629480874474642563259715648535945010607458457358474133135244548614156213252403268240285107906164693071433068191977472)
private def t105 := Certificate.leaf (weights 24 243509035923545269165657644084013716487136809019498697978949807561131265362384476122701030539292257750006172594356837882541081647336796405149701817498895106841947337146368)
private def t106 := Certificate.split 22 t104 t105
private def t107 := Certificate.split 23 t103 t106
private def t108 := Certificate.split 20 t94 t107
private def t109 := Certificate.leaf (weights 23 7316007300498052158218125337745638576890258123411589379020014091601114642397246391059632444735836081776503984561659886304511317151424242773558646639598291518513152)
private def t110 := Certificate.leaf (weights 27 2860854260154283414862176833744551348067813147607286696391813197411364217493561257599141736422524465881114929758373768376022008032319086290782677502421825004048100859646020222931010421602164736)
private def t111 := Certificate.split 11 t109 t110
private def t112 := Certificate.leaf (weights 18 2796266913155971368109381621677213249086498027302484223738584304132336008006543845568988528075834258619402451833404318552170496)
private def t113 := Certificate.leaf (weights 23 10915138550814671691896181214549010463302148725349370936725022495538342384092986038907134601928059667418713815024423043231794951426196350320631233647243159723323392)
private def t114 := Certificate.split 11 t112 t113
private def t115 := Certificate.split 16 t111 t114
private def t116 := Certificate.leaf (weights 19 92329906297021505261708908657112620926116091431439853787251506491333487480901335353667106736636370055579301043774580460851769374683136)
private def t117 := Certificate.leaf (weights 24 243494293892488516756200304489548757027461911851262091424763476914251494220698524083104041859333768283314597960062736285406119053240781962219209200548493349537556031619072)
private def t118 := Certificate.split 19 t116 t117
private def t119 := Certificate.split 20 t115 t118
private def t120 := Certificate.split 21 t108 t119
private def t121 := Certificate.leaf (weights 27 6852850786868385875369607907781962841529841296225269593260334691638677078351372346390268374973200539283388560993209030945641057833750327332662169909492503506488785160944158242572654498291974144)
private def t122 := Certificate.leaf (weights 23 14512512197986376887623238704104655185924454038389095314489485411647083726535225150244377577709242073915279531254947950220289924589908812161895317013463817439428608)
private def t123 := Certificate.split 25 t121 t122
private def t124 := Certificate.leaf (weights 27 6852850548931013640660338422072663367954421693342191954873442250124991304636921153554549700738019260026697486533099214074539753273156002314420979773824524792476419026244394523099396695673438208)
private def t125 := Certificate.leaf (weights 19 46924664677752737027006298964497254973427397194305084347031365097936647540149434212395516241712900646891668657598193596467296061108224)
private def t126 := Certificate.leaf (weights 20 787451305784010456146364239714793665180575010304589588493220669995520257865895646014750893444071453473234590335011891499163822750911984312320)
private def t127 := Certificate.leaf (weights 28 14512211694217225992026257514978831842617383733478094812693774311688529195554611961333177078358305172497514955578433587767155444454141810813498673602362680239900428592209795643118241588645251109625856)
private def t128 := Certificate.leaf (weights 24 122786460865470556520086443740339410612895372817370758500500848719627399500604799563628839219665343428465875410020471741210397793178341960514289256129179704952178102771712)
private def t129 := Certificate.split 18 t127 t128
private def t130 := Certificate.split 4 t126 t129
private def t131 := Certificate.split 5 t125 t130
private def t132 := Certificate.leaf (weights 27 864856005289214276478217071431034568961514352854386697611398757966623236731013343857653525338307989082468243176084871507610621019829796697951021528742876784508851355493193088807610678536839168)
private def t133 := Certificate.leaf (weights 23 3718633654164334961236515154155242540899848254473822399543646763594297800848158065379576421507287202986329283602534649792129125785358984975219925453079000412860416)
private def t134 := Certificate.leaf (weights 27 579773067014556313355171205921989630467104932617288186208152202518902354772230673493674017935743313438209249629774656642009371024040809960510390643554276980997090137884622332453154557943357440)
private def t135 := Certificate.split 5 t133 t134
private def t136 := Certificate.split 9 t132 t135
private def t137 := Certificate.split 6 t131 t136
private def t138 := Certificate.leaf (weights 27 864786387966070281364846220551966781216100548090136157140752742539819909216742923789979328654636558498632316077219987619586691764561835753303745643216060454031928070430953255580614813076692992)
private def t139 := Certificate.leaf (weights 23 3717754960011463990344910464546032345679753206717683084895425885611373035879253135944407136289622538778709156685059618910193491673303788028456718077395209700782080)
private def t140 := Certificate.leaf (weights 27 579703449691412318241800355042921842721691127853037645737506253636171685995968657900374906567632818822149973898274991795418794390832362015878655948702962538438971274161550865553654801496023040)
private def t141 := Certificate.split 5 t139 t140
private def t142 := Certificate.split 9 t138 t141
private def t143 := Certificate.split 12 t137 t142
private def t144 := Certificate.split 10 t124 t143
private def t145 := Certificate.split 11 t123 t144
private def t146 := Certificate.split 24 t120 t145
private def t147 := Certificate.split 27 t59 t146
private def t148 := Certificate.split 26 t44 t147
private def cx148 : List Row := (stage .c2).model.input
private def cx147 : List Row := ((splitRow 26).flip :: cx148)
private def cx146 : List Row := ((splitRow 27).flip :: cx147)
private def cx145 : List Row := ((splitRow 24).flip :: cx146)
private def cx144 : List Row := ((splitRow 11).flip :: cx145)
private def cx143 : List Row := ((splitRow 10).flip :: cx144)
private def cx142 : List Row := ((splitRow 12).flip :: cx143)
private def cx141 : List Row := ((splitRow 9).flip :: cx142)
private def cx140 : List Row := ((splitRow 5).flip :: cx141)
private def cx139 : List Row := (splitRow 5 :: cx141)
private def cx138 : List Row := (splitRow 9 :: cx142)
private def cx137 : List Row := (splitRow 12 :: cx143)
private def cx136 : List Row := ((splitRow 6).flip :: cx137)
private def cx135 : List Row := ((splitRow 9).flip :: cx136)
private def cx134 : List Row := ((splitRow 5).flip :: cx135)
private def cx133 : List Row := (splitRow 5 :: cx135)
private def cx132 : List Row := (splitRow 9 :: cx136)
private def cx131 : List Row := (splitRow 6 :: cx137)
private def cx130 : List Row := ((splitRow 5).flip :: cx131)
private def cx129 : List Row := ((splitRow 4).flip :: cx130)
private def cx128 : List Row := ((splitRow 18).flip :: cx129)
private def cx127 : List Row := (splitRow 18 :: cx129)
private def cx126 : List Row := (splitRow 4 :: cx130)
private def cx125 : List Row := (splitRow 5 :: cx131)
private def cx124 : List Row := (splitRow 10 :: cx144)
private def cx123 : List Row := (splitRow 11 :: cx145)
private def cx122 : List Row := ((splitRow 25).flip :: cx123)
private def cx121 : List Row := (splitRow 25 :: cx123)
private def cx120 : List Row := (splitRow 24 :: cx146)
private def cx119 : List Row := ((splitRow 21).flip :: cx120)
private def cx118 : List Row := ((splitRow 20).flip :: cx119)
private def cx117 : List Row := ((splitRow 19).flip :: cx118)
private def cx116 : List Row := (splitRow 19 :: cx118)
private def cx115 : List Row := (splitRow 20 :: cx119)
private def cx114 : List Row := ((splitRow 16).flip :: cx115)
private def cx113 : List Row := ((splitRow 11).flip :: cx114)
private def cx112 : List Row := (splitRow 11 :: cx114)
private def cx111 : List Row := (splitRow 16 :: cx115)
private def cx110 : List Row := ((splitRow 11).flip :: cx111)
private def cx109 : List Row := (splitRow 11 :: cx111)
private def cx108 : List Row := (splitRow 21 :: cx120)
private def cx107 : List Row := ((splitRow 20).flip :: cx108)
private def cx106 : List Row := ((splitRow 23).flip :: cx107)
private def cx105 : List Row := ((splitRow 22).flip :: cx106)
private def cx104 : List Row := (splitRow 22 :: cx106)
private def cx103 : List Row := (splitRow 23 :: cx107)
private def cx102 : List Row := ((splitRow 19).flip :: cx103)
private def cx101 : List Row := ((splitRow 22).flip :: cx102)
private def cx100 : List Row := (splitRow 22 :: cx102)
private def cx99 : List Row := ((splitRow 11).flip :: cx100)
private def cx98 : List Row := ((splitRow 5).flip :: cx99)
private def cx97 : List Row := (splitRow 5 :: cx99)
private def cx96 : List Row := (splitRow 11 :: cx100)
private def cx95 : List Row := (splitRow 19 :: cx103)
private def cx94 : List Row := (splitRow 20 :: cx108)
private def cx93 : List Row := ((splitRow 17).flip :: cx94)
private def cx92 : List Row := ((splitRow 11).flip :: cx93)
private def cx91 : List Row := (splitRow 11 :: cx93)
private def cx90 : List Row := (splitRow 17 :: cx94)
private def cx89 : List Row := ((splitRow 23).flip :: cx90)
private def cx88 : List Row := ((splitRow 2).flip :: cx89)
private def cx87 : List Row := (splitRow 2 :: cx89)
private def cx86 : List Row := (splitRow 23 :: cx90)
private def cx85 : List Row := ((splitRow 16).flip :: cx86)
private def cx84 : List Row := ((splitRow 22).flip :: cx85)
private def cx83 : List Row := ((splitRow 19).flip :: cx84)
private def cx82 : List Row := (splitRow 19 :: cx84)
private def cx81 : List Row := (splitRow 22 :: cx85)
private def cx80 : List Row := ((splitRow 19).flip :: cx81)
private def cx79 : List Row := (splitRow 19 :: cx81)
private def cx78 : List Row := ((splitRow 11).flip :: cx79)
private def cx77 : List Row := ((splitRow 3).flip :: cx78)
private def cx76 : List Row := (splitRow 3 :: cx78)
private def cx75 : List Row := (splitRow 11 :: cx79)
private def cx74 : List Row := (splitRow 16 :: cx86)
private def cx73 : List Row := ((splitRow 0).flip :: cx74)
private def cx72 : List Row := ((splitRow 10).flip :: cx73)
private def cx71 : List Row := ((splitRow 5).flip :: cx72)
private def cx70 : List Row := ((splitRow 4).flip :: cx71)
private def cx69 : List Row := ((splitRow 12).flip :: cx70)
private def cx68 : List Row := (splitRow 12 :: cx70)
private def cx67 : List Row := ((splitRow 11).flip :: cx68)
private def cx66 : List Row := (splitRow 11 :: cx68)
private def cx65 : List Row := (splitRow 4 :: cx71)
private def cx64 : List Row := (splitRow 5 :: cx72)
private def cx63 : List Row := (splitRow 10 :: cx73)
private def cx62 : List Row := (splitRow 0 :: cx74)
private def cx61 : List Row := ((splitRow 11).flip :: cx62)
private def cx60 : List Row := (splitRow 11 :: cx62)
private def cx59 : List Row := (splitRow 27 :: cx147)
private def cx58 : List Row := ((splitRow 21).flip :: cx59)
private def cx57 : List Row := ((splitRow 12).flip :: cx58)
private def cx56 : List Row := (splitRow 12 :: cx58)
private def cx55 : List Row := ((splitRow 19).flip :: cx56)
private def cx54 : List Row := (splitRow 19 :: cx56)
private def cx53 : List Row := (splitRow 21 :: cx59)
private def cx52 : List Row := ((splitRow 12).flip :: cx53)
private def cx51 : List Row := (splitRow 12 :: cx53)
private def cx50 : List Row := ((splitRow 13).flip :: cx51)
private def cx49 : List Row := (splitRow 13 :: cx51)
private def cx48 : List Row := ((splitRow 24).flip :: cx49)
private def cx47 : List Row := ((splitRow 19).flip :: cx48)
private def cx46 : List Row := (splitRow 19 :: cx48)
private def cx45 : List Row := (splitRow 24 :: cx49)
private def cx44 : List Row := (splitRow 26 :: cx148)
private def cx43 : List Row := ((splitRow 21).flip :: cx44)
private def cx42 : List Row := ((splitRow 12).flip :: cx43)
private def cx41 : List Row := ((splitRow 11).flip :: cx42)
private def cx40 : List Row := ((splitRow 10).flip :: cx41)
private def cx39 : List Row := (splitRow 10 :: cx41)
private def cx38 : List Row := (splitRow 11 :: cx42)
private def cx37 : List Row := (splitRow 12 :: cx43)
private def cx36 : List Row := ((splitRow 6).flip :: cx37)
private def cx35 : List Row := ((splitRow 27).flip :: cx36)
private def cx34 : List Row := (splitRow 27 :: cx36)
private def cx33 : List Row := ((splitRow 5).flip :: cx34)
private def cx32 : List Row := (splitRow 5 :: cx34)
private def cx31 : List Row := (splitRow 6 :: cx37)
private def cx30 : List Row := ((splitRow 27).flip :: cx31)
private def cx29 : List Row := ((splitRow 24).flip :: cx30)
private def cx28 : List Row := ((splitRow 20).flip :: cx29)
private def cx27 : List Row := (splitRow 20 :: cx29)
private def cx26 : List Row := (splitRow 24 :: cx30)
private def cx25 : List Row := (splitRow 27 :: cx31)
private def cx24 : List Row := ((splitRow 17).flip :: cx25)
private def cx23 : List Row := ((splitRow 18).flip :: cx24)
private def cx22 : List Row := (splitRow 18 :: cx24)
private def cx21 : List Row := (splitRow 17 :: cx25)
private def cx20 : List Row := ((splitRow 18).flip :: cx21)
private def cx19 : List Row := (splitRow 18 :: cx21)
private def cx18 : List Row := (splitRow 21 :: cx44)
private def cx17 : List Row := ((splitRow 27).flip :: cx18)
private def cx16 : List Row := ((splitRow 12).flip :: cx17)
private def cx15 : List Row := (splitRow 12 :: cx17)
private def cx14 : List Row := ((splitRow 13).flip :: cx15)
private def cx13 : List Row := (splitRow 13 :: cx15)
private def cx12 : List Row := ((splitRow 20).flip :: cx13)
private def cx11 : List Row := (splitRow 20 :: cx13)
private def cx10 : List Row := (splitRow 27 :: cx18)
private def cx9 : List Row := ((splitRow 18).flip :: cx10)
private def cx8 : List Row := ((splitRow 14).flip :: cx9)
private def cx7 : List Row := ((splitRow 24).flip :: cx8)
private def cx6 : List Row := (splitRow 24 :: cx8)
private def cx5 : List Row := (splitRow 14 :: cx9)
private def cx4 : List Row := ((splitRow 12).flip :: cx5)
private def cx3 : List Row := (splitRow 12 :: cx5)
private def cx2 : List Row := (splitRow 18 :: cx10)
private def cx1 : List Row := ((splitRow 12).flip :: cx2)
private def cx0 : List Row := (splitRow 12 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 t6 = true := by decide +kernel
private theorem v7 : check cx7 t7 = true := by decide +kernel
private theorem v8 : check cx8 t8 = true := Bool.and_eq_true_iff.mpr ⟨v6,v7⟩
private theorem v9 : check cx9 t9 = true := Bool.and_eq_true_iff.mpr ⟨v5,v8⟩
private theorem v10 : check cx10 t10 = true := Bool.and_eq_true_iff.mpr ⟨v2,v9⟩
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v11,v12⟩
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 t16 = true := by decide +kernel
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v15,v16⟩
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v10,v17⟩
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := by decide +kernel
private theorem v21 : check cx21 t21 = true := Bool.and_eq_true_iff.mpr ⟨v19,v20⟩
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v22,v23⟩
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v21,v24⟩
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v27,v28⟩
private theorem v30 : check cx30 t30 = true := Bool.and_eq_true_iff.mpr ⟨v26,v29⟩
private theorem v31 : check cx31 t31 = true := Bool.and_eq_true_iff.mpr ⟨v25,v30⟩
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v32,v33⟩
private theorem v35 : check cx35 t35 = true := by decide +kernel
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v34,v35⟩
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v31,v36⟩
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := by decide +kernel
private theorem v41 : check cx41 t41 = true := Bool.and_eq_true_iff.mpr ⟨v39,v40⟩
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v38,v41⟩
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v37,v42⟩
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v18,v43⟩
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v46,v47⟩
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v45,v48⟩
private theorem v50 : check cx50 t50 = true := by decide +kernel
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v49,v50⟩
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v51,v52⟩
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
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := by decide +kernel
private theorem v67 : check cx67 t67 = true := by decide +kernel
private theorem v68 : check cx68 t68 = true := Bool.and_eq_true_iff.mpr ⟨v66,v67⟩
private theorem v69 : check cx69 t69 = true := by decide +kernel
private theorem v70 : check cx70 t70 = true := Bool.and_eq_true_iff.mpr ⟨v68,v69⟩
private theorem v71 : check cx71 t71 = true := Bool.and_eq_true_iff.mpr ⟨v65,v70⟩
private theorem v72 : check cx72 t72 = true := Bool.and_eq_true_iff.mpr ⟨v64,v71⟩
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v63,v72⟩
private theorem v74 : check cx74 t74 = true := Bool.and_eq_true_iff.mpr ⟨v62,v73⟩
private theorem v75 : check cx75 t75 = true := by decide +kernel
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := by decide +kernel
private theorem v78 : check cx78 t78 = true := Bool.and_eq_true_iff.mpr ⟨v76,v77⟩
private theorem v79 : check cx79 t79 = true := Bool.and_eq_true_iff.mpr ⟨v75,v78⟩
private theorem v80 : check cx80 t80 = true := by decide +kernel
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v79,v80⟩
private theorem v82 : check cx82 t82 = true := by decide +kernel
private theorem v83 : check cx83 t83 = true := by decide +kernel
private theorem v84 : check cx84 t84 = true := Bool.and_eq_true_iff.mpr ⟨v82,v83⟩
private theorem v85 : check cx85 t85 = true := Bool.and_eq_true_iff.mpr ⟨v81,v84⟩
private theorem v86 : check cx86 t86 = true := Bool.and_eq_true_iff.mpr ⟨v74,v85⟩
private theorem v87 : check cx87 t87 = true := by decide +kernel
private theorem v88 : check cx88 t88 = true := by decide +kernel
private theorem v89 : check cx89 t89 = true := Bool.and_eq_true_iff.mpr ⟨v87,v88⟩
private theorem v90 : check cx90 t90 = true := Bool.and_eq_true_iff.mpr ⟨v86,v89⟩
private theorem v91 : check cx91 t91 = true := by decide +kernel
private theorem v92 : check cx92 t92 = true := by decide +kernel
private theorem v93 : check cx93 t93 = true := Bool.and_eq_true_iff.mpr ⟨v91,v92⟩
private theorem v94 : check cx94 t94 = true := Bool.and_eq_true_iff.mpr ⟨v90,v93⟩
private theorem v95 : check cx95 t95 = true := by decide +kernel
private theorem v96 : check cx96 t96 = true := by decide +kernel
private theorem v97 : check cx97 t97 = true := by decide +kernel
private theorem v98 : check cx98 t98 = true := by decide +kernel
private theorem v99 : check cx99 t99 = true := Bool.and_eq_true_iff.mpr ⟨v97,v98⟩
private theorem v100 : check cx100 t100 = true := Bool.and_eq_true_iff.mpr ⟨v96,v99⟩
private theorem v101 : check cx101 t101 = true := by decide +kernel
private theorem v102 : check cx102 t102 = true := Bool.and_eq_true_iff.mpr ⟨v100,v101⟩
private theorem v103 : check cx103 t103 = true := Bool.and_eq_true_iff.mpr ⟨v95,v102⟩
private theorem v104 : check cx104 t104 = true := by decide +kernel
private theorem v105 : check cx105 t105 = true := by decide +kernel
private theorem v106 : check cx106 t106 = true := Bool.and_eq_true_iff.mpr ⟨v104,v105⟩
private theorem v107 : check cx107 t107 = true := Bool.and_eq_true_iff.mpr ⟨v103,v106⟩
private theorem v108 : check cx108 t108 = true := Bool.and_eq_true_iff.mpr ⟨v94,v107⟩
private theorem v109 : check cx109 t109 = true := by decide +kernel
private theorem v110 : check cx110 t110 = true := by decide +kernel
private theorem v111 : check cx111 t111 = true := Bool.and_eq_true_iff.mpr ⟨v109,v110⟩
private theorem v112 : check cx112 t112 = true := by decide +kernel
private theorem v113 : check cx113 t113 = true := by decide +kernel
private theorem v114 : check cx114 t114 = true := Bool.and_eq_true_iff.mpr ⟨v112,v113⟩
private theorem v115 : check cx115 t115 = true := Bool.and_eq_true_iff.mpr ⟨v111,v114⟩
private theorem v116 : check cx116 t116 = true := by decide +kernel
private theorem v117 : check cx117 t117 = true := by decide +kernel
private theorem v118 : check cx118 t118 = true := Bool.and_eq_true_iff.mpr ⟨v116,v117⟩
private theorem v119 : check cx119 t119 = true := Bool.and_eq_true_iff.mpr ⟨v115,v118⟩
private theorem v120 : check cx120 t120 = true := Bool.and_eq_true_iff.mpr ⟨v108,v119⟩
private theorem v121 : check cx121 t121 = true := by decide +kernel
private theorem v122 : check cx122 t122 = true := by decide +kernel
private theorem v123 : check cx123 t123 = true := Bool.and_eq_true_iff.mpr ⟨v121,v122⟩
private theorem v124 : check cx124 t124 = true := by decide +kernel
private theorem v125 : check cx125 t125 = true := by decide +kernel
private theorem v126 : check cx126 t126 = true := by decide +kernel
private theorem v127 : check cx127 t127 = true := by decide +kernel
private theorem v128 : check cx128 t128 = true := by decide +kernel
private theorem v129 : check cx129 t129 = true := Bool.and_eq_true_iff.mpr ⟨v127,v128⟩
private theorem v130 : check cx130 t130 = true := Bool.and_eq_true_iff.mpr ⟨v126,v129⟩
private theorem v131 : check cx131 t131 = true := Bool.and_eq_true_iff.mpr ⟨v125,v130⟩
private theorem v132 : check cx132 t132 = true := by decide +kernel
private theorem v133 : check cx133 t133 = true := by decide +kernel
private theorem v134 : check cx134 t134 = true := by decide +kernel
private theorem v135 : check cx135 t135 = true := Bool.and_eq_true_iff.mpr ⟨v133,v134⟩
private theorem v136 : check cx136 t136 = true := Bool.and_eq_true_iff.mpr ⟨v132,v135⟩
private theorem v137 : check cx137 t137 = true := Bool.and_eq_true_iff.mpr ⟨v131,v136⟩
private theorem v138 : check cx138 t138 = true := by decide +kernel
private theorem v139 : check cx139 t139 = true := by decide +kernel
private theorem v140 : check cx140 t140 = true := by decide +kernel
private theorem v141 : check cx141 t141 = true := Bool.and_eq_true_iff.mpr ⟨v139,v140⟩
private theorem v142 : check cx142 t142 = true := Bool.and_eq_true_iff.mpr ⟨v138,v141⟩
private theorem v143 : check cx143 t143 = true := Bool.and_eq_true_iff.mpr ⟨v137,v142⟩
private theorem v144 : check cx144 t144 = true := Bool.and_eq_true_iff.mpr ⟨v124,v143⟩
private theorem v145 : check cx145 t145 = true := Bool.and_eq_true_iff.mpr ⟨v123,v144⟩
private theorem v146 : check cx146 t146 = true := Bool.and_eq_true_iff.mpr ⟨v120,v145⟩
private theorem v147 : check cx147 t147 = true := Bool.and_eq_true_iff.mpr ⟨v59,v146⟩
private theorem v148 : check cx148 t148 = true := Bool.and_eq_true_iff.mpr ⟨v44,v147⟩
theorem reject (x : List Int) (h : Holds (stage .c2).model.input x) : False := sound t148 v148 h
end Case2

end FleetHelpers.ElevenBroadCases
