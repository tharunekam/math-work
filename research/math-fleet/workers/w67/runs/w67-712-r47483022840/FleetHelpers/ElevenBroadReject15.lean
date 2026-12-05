import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case15
private def t0 := Certificate.leaf (weights 33 63792971453411550565887845145652241351804174122883408714101301245871469493133091940717118493225058159528635690309506606698992241485235805742320228325080087444660142396606848881540228089654840222799886909570254079126287499613395270803456)
private def t1 := Certificate.leaf (weights 23 3715118875143635465388586523920046655069840242049434665285163691351969769688461363413521715159720316067867469553247632585958400436180949942801219679747116999131136)
private def t2 := Certificate.leaf (weights 30 5429775607268519784548642654825011095904440779699739976280133977692090277744084373785497015030089940714458966308994297389643262200563886295047986969437798845885119097788824208470810898077326980168912273098074505216)
private def t3 := Certificate.split 29 t1 t2
private def t4 := Certificate.leaf (weights 30 6776041719814770040522865385220873776279881390485686475951987571183356218747453885266107387069031007619767717981263578955855711363512539793617173560373917673871314012532135819115672415270892975638712684824991125504)
private def t5 := Certificate.split 33 t3 t4
private def t6 := Certificate.split 30 t0 t5
private def t7 := Certificate.leaf (weights 32 3802357402636198758310041978239264599065472179201292425550560648419954193084594508904589664545383828603332952033157004058752972112555386073971038072409490213127197677369729936807457474182403779343883651941067807148920700481347584)
private def t8 := Certificate.leaf (weights 23 10911623773836568032150415852074425288500218739060445036259617036733176530336810065324067121420200113766151695150487386163083138718075833586954532660940123297296384)
private def t9 := Certificate.split 11 t7 t8
private def t10 := Certificate.split 12 t6 t9
private def t11 := Certificate.leaf (weights 27 579424963290382626312085142406893885773260040404287377881883338958380304766845581810358459994947997258770793760382305496094666782138092655435361812263177351057138263100635546818345545295216640)
private def t12 := Certificate.leaf (weights 30 5429446688189268516221904723276888638106661666222540566010696114419681239318432533807655395089613003540652290454817230557795367573403996268813188748167731866151058610905860752888637526679181051685098717787812020224)
private def t13 := Certificate.split 21 t11 t12
private def t14 := Certificate.leaf (weights 29 163113223594991605405826997081609013084520245594655035340803347912523494458215952237193544019856682197047094990689731299386626164288807026876970860736248180220406674528437088695300680263078369585251588521984)
private def t15 := Certificate.leaf (weights 28 19290438072760183873608300689937888425831018523753807781992435288441457827210590371365141948577669917346104736332844313461411351801896370447533974500343442407555312824753850323186899148572834666659840)
private def t16 := Certificate.split 29 t14 t15
private def t17 := Certificate.leaf (weights 27 1149730091548799629081315449882338337281254052521353833756938392758346003785566140513091038663956484139049367120661374535680035765744100920260164720658922623277457358281832868893854680112709632)
private def t18 := Certificate.split 15 t16 t17
private def t19 := Certificate.split 31 t13 t18
private def t20 := Certificate.leaf (weights 29 163093628060580991168350600560036153224192003018806747659556083117840564871935010897220399307573021268975029527805500096290728997136375508621225322376115344988815673343763387444706711261375445966120418295808)
private def t21 := Certificate.leaf (weights 33 38358065273145194385630898345548532511407390527324552679821057530383085466801432696231310380359144077299844237075761428641630746894832025335617953197757924888559671912398282234866919067128902728522092952849678004042233701192043979628544)
private def t22 := Certificate.split 29 t20 t21
private def t23 := Certificate.leaf (weights 24 62373577957006375447168410224147015167711775658619177452291646071256520790494723062024753565258579028333859405150104211322295127443420523205312082675887881637769970196480)
private def t24 := Certificate.leaf (weights 26 68545849731477741466624859256513449315419885038042107203134497607495366012097382617050359005076868974767379641321758591690639701624712458123944973026830842753201812165926257297062903808)
private def t25 := Certificate.split 34 t23 t24
private def t26 := Certificate.leaf (weights 21 13208118895837227993945003765419429985681037979846424580836260389487077110898036096810322599175904771747000423357296899963336289730642073445440958464)
private def t27 := Certificate.leaf (weights 26 34565466739642482570916021592692003923466640252337112646595479692846977982897696742877645224924262703349945998739418682417001892906841831028672336492006314483538490632759854078059618304)
private def t28 := Certificate.leaf (weights 31 113721723779892189932303039233059895618882267209647152824726141432598503577703173469444562149784224761808667587781023271837105723380859464621456326233747746582351986786061646960430939911627882821156950908216461616559968256)
private def t29 := Certificate.split 23 t27 t28
private def t30 := Certificate.leaf (weights 27 579842684308653697755062177839805130878359897927433253008306349832937832420857200371479111518157681480380669857846557973580019732464309484955821571869236354475233079680394611768031881686163456)
private def t31 := Certificate.split 24 t29 t30
private def t32 := Certificate.leaf (weights 26 34557167708010059752568686933654747209967329125313851871888566804598827863209487364377610863836615534428221017652052936131554356005979987141165064743271195003449164848947049291258535936)
private def t33 := Certificate.split 27 t31 t32
private def t34 := Certificate.split 25 t26 t33
private def t35 := Certificate.split 29 t25 t34
private def t36 := Certificate.leaf (weights 30 4083838092669912443887641665958259577982489259250666010216885410361390155065734778648090323500442801837685855806570124583285585510437411731506370946088164586277929714374226875359754529736977234312879104548266860544)
private def t37 := Certificate.leaf (weights 31 136291772838533051023787668502691194138348724959742704938250480944098201317809544050718546344289602070589080551554513560487240913511629344920909902974787214993952282035719771113857216470943742897231373000409186627900956672)
private def t38 := Certificate.split 23 t36 t37
private def t39 := Certificate.split 28 t35 t38
private def t40 := Certificate.leaf (weights 26 34544718145022736501431573185802625286548357302441176990766931376056511452547685993598771432308370898606617313517399807049124299073920517780862942230506769168355286551701225735083532288)
private def t41 := Certificate.leaf (weights 27 579564215016077717301578685871282618587035027610320065305867267730140540120050981096282238623314014483934538382581764020361635442737607860036283489981585344245866625806114038096413418191855616)
private def t42 := Certificate.split 29 t40 t41
private def t43 := Certificate.split 30 t39 t42
private def t44 := Certificate.leaf (weights 28 9723473735903406063384249035438846454545907216529105029226741428566721843762335431626432722709429387516746765178614092358888994739822796932244356352074669095966957716627158124967725832514707057033216)
private def t45 := Certificate.leaf (weights 36 271253038418803938471494716294642148917744654460972573761081564314128157905066279095431864138207541613683617778380107739831131566270806436707832603858614919968503997041287199442086116182601142843057111668661286774686709526276701034030165543400732880646737920)
private def t46 := Certificate.leaf (weights 31 68515433789093700969428890738868837335437970249903651580397279039012057915752982414241132039363099669509288581102565529995070615730846499992587004986224066004362047891076951457180853762357121219549900721898837647078469632)
private def t47 := Certificate.split 28 t45 t46
private def t48 := Certificate.split 11 t44 t47
private def t49 := Certificate.leaf (weights 31 68509918136501760224979225688290615785458581011871661593581553080161098336198875868460715522190407974824699255641523015424625691624186761046377056649204637370911964519026368498497632476044186479559842768990290439581999104)
private def t50 := Certificate.leaf (weights 29 163152419450214536958534275386876640249281815529639199474279018016783975387017803504577484672852912864012738241110887328806779828037380179386360964087017973523758191427541454727132218043953379897824476405760)
private def t51 := Certificate.leaf (weights 28 9724642005784438652649026853871114020741755783192444960016364420729858455553576124273412462277279352992686886917889032319075932392898043582764984477465333138098599818321044827415170642430151685578752)
private def t52 := Certificate.split 14 t50 t51
private def t53 := Certificate.split 32 t49 t52
private def t54 := Certificate.split 34 t48 t53
private def t55 := Certificate.split 15 t43 t54
private def t56 := Certificate.split 31 t22 t55
private def t57 := Certificate.split 33 t19 t56
private def t58 := Certificate.split 35 t10 t57
private def t59 := Certificate.leaf (weights 34 750255817923338853951488088015647801017343195239657903806382435627418913732053114900308010166785132933898942639807118569292824295949333412864127975665994275324508260152515341510141198700517449169126124336549985841719770584982821762706731720704)
private def t60 := Certificate.leaf (weights 32 1528345962577930688250621516314820533565381426185240245015822052974336288961223535249039222240191846198068191410912257191602480349992185911531216424971854946546908305353065487486816134466930205715550373539084988021319416303075328)
private def t61 := Certificate.split 14 t59 t60
private def t62 := Certificate.leaf (weights 31 136275224534819794553103605430506815477580437894738356897505060272731067554174238495654098393334345246070660646160596770533917417053002744250286311249557681462562172165094428361780764656592530385739002472528107866475749376)
private def t63 := Certificate.split 35 t61 t62
private def t64 := Certificate.leaf (weights 31 136280737493235797940350768714180515407370167562941588230970561131253593176446198113180369569468989852931429221698187417720651563881186290137798255122238631960141618376556099215588681789310264368573210863037021661297688576)
private def t65 := Certificate.leaf (weights 28 19291605487044365975078855011169652774718598568489243551324685277034290715726790032923339152205468606510268551583827307592264930411679053634893289629982317561172982111456281153289725736022149221597184)
private def t66 := Certificate.leaf (weights 30 5430104365762361763315249248315396495474672932867586874299108033689196588803525253311386386302020219607735183928842768884826609605398495577513426412566711930121329777353433136747281937249839728081153848753883463680)
private def t67 := Certificate.split 13 t65 t66
private def t68 := Certificate.split 14 t64 t67
private def t69 := Certificate.leaf (weights 31 45917807815074603652162992412165025318353624885785058654102717840842624178353753287661972819790028391150893307474052357881419551944891574717410925148071646885498257290670692443281726650405056757508731955041654544246267904)
private def t70 := Certificate.leaf (weights 33 51079398521642210208221528534401135092089412997947043470456556668965444172370637007041046336027539791964532303103297573596421507933998501125550039415031621483041768060989442700328507325582708555197100984070055299809599550839899794997248)
private def t71 := Certificate.split 12 t69 t70
private def t72 := Certificate.leaf (weights 25 2058778383985191161321603970189621671147767836704582108041813851501971368169809231886138054040929214823488267646412468126039034570659814673358973029997156621944905165512208556032)
private def t73 := Certificate.split 21 t71 t72
private def t74 := Certificate.split 25 t68 t73
private def t75 := Certificate.split 6 t63 t74
private def t76 := Certificate.leaf (weights 30 10815826171742180714571078343051279247614585567373144849823654923561116019835280923810145360738745375088364531176529292918816843262869180920069972862522688617862419594223416521149103663397458144497420459376384163840)
private def t77 := Certificate.leaf (weights 25 2058778323528082149144124293454971186449737253167563105664926596888732034950223239758327714797247794746837057701021979824301569280020200698721545330013663244674101092074869760000)
private def t78 := Certificate.leaf (weights 26 68533401183287116300048525008676596994538273558121399517425411765510094872544171117273588898756183349447658550446445439429779998311028637806422218334471776736465406083506316434005311488)
private def t79 := Certificate.split 14 t77 t78
private def t80 := Certificate.split 34 t76 t79
private def t81 := Certificate.leaf (weights 31 136275223188225244507436603767759805844727954649391905060535795808959395940732011779643323817778722814119377866029850617011545164688791115745469476369582916286088289039438741592988079997882239757726231315833206401610612736)
private def t82 := Certificate.leaf (weights 29 323620236394712652160667190473401911657332418211444763614541412632404133057619087025558629740277395390516434394803254302229686333862205905901293957536934274688271114836909625600372201669400919328194004271104)
private def t83 := Certificate.split 31 t81 t82
private def t84 := Certificate.split 35 t80 t83
private def t85 := Certificate.split 33 t75 t84
private def t86 := Certificate.leaf (weights 32 1528253357523229374572239470630567100370801549189297364745614725654704221810250365392469196708525259685966079781784389491950743326306297892897396685940554057882358913676029253645819486484673690989874534361357387049004090901164032)
private def t87 := Certificate.leaf (weights 30 5429446687993317957348910949617744526989311008236760339315037495699326063480496537433476320791075450422117436663421728728994760281692195566838595537183641569384217593649563660805251746130339872904304454649805553664)
private def t88 := Certificate.split 14 t86 t87
private def t89 := Certificate.leaf (weights 33 38358065272589925398828709958111251293472583633436664113324255306970630777499606454194229228870696078131441760659207127897761826180366368018451042872946614183101523342816148287192431471925293235368623601856881912663971675394433035083776)
private def t90 := Certificate.leaf (weights 29 323639846281320749558671567580573190392739276272431516653300502822144662486027276785126185492267541360467058961436294718833561522928862963161862218946414604730850509182769716227075076085014589248722859737088)
private def t91 := Certificate.leaf (weights 29 163113223605503469493870748751124684991670007621623889756768727650946362348359041002551585684514710072949821733952104474152609082146683114262525895806880533776229305913427000447550543140486876778892107980800)
private def t92 := Certificate.split 24 t90 t91
private def t93 := Certificate.split 25 t89 t92
private def t94 := Certificate.split 29 t88 t93
private def t95 := Certificate.leaf (weights 32 2286226317582146287430614269092875067986477296739954868269802895923640444443532383091356547420509362963665636970187228838938704698220952938503248700706615243838927802573133057701167463042560179061775627520913496844077517586358272)
private def t96 := Certificate.leaf (weights 29 484146849502399036402889251339427415116505828198269069188957215054288469313385776794262724958039157328898444303308205594733578750405927348873243855634938321484905850027357160883708501286936307099012780072960)
private def t97 := Certificate.leaf (weights 30 13509015834323286885281089392372317405643533715409249393131354504769115250020095334407530589101614399367848360959909724352400592148705888690811229327595597807378625690466278808937945269703667345373174631245381935104)
private def t98 := Certificate.split 31 t96 t97
private def t99 := Certificate.split 33 t95 t98
private def t100 := Certificate.split 35 t94 t99
private def t101 := Certificate.split 30 t85 t100
private def t102 := Certificate.split 19 t58 t101
private def cx102 : List Row := (stage .c15).model.input
private def cx101 : List Row := ((splitRow 19).flip :: cx102)
private def cx100 : List Row := ((splitRow 30).flip :: cx101)
private def cx99 : List Row := ((splitRow 35).flip :: cx100)
private def cx98 : List Row := ((splitRow 33).flip :: cx99)
private def cx97 : List Row := ((splitRow 31).flip :: cx98)
private def cx96 : List Row := (splitRow 31 :: cx98)
private def cx95 : List Row := (splitRow 33 :: cx99)
private def cx94 : List Row := (splitRow 35 :: cx100)
private def cx93 : List Row := ((splitRow 29).flip :: cx94)
private def cx92 : List Row := ((splitRow 25).flip :: cx93)
private def cx91 : List Row := ((splitRow 24).flip :: cx92)
private def cx90 : List Row := (splitRow 24 :: cx92)
private def cx89 : List Row := (splitRow 25 :: cx93)
private def cx88 : List Row := (splitRow 29 :: cx94)
private def cx87 : List Row := ((splitRow 14).flip :: cx88)
private def cx86 : List Row := (splitRow 14 :: cx88)
private def cx85 : List Row := (splitRow 30 :: cx101)
private def cx84 : List Row := ((splitRow 33).flip :: cx85)
private def cx83 : List Row := ((splitRow 35).flip :: cx84)
private def cx82 : List Row := ((splitRow 31).flip :: cx83)
private def cx81 : List Row := (splitRow 31 :: cx83)
private def cx80 : List Row := (splitRow 35 :: cx84)
private def cx79 : List Row := ((splitRow 34).flip :: cx80)
private def cx78 : List Row := ((splitRow 14).flip :: cx79)
private def cx77 : List Row := (splitRow 14 :: cx79)
private def cx76 : List Row := (splitRow 34 :: cx80)
private def cx75 : List Row := (splitRow 33 :: cx85)
private def cx74 : List Row := ((splitRow 6).flip :: cx75)
private def cx73 : List Row := ((splitRow 25).flip :: cx74)
private def cx72 : List Row := ((splitRow 21).flip :: cx73)
private def cx71 : List Row := (splitRow 21 :: cx73)
private def cx70 : List Row := ((splitRow 12).flip :: cx71)
private def cx69 : List Row := (splitRow 12 :: cx71)
private def cx68 : List Row := (splitRow 25 :: cx74)
private def cx67 : List Row := ((splitRow 14).flip :: cx68)
private def cx66 : List Row := ((splitRow 13).flip :: cx67)
private def cx65 : List Row := (splitRow 13 :: cx67)
private def cx64 : List Row := (splitRow 14 :: cx68)
private def cx63 : List Row := (splitRow 6 :: cx75)
private def cx62 : List Row := ((splitRow 35).flip :: cx63)
private def cx61 : List Row := (splitRow 35 :: cx63)
private def cx60 : List Row := ((splitRow 14).flip :: cx61)
private def cx59 : List Row := (splitRow 14 :: cx61)
private def cx58 : List Row := (splitRow 19 :: cx102)
private def cx57 : List Row := ((splitRow 35).flip :: cx58)
private def cx56 : List Row := ((splitRow 33).flip :: cx57)
private def cx55 : List Row := ((splitRow 31).flip :: cx56)
private def cx54 : List Row := ((splitRow 15).flip :: cx55)
private def cx53 : List Row := ((splitRow 34).flip :: cx54)
private def cx52 : List Row := ((splitRow 32).flip :: cx53)
private def cx51 : List Row := ((splitRow 14).flip :: cx52)
private def cx50 : List Row := (splitRow 14 :: cx52)
private def cx49 : List Row := (splitRow 32 :: cx53)
private def cx48 : List Row := (splitRow 34 :: cx54)
private def cx47 : List Row := ((splitRow 11).flip :: cx48)
private def cx46 : List Row := ((splitRow 28).flip :: cx47)
private def cx45 : List Row := (splitRow 28 :: cx47)
private def cx44 : List Row := (splitRow 11 :: cx48)
private def cx43 : List Row := (splitRow 15 :: cx55)
private def cx42 : List Row := ((splitRow 30).flip :: cx43)
private def cx41 : List Row := ((splitRow 29).flip :: cx42)
private def cx40 : List Row := (splitRow 29 :: cx42)
private def cx39 : List Row := (splitRow 30 :: cx43)
private def cx38 : List Row := ((splitRow 28).flip :: cx39)
private def cx37 : List Row := ((splitRow 23).flip :: cx38)
private def cx36 : List Row := (splitRow 23 :: cx38)
private def cx35 : List Row := (splitRow 28 :: cx39)
private def cx34 : List Row := ((splitRow 29).flip :: cx35)
private def cx33 : List Row := ((splitRow 25).flip :: cx34)
private def cx32 : List Row := ((splitRow 27).flip :: cx33)
private def cx31 : List Row := (splitRow 27 :: cx33)
private def cx30 : List Row := ((splitRow 24).flip :: cx31)
private def cx29 : List Row := (splitRow 24 :: cx31)
private def cx28 : List Row := ((splitRow 23).flip :: cx29)
private def cx27 : List Row := (splitRow 23 :: cx29)
private def cx26 : List Row := (splitRow 25 :: cx34)
private def cx25 : List Row := (splitRow 29 :: cx35)
private def cx24 : List Row := ((splitRow 34).flip :: cx25)
private def cx23 : List Row := (splitRow 34 :: cx25)
private def cx22 : List Row := (splitRow 31 :: cx56)
private def cx21 : List Row := ((splitRow 29).flip :: cx22)
private def cx20 : List Row := (splitRow 29 :: cx22)
private def cx19 : List Row := (splitRow 33 :: cx57)
private def cx18 : List Row := ((splitRow 31).flip :: cx19)
private def cx17 : List Row := ((splitRow 15).flip :: cx18)
private def cx16 : List Row := (splitRow 15 :: cx18)
private def cx15 : List Row := ((splitRow 29).flip :: cx16)
private def cx14 : List Row := (splitRow 29 :: cx16)
private def cx13 : List Row := (splitRow 31 :: cx19)
private def cx12 : List Row := ((splitRow 21).flip :: cx13)
private def cx11 : List Row := (splitRow 21 :: cx13)
private def cx10 : List Row := (splitRow 35 :: cx58)
private def cx9 : List Row := ((splitRow 12).flip :: cx10)
private def cx8 : List Row := ((splitRow 11).flip :: cx9)
private def cx7 : List Row := (splitRow 11 :: cx9)
private def cx6 : List Row := (splitRow 12 :: cx10)
private def cx5 : List Row := ((splitRow 30).flip :: cx6)
private def cx4 : List Row := ((splitRow 33).flip :: cx5)
private def cx3 : List Row := (splitRow 33 :: cx5)
private def cx2 : List Row := ((splitRow 29).flip :: cx3)
private def cx1 : List Row := (splitRow 29 :: cx3)
private def cx0 : List Row := (splitRow 30 :: cx6)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := by decide +kernel
private theorem v3 : check cx3 t3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v0,v5⟩
private theorem v7 : check cx7 t7 = true := by decide +kernel
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 t10 = true := Bool.and_eq_true_iff.mpr ⟨v6,v9⟩
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v11,v12⟩
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v16,v17⟩
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v13,v18⟩
private theorem v20 : check cx20 t20 = true := by decide +kernel
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := Bool.and_eq_true_iff.mpr ⟨v20,v21⟩
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := by decide +kernel
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v23,v24⟩
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v27,v28⟩
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := Bool.and_eq_true_iff.mpr ⟨v29,v30⟩
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v31,v32⟩
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v26,v33⟩
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v25,v34⟩
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := Bool.and_eq_true_iff.mpr ⟨v36,v37⟩
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v35,v38⟩
private theorem v40 : check cx40 t40 = true := by decide +kernel
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v40,v41⟩
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v39,v42⟩
private theorem v44 : check cx44 t44 = true := by decide +kernel
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v45,v46⟩
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v44,v47⟩
private theorem v49 : check cx49 t49 = true := by decide +kernel
private theorem v50 : check cx50 t50 = true := by decide +kernel
private theorem v51 : check cx51 t51 = true := by decide +kernel
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v50,v51⟩
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v49,v52⟩
private theorem v54 : check cx54 t54 = true := Bool.and_eq_true_iff.mpr ⟨v48,v53⟩
private theorem v55 : check cx55 t55 = true := Bool.and_eq_true_iff.mpr ⟨v43,v54⟩
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v22,v55⟩
private theorem v57 : check cx57 t57 = true := Bool.and_eq_true_iff.mpr ⟨v19,v56⟩
private theorem v58 : check cx58 t58 = true := Bool.and_eq_true_iff.mpr ⟨v10,v57⟩
private theorem v59 : check cx59 t59 = true := by decide +kernel
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := Bool.and_eq_true_iff.mpr ⟨v59,v60⟩
private theorem v62 : check cx62 t62 = true := by decide +kernel
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v61,v62⟩
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := by decide +kernel
private theorem v67 : check cx67 t67 = true := Bool.and_eq_true_iff.mpr ⟨v65,v66⟩
private theorem v68 : check cx68 t68 = true := Bool.and_eq_true_iff.mpr ⟨v64,v67⟩
private theorem v69 : check cx69 t69 = true := by decide +kernel
private theorem v70 : check cx70 t70 = true := by decide +kernel
private theorem v71 : check cx71 t71 = true := Bool.and_eq_true_iff.mpr ⟨v69,v70⟩
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v71,v72⟩
private theorem v74 : check cx74 t74 = true := Bool.and_eq_true_iff.mpr ⟨v68,v73⟩
private theorem v75 : check cx75 t75 = true := Bool.and_eq_true_iff.mpr ⟨v63,v74⟩
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := by decide +kernel
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := Bool.and_eq_true_iff.mpr ⟨v77,v78⟩
private theorem v80 : check cx80 t80 = true := Bool.and_eq_true_iff.mpr ⟨v76,v79⟩
private theorem v81 : check cx81 t81 = true := by decide +kernel
private theorem v82 : check cx82 t82 = true := by decide +kernel
private theorem v83 : check cx83 t83 = true := Bool.and_eq_true_iff.mpr ⟨v81,v82⟩
private theorem v84 : check cx84 t84 = true := Bool.and_eq_true_iff.mpr ⟨v80,v83⟩
private theorem v85 : check cx85 t85 = true := Bool.and_eq_true_iff.mpr ⟨v75,v84⟩
private theorem v86 : check cx86 t86 = true := by decide +kernel
private theorem v87 : check cx87 t87 = true := by decide +kernel
private theorem v88 : check cx88 t88 = true := Bool.and_eq_true_iff.mpr ⟨v86,v87⟩
private theorem v89 : check cx89 t89 = true := by decide +kernel
private theorem v90 : check cx90 t90 = true := by decide +kernel
private theorem v91 : check cx91 t91 = true := by decide +kernel
private theorem v92 : check cx92 t92 = true := Bool.and_eq_true_iff.mpr ⟨v90,v91⟩
private theorem v93 : check cx93 t93 = true := Bool.and_eq_true_iff.mpr ⟨v89,v92⟩
private theorem v94 : check cx94 t94 = true := Bool.and_eq_true_iff.mpr ⟨v88,v93⟩
private theorem v95 : check cx95 t95 = true := by decide +kernel
private theorem v96 : check cx96 t96 = true := by decide +kernel
private theorem v97 : check cx97 t97 = true := by decide +kernel
private theorem v98 : check cx98 t98 = true := Bool.and_eq_true_iff.mpr ⟨v96,v97⟩
private theorem v99 : check cx99 t99 = true := Bool.and_eq_true_iff.mpr ⟨v95,v98⟩
private theorem v100 : check cx100 t100 = true := Bool.and_eq_true_iff.mpr ⟨v94,v99⟩
private theorem v101 : check cx101 t101 = true := Bool.and_eq_true_iff.mpr ⟨v85,v100⟩
private theorem v102 : check cx102 t102 = true := Bool.and_eq_true_iff.mpr ⟨v58,v101⟩
theorem reject (x : List Int) (h : Holds (stage .c15).model.input x) : False := sound t102 v102 h
end Case15

end FleetHelpers.ElevenBroadCases
