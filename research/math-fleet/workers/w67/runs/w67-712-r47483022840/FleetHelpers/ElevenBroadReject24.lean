import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case24
private def t0 := Certificate.leaf (weights 37 3039900141395763525890685091246804441673992450092006118025280502261293827363774916227208017609471521405076624595986439641815595479004817189407781690747273763195457454288968783136890884285788785247569728061797926716639640928491568083107317800446545653535923134038016)
private def t1 := Certificate.leaf (weights 30 2738558335888106982392062778939059089188828676293718254665196693373137282077967510342932957547807591195987948626869558987137835081810765431480474162009039437246572343910336149833241959376961977606267349298510307328)
private def t2 := Certificate.split 14 t0 t1
private def t3 := Certificate.leaf (weights 27 579842667229247611541677547461503587931064051225000399382017654702870210240279788014735902529819495636716756969196083848459789009418765536013851930015412811504655015995465579471312938933952512)
private def t4 := Certificate.split 25 t2 t3
private def t5 := Certificate.leaf (weights 28 9726977690367340202844266128398528810247818002976882165324623007343048275219481169835189419881008813439311043915485607663898551415624735231819145977604832411698144032745132805551756278322042800971776)
private def t6 := Certificate.split 16 t4 t5
private def t7 := Certificate.leaf (weights 28 19293941454900155427232775721672041790144971093166559758360796376111111177875075895667374289441163041725919205577237807839222464825234653517766000063411173938802072510175987935397517156331232407076864)
private def t8 := Certificate.split 35 t6 t7
private def t9 := Certificate.leaf (weights 32 3803005163645444460575580953788649845720098227964313892914505339871659335042090960237311727722928037278437757534911095094783841534608824947452237803278122158824257856559754348348277041772754459349793978003201619443391348294615040)
private def t10 := Certificate.leaf (weights 26 34561317218632272023083451960819398740263735110004622086825724059208854528157937522268653175897598139170203881574792691917155230676314700127094514316582643795930190438614198887370465280)
private def t11 := Certificate.split 25 t9 t10
private def t12 := Certificate.leaf (weights 29 163191610512027855739777183434981209015215283705822113812887016104963848538716080575121060554181899009898484798170172051965133948254781055623944233678315306493522438830366345116713981360442387038077976584192)
private def t13 := Certificate.split 28 t11 t12
private def t14 := Certificate.leaf (weights 37 5055060961713506589130942661746703097998637060943507094894110863064029018579484750156679078809632432757694600608199798959835574004872973615743822865061245137757436293520632925930091127318776287960700936446975426345705095845863713535588649774950025483102382121361408)
private def t15 := Certificate.leaf (weights 35 19749989710794509195498731799122099590909602277363262068960634600832976934334789289678574056103567510038801090551790707593147981490796506432236607878619029079297407814630887870069748381866673444880875797377563418879274815637782156718036112463099899904)
private def t16 := Certificate.leaf (weights 31 91135127761174437372183990092997924105866837468505041345981398995644582093182854014186906475414051940359748540568684327550608897860881936980040138126220523065892072453446977318581118855027393616046025906431187518343888896)
private def t17 := Certificate.split 25 t15 t16
private def t18 := Certificate.leaf (weights 35 21539484530743973270380632975344970028066055233395818132432634244511484197203573496579869020132996562521403295753031797756300310655872411372141851335110050812490674279401002779242227635328642826273810737972286056460740807215111553867838008845098074112)
private def t19 := Certificate.split 18 t17 t18
private def t20 := Certificate.split 19 t14 t19
private def t21 := Certificate.leaf (weights 30 10817798883976519120953807959297718938255531811640767572375885636385302292110968763140250663467423655134703649643360207790594099882307048743640053063365587182280764872470805100000147546416847526625032734427081359360)
private def t22 := Certificate.leaf (weights 29 163211206055782633584299760295531918715276244409605858017119403285750454492347238125013423137012493198204565696848859631907033664072408373022967526265996297770624146617981246017650540693740501383132966035456)
private def t23 := Certificate.split 30 t21 t22
private def t24 := Certificate.split 31 t20 t23
private def t25 := Certificate.split 20 t13 t24
private def t26 := Certificate.split 32 t8 t25
private def t27 := Certificate.leaf (weights 34 110334807830320105254242123543456612420299832097272056536693798168780672333081996825549960889712741980856191323954970020671263152876408261083457351593800512020621762243256117412504266596404740974947977713381521134649853832938537730730220339200)
private def t28 := Certificate.leaf (weights 30 2739215933178295758543895149390793540720104719876531189045579103211856276328412442411141356706058266086530213662508533276763282632367525140499544835560508285092117698191908285377939241006907000260058511674762600448)
private def t29 := Certificate.split 20 t27 t28
private def t30 := Certificate.leaf (weights 36 91116623884783153766914600951650623064651609475196046320674762620866815514473682913494976215954658010830030240930185448744902374019163219046305131372657186967177013242831344859535721765625286341290059116788108758034287713499810275217793000569703884828745728)
private def t31 := Certificate.leaf (weights 32 771020740996818642209592121534469685586535640253386918699569510468159438810305505190510869989896207503146645370209648380892819201081007876453848679394873091856733969322788711415933115477474781289899123637085147196600367615844352)
private def t32 := Certificate.split 20 t30 t31
private def t33 := Certificate.split 29 t29 t32
private def t34 := Certificate.leaf (weights 27 579912284618782845165063733791149412985387739727124708577573033834207163923966234183188182202971930140477364857805415144091210839887796702269265121041964566850804245127889773081475132596166656)
private def t35 := Certificate.split 14 t33 t34
private def t36 := Certificate.leaf (weights 29 163211201272884600723017036421600588782751349088622530993422205924428572761956080467683664029925075409257333357565364942203868965133420955512706691807996643897825226543329975765855400325909806896628392534016)
private def t37 := Certificate.split 23 t35 t36
private def t38 := Certificate.leaf (weights 22 221700212174838849280417025419401754514548696699020142344939735647703737164753319480148856837379423957225160941892113701584017315051450946030680116694097920)
private def t39 := Certificate.leaf (weights 29 163211206056950334065280306163692353441748738341341533282240131629959172000727575828528603800007942150900005264448452256965490295745121270074723510237451038009110029254425134343883030302684236612820497604608)
private def t40 := Certificate.split 14 t38 t39
private def t41 := Certificate.split 35 t37 t40
private def t42 := Certificate.leaf (weights 28 14512211978603973993185844594780315607248050036280085566950457563663268707915864005719267553478809980882920084247962359928600571532866794850593506516300281198405519302112335949082621801889567822852096)
private def t43 := Certificate.leaf (weights 31 68531983440058783820705822094056146876607423572242582539785803944159350627767770345252010400828421574214382260021835061432723493536463891902343889132462314460354143782646132102020860195640149138657774549105092096335818752)
private def t44 := Certificate.split 24 t42 t43
private def t45 := Certificate.leaf (weights 28 19295110011952628843828570264762707028298425296693485152865230404639417768867278805094025395860431110915278596793900148787978998514066509309234400132754854442162423143706730277670482751494529122058240)
private def t46 := Certificate.split 32 t44 t45
private def t47 := Certificate.split 25 t41 t46
private def t48 := Certificate.leaf (weights 32 3044754614343534937014163475153604056616693532287251824880752931501152366350858560208387009392787668812274809883651599859239042019741085073763760451455619803740912911416631008996484373564825137030575861231856779839473326454030336)
private def t49 := Certificate.leaf (weights 26 34561317218632332259058227817053237421090446716871843232420441833346670663290637626304701184247033375664823338749184589448272453329949536038167493978198599272488010234225597817888456704)
private def t50 := Certificate.leaf (weights 27 579912301611050113787375820691723486973336649239543717963136029662638391906850290495987409431741256703381212785542457428074325982671588495231251957169466346411212506628575200504545380428423168)
private def t51 := Certificate.leaf (weights 30 5431748158251200727906973465800963619884281231938855466258184975838687970019872296893342107182071054488193152755292625425458730067293561463650360556209534899742713922568697364636114761426270024970511496609265631232)
private def t52 := Certificate.split 30 t50 t51
private def t53 := Certificate.split 20 t49 t52
private def t54 := Certificate.leaf (weights 24 122815944939006227331326364482461285713123381335934998737883172159548026488887530615335991213978416230121515904468172082791240608081602854777318192618434877089743881904128)
private def t55 := Certificate.leaf (weights 34 1283879345598046035705382166752537672272250872892893644943117132834769981680291229404500781147591904897970534396508190410522465359955208406816512059530271687006940072464626468196646492092434342136463372856344325971234210509098224219220380532736)
private def t56 := Certificate.split 25 t54 t55
private def t57 := Certificate.leaf (weights 30 13511645501035946319789211146818375627819246477911286811621747340189680028876296588666204273538767694633750676061116609631610269484898745341441550850336956283893478750667138620666004738479984339391569939308746940416)
private def t58 := Certificate.leaf (weights 34 323685222749544487279350432236833626832149142501633863342581673503551019255020769101883890577725430196221833880224736326510874706140733184017965242025890271561709803535554023663600067205198546660994134462739314925758332545168317644142802907136)
private def t59 := Certificate.split 35 t57 t58
private def t60 := Certificate.split 28 t56 t59
private def t61 := Certificate.leaf (weights 30 5431419158947836377102288303951146594544386572864474952157047650172765735368572354964619484560317950768962615531915780867206738005672744231860900593263389992381458400830523036614149278775654267409771961424025763840)
private def t62 := Certificate.split 27 t60 t61
private def t63 := Certificate.split 31 t53 t62
private def t64 := Certificate.split 32 t48 t63
private def t65 := Certificate.split 34 t47 t64
private def t66 := Certificate.split 33 t26 t65
private def t67 := Certificate.leaf (weights 35 14378884134358503183991134769748493665550539615334181460114752146129126425119199420766562260455459342544690098848025595255987272075595653720070173696825857568653892247800739286804659828466880216306559394746257900645729887639975370935317611864509153280)
private def t68 := Certificate.leaf (weights 29 323718218846160369962006205401843357203338375756198817628412687553408007055659481587919345564445452945796493450488748422741996452665138643908218792625716638997763191611557351190735625193101173246114993815552)
private def t69 := Certificate.split 32 t67 t68
private def t70 := Certificate.leaf (weights 34 643671781084993695672088040836793713026326852099602802257534757785414046671527041126951735746892814625181587885920606349339310052871676695704832575710985311987915136283446904263814065978410898384067896750484516962954238592399551529577602912256)
private def t71 := Certificate.leaf (weights 30 10817469805154490433850683194251087471127115532681117875625421064326014117736124839952818126644409473370256457264892947574331753392894850958443856572672815391234803587347621670596285544603061242235426870310121537536)
private def t72 := Certificate.split 12 t70 t71
private def t73 := Certificate.split 14 t69 t72
private def t74 := Certificate.leaf (weights 37 9085628398479302966582325063566339518663382437842931351819810625999828217094501330771304066592183321641504880485990623405163427270075400134511317567749004245680247289432277978953298179470258044777859942106256643641648881996030897310231263826143774281898653680451584)
private def t75 := Certificate.leaf (weights 37 48383661875415471223992408123616532693792315686609695549863411011124952422490698311657218155091946730732595042469424248551604302976808242129893565865547070508180199509468418473327338402645874183097723637406716717837932923146440815540963279694298075604306291266551808)
private def t76 := Certificate.split 23 t74 t75
private def t77 := Certificate.leaf (weights 22 436225151815628475821095113051003250931840088254294390557805666762245572466629405418857089028057112404282518468625980838924815860439566584824952011062525952)
private def t78 := Certificate.leaf (weights 35 7220031718026679472695950665070600001333825574499824902835020114196577603876996513231665614972818643210355666566629910953017605928031423659722670430566309883436118347663902738377778957798077042250313603600748346779138850010492081891640109753780162560)
private def t79 := Certificate.leaf (weights 32 1528901163755306640347960765375015363462578388665206118585725009869003080877720604950905501014974611238597546179135138806852436097678475159303963128809838765214811864716554542689840639947172721820918326818527160268897305462063104)
private def t80 := Certificate.split 32 t78 t79
private def t81 := Certificate.split 33 t77 t80
private def t82 := Certificate.split 15 t76 t81
private def t83 := Certificate.leaf (weights 27 579773049984943400408372944676983656761075000096465921442505029590519935303526589956129090071738673883126242050231801286856122435400186720363696267042875747300001000684483538582075420325203968)
private def t84 := Certificate.leaf (weights 35 21538610327327690179708762538615690223956508670348317643589181474632647782112810875988146644869472428970510102598336443658513010969744973853272863223967656099879576784962297215349933620996783807892532392799646426607064273824266675498618235975425376256)
private def t85 := Certificate.split 20 t83 t84
private def t86 := Certificate.split 30 t82 t85
private def t87 := Certificate.split 34 t73 t86
private def t88 := Certificate.leaf (weights 29 163230796804959244737697968429015118211694409345000663284997084233438369782672100926961580358447994517672564717154060655979701054821107101446266351648042041200869692374261088325563458560096795277665476026368)
private def t89 := Certificate.leaf (weights 30 2738558416053428693923081283708381616030895811510960114755129807725055593113209428209595975103453686966148170402584857401117210415567998564502764348786223033466333137743032601266775974136053867259543264475914182656)
private def t90 := Certificate.split 20 t88 t89
private def t91 := Certificate.leaf (weights 26 34561316205072286697845224403527052063247522423343613363805887318591577946019111372867379551058601279452280592486755088318404198255818915213216535670828770422731313625415823587283050496)
private def t92 := Certificate.split 22 t90 t91
private def t93 := Certificate.leaf (weights 36 151154767417311458353993724150746999960053681116313635936462900862004462267733543727107982509303919821147598878384015980706541092532604976094262722336703760454406011805542020134018348380994053828371062183803061736457179609667231238562028313277741838855340032)
private def t94 := Certificate.leaf (weights 28 9729313660102814459293146758710248193568594240934249946752401580007676846399971018991938459692558218251142188404833732247684570573261674225537634885018564821420676590559680045701491757765134668283904)
private def t95 := Certificate.leaf (weights 33 51087163386762937462167627218545654974022077929663718532303270606733634164072738640534841188229580258901205131230995666558801154135668065860549768732532621913981588946097134361981031130003580475553375478050705180916373054301099385716736)
private def t96 := Certificate.split 14 t94 t95
private def t97 := Certificate.split 31 t93 t96
private def t98 := Certificate.split 29 t92 t97
private def t99 := Certificate.leaf (weights 35 10798583401695785096869515643709765213232751796490073006425144390983261567699514213450892306584322420297341844607727784715390377813074048892378551318839154832406210072844869042059730798455905960035852841109370287287667781690744547332626439808242180096)
private def t100 := Certificate.split 34 t98 t99
private def t101 := Certificate.leaf (weights 27 1150008526848542037195125857322814947961299501965471155443056611288913331533036517267543153059315878599364591326939714872125112434677812184736479551475536730995404372648023641755602494821531648)
private def t102 := Certificate.leaf (weights 30 5431090480619311298937030876496405353178385692026446107573924212741097465852488577772187125757054842254377518956237729913422614466621484226687003288255621476494753317133076472409397869149658940095409418063866519552)
private def t103 := Certificate.leaf (weights 31 181492548522676953333806704568104819954028569412148035055105501269818128132264881425804793948313864228448114917820408478517432973328750208651279752838110898094914374311002868311118644007046688098742531961466537980983279616)
private def t104 := Certificate.leaf (weights 29 163230801596033173065461358957068327005838850559970642648951780280364211942949355246931538696455769171115327612968236686181156637197424115632355806398092491998454433745140026494076686638723996778173122494464)
private def t105 := Certificate.leaf (weights 31 68537499093965758658120572218848389965293696987327611038734866422995902503203421648093583407588372390627665869644302369111388513905398315870935069106668549921477083711508996705912158222614191342676778780221439419558670336)
private def t106 := Certificate.split 12 t104 t105
private def t107 := Certificate.split 31 t103 t106
private def t108 := Certificate.split 29 t102 t107
private def t109 := Certificate.split 14 t101 t108
private def t110 := Certificate.split 33 t100 t109
private def t111 := Certificate.split 35 t87 t110
private def t112 := Certificate.split 7 t66 t111
private def cx112 : List Row := (stage .c24).model.input
private def cx111 : List Row := ((splitRow 7).flip :: cx112)
private def cx110 : List Row := ((splitRow 35).flip :: cx111)
private def cx109 : List Row := ((splitRow 33).flip :: cx110)
private def cx108 : List Row := ((splitRow 14).flip :: cx109)
private def cx107 : List Row := ((splitRow 29).flip :: cx108)
private def cx106 : List Row := ((splitRow 31).flip :: cx107)
private def cx105 : List Row := ((splitRow 12).flip :: cx106)
private def cx104 : List Row := (splitRow 12 :: cx106)
private def cx103 : List Row := (splitRow 31 :: cx107)
private def cx102 : List Row := (splitRow 29 :: cx108)
private def cx101 : List Row := (splitRow 14 :: cx109)
private def cx100 : List Row := (splitRow 33 :: cx110)
private def cx99 : List Row := ((splitRow 34).flip :: cx100)
private def cx98 : List Row := (splitRow 34 :: cx100)
private def cx97 : List Row := ((splitRow 29).flip :: cx98)
private def cx96 : List Row := ((splitRow 31).flip :: cx97)
private def cx95 : List Row := ((splitRow 14).flip :: cx96)
private def cx94 : List Row := (splitRow 14 :: cx96)
private def cx93 : List Row := (splitRow 31 :: cx97)
private def cx92 : List Row := (splitRow 29 :: cx98)
private def cx91 : List Row := ((splitRow 22).flip :: cx92)
private def cx90 : List Row := (splitRow 22 :: cx92)
private def cx89 : List Row := ((splitRow 20).flip :: cx90)
private def cx88 : List Row := (splitRow 20 :: cx90)
private def cx87 : List Row := (splitRow 35 :: cx111)
private def cx86 : List Row := ((splitRow 34).flip :: cx87)
private def cx85 : List Row := ((splitRow 30).flip :: cx86)
private def cx84 : List Row := ((splitRow 20).flip :: cx85)
private def cx83 : List Row := (splitRow 20 :: cx85)
private def cx82 : List Row := (splitRow 30 :: cx86)
private def cx81 : List Row := ((splitRow 15).flip :: cx82)
private def cx80 : List Row := ((splitRow 33).flip :: cx81)
private def cx79 : List Row := ((splitRow 32).flip :: cx80)
private def cx78 : List Row := (splitRow 32 :: cx80)
private def cx77 : List Row := (splitRow 33 :: cx81)
private def cx76 : List Row := (splitRow 15 :: cx82)
private def cx75 : List Row := ((splitRow 23).flip :: cx76)
private def cx74 : List Row := (splitRow 23 :: cx76)
private def cx73 : List Row := (splitRow 34 :: cx87)
private def cx72 : List Row := ((splitRow 14).flip :: cx73)
private def cx71 : List Row := ((splitRow 12).flip :: cx72)
private def cx70 : List Row := (splitRow 12 :: cx72)
private def cx69 : List Row := (splitRow 14 :: cx73)
private def cx68 : List Row := ((splitRow 32).flip :: cx69)
private def cx67 : List Row := (splitRow 32 :: cx69)
private def cx66 : List Row := (splitRow 7 :: cx112)
private def cx65 : List Row := ((splitRow 33).flip :: cx66)
private def cx64 : List Row := ((splitRow 34).flip :: cx65)
private def cx63 : List Row := ((splitRow 32).flip :: cx64)
private def cx62 : List Row := ((splitRow 31).flip :: cx63)
private def cx61 : List Row := ((splitRow 27).flip :: cx62)
private def cx60 : List Row := (splitRow 27 :: cx62)
private def cx59 : List Row := ((splitRow 28).flip :: cx60)
private def cx58 : List Row := ((splitRow 35).flip :: cx59)
private def cx57 : List Row := (splitRow 35 :: cx59)
private def cx56 : List Row := (splitRow 28 :: cx60)
private def cx55 : List Row := ((splitRow 25).flip :: cx56)
private def cx54 : List Row := (splitRow 25 :: cx56)
private def cx53 : List Row := (splitRow 31 :: cx63)
private def cx52 : List Row := ((splitRow 20).flip :: cx53)
private def cx51 : List Row := ((splitRow 30).flip :: cx52)
private def cx50 : List Row := (splitRow 30 :: cx52)
private def cx49 : List Row := (splitRow 20 :: cx53)
private def cx48 : List Row := (splitRow 32 :: cx64)
private def cx47 : List Row := (splitRow 34 :: cx65)
private def cx46 : List Row := ((splitRow 25).flip :: cx47)
private def cx45 : List Row := ((splitRow 32).flip :: cx46)
private def cx44 : List Row := (splitRow 32 :: cx46)
private def cx43 : List Row := ((splitRow 24).flip :: cx44)
private def cx42 : List Row := (splitRow 24 :: cx44)
private def cx41 : List Row := (splitRow 25 :: cx47)
private def cx40 : List Row := ((splitRow 35).flip :: cx41)
private def cx39 : List Row := ((splitRow 14).flip :: cx40)
private def cx38 : List Row := (splitRow 14 :: cx40)
private def cx37 : List Row := (splitRow 35 :: cx41)
private def cx36 : List Row := ((splitRow 23).flip :: cx37)
private def cx35 : List Row := (splitRow 23 :: cx37)
private def cx34 : List Row := ((splitRow 14).flip :: cx35)
private def cx33 : List Row := (splitRow 14 :: cx35)
private def cx32 : List Row := ((splitRow 29).flip :: cx33)
private def cx31 : List Row := ((splitRow 20).flip :: cx32)
private def cx30 : List Row := (splitRow 20 :: cx32)
private def cx29 : List Row := (splitRow 29 :: cx33)
private def cx28 : List Row := ((splitRow 20).flip :: cx29)
private def cx27 : List Row := (splitRow 20 :: cx29)
private def cx26 : List Row := (splitRow 33 :: cx66)
private def cx25 : List Row := ((splitRow 32).flip :: cx26)
private def cx24 : List Row := ((splitRow 20).flip :: cx25)
private def cx23 : List Row := ((splitRow 31).flip :: cx24)
private def cx22 : List Row := ((splitRow 30).flip :: cx23)
private def cx21 : List Row := (splitRow 30 :: cx23)
private def cx20 : List Row := (splitRow 31 :: cx24)
private def cx19 : List Row := ((splitRow 19).flip :: cx20)
private def cx18 : List Row := ((splitRow 18).flip :: cx19)
private def cx17 : List Row := (splitRow 18 :: cx19)
private def cx16 : List Row := ((splitRow 25).flip :: cx17)
private def cx15 : List Row := (splitRow 25 :: cx17)
private def cx14 : List Row := (splitRow 19 :: cx20)
private def cx13 : List Row := (splitRow 20 :: cx25)
private def cx12 : List Row := ((splitRow 28).flip :: cx13)
private def cx11 : List Row := (splitRow 28 :: cx13)
private def cx10 : List Row := ((splitRow 25).flip :: cx11)
private def cx9 : List Row := (splitRow 25 :: cx11)
private def cx8 : List Row := (splitRow 32 :: cx26)
private def cx7 : List Row := ((splitRow 35).flip :: cx8)
private def cx6 : List Row := (splitRow 35 :: cx8)
private def cx5 : List Row := ((splitRow 16).flip :: cx6)
private def cx4 : List Row := (splitRow 16 :: cx6)
private def cx3 : List Row := ((splitRow 25).flip :: cx4)
private def cx2 : List Row := (splitRow 25 :: cx4)
private def cx1 : List Row := ((splitRow 14).flip :: cx2)
private def cx0 : List Row := (splitRow 14 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := Bool.and_eq_true_iff.mpr ⟨v2,v3⟩
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 t7 = true := by decide +kernel
private theorem v8 : check cx8 t8 = true := Bool.and_eq_true_iff.mpr ⟨v6,v7⟩
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v9,v10⟩
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v11,v12⟩
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := by decide +kernel
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v15,v16⟩
private theorem v18 : check cx18 t18 = true := by decide +kernel
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v17,v18⟩
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v14,v19⟩
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := Bool.and_eq_true_iff.mpr ⟨v21,v22⟩
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v20,v23⟩
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v13,v24⟩
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v8,v25⟩
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v27,v28⟩
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := Bool.and_eq_true_iff.mpr ⟨v30,v31⟩
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v29,v32⟩
private theorem v34 : check cx34 t34 = true := by decide +kernel
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v33,v34⟩
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v35,v36⟩
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v38,v39⟩
private theorem v41 : check cx41 t41 = true := Bool.and_eq_true_iff.mpr ⟨v37,v40⟩
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := by decide +kernel
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v42,v43⟩
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := Bool.and_eq_true_iff.mpr ⟨v44,v45⟩
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v41,v46⟩
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := by decide +kernel
private theorem v50 : check cx50 t50 = true := by decide +kernel
private theorem v51 : check cx51 t51 = true := by decide +kernel
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v50,v51⟩
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v49,v52⟩
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v54,v55⟩
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v57,v58⟩
private theorem v60 : check cx60 t60 = true := Bool.and_eq_true_iff.mpr ⟨v56,v59⟩
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := Bool.and_eq_true_iff.mpr ⟨v60,v61⟩
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v53,v62⟩
private theorem v64 : check cx64 t64 = true := Bool.and_eq_true_iff.mpr ⟨v48,v63⟩
private theorem v65 : check cx65 t65 = true := Bool.and_eq_true_iff.mpr ⟨v47,v64⟩
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v26,v65⟩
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
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := by decide +kernel
private theorem v80 : check cx80 t80 = true := Bool.and_eq_true_iff.mpr ⟨v78,v79⟩
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v77,v80⟩
private theorem v82 : check cx82 t82 = true := Bool.and_eq_true_iff.mpr ⟨v76,v81⟩
private theorem v83 : check cx83 t83 = true := by decide +kernel
private theorem v84 : check cx84 t84 = true := by decide +kernel
private theorem v85 : check cx85 t85 = true := Bool.and_eq_true_iff.mpr ⟨v83,v84⟩
private theorem v86 : check cx86 t86 = true := Bool.and_eq_true_iff.mpr ⟨v82,v85⟩
private theorem v87 : check cx87 t87 = true := Bool.and_eq_true_iff.mpr ⟨v73,v86⟩
private theorem v88 : check cx88 t88 = true := by decide +kernel
private theorem v89 : check cx89 t89 = true := by decide +kernel
private theorem v90 : check cx90 t90 = true := Bool.and_eq_true_iff.mpr ⟨v88,v89⟩
private theorem v91 : check cx91 t91 = true := by decide +kernel
private theorem v92 : check cx92 t92 = true := Bool.and_eq_true_iff.mpr ⟨v90,v91⟩
private theorem v93 : check cx93 t93 = true := by decide +kernel
private theorem v94 : check cx94 t94 = true := by decide +kernel
private theorem v95 : check cx95 t95 = true := by decide +kernel
private theorem v96 : check cx96 t96 = true := Bool.and_eq_true_iff.mpr ⟨v94,v95⟩
private theorem v97 : check cx97 t97 = true := Bool.and_eq_true_iff.mpr ⟨v93,v96⟩
private theorem v98 : check cx98 t98 = true := Bool.and_eq_true_iff.mpr ⟨v92,v97⟩
private theorem v99 : check cx99 t99 = true := by decide +kernel
private theorem v100 : check cx100 t100 = true := Bool.and_eq_true_iff.mpr ⟨v98,v99⟩
private theorem v101 : check cx101 t101 = true := by decide +kernel
private theorem v102 : check cx102 t102 = true := by decide +kernel
private theorem v103 : check cx103 t103 = true := by decide +kernel
private theorem v104 : check cx104 t104 = true := by decide +kernel
private theorem v105 : check cx105 t105 = true := by decide +kernel
private theorem v106 : check cx106 t106 = true := Bool.and_eq_true_iff.mpr ⟨v104,v105⟩
private theorem v107 : check cx107 t107 = true := Bool.and_eq_true_iff.mpr ⟨v103,v106⟩
private theorem v108 : check cx108 t108 = true := Bool.and_eq_true_iff.mpr ⟨v102,v107⟩
private theorem v109 : check cx109 t109 = true := Bool.and_eq_true_iff.mpr ⟨v101,v108⟩
private theorem v110 : check cx110 t110 = true := Bool.and_eq_true_iff.mpr ⟨v100,v109⟩
private theorem v111 : check cx111 t111 = true := Bool.and_eq_true_iff.mpr ⟨v87,v110⟩
private theorem v112 : check cx112 t112 = true := Bool.and_eq_true_iff.mpr ⟨v66,v111⟩
theorem reject (x : List Int) (h : Holds (stage .c24).model.input x) : False := sound t112 v112 h
end Case24

end FleetHelpers.ElevenBroadCases
