import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case8
private def t0 := Certificate.leaf (weights 25 2058283722961117921224075725108653842695563206150484597529975383117458780885622654625320314882903111950623026573130563947145061935601891353651720181927912257009274299639926894592)
private def t1 := Certificate.leaf (weights 28 4937072032547182310442234194994622315444916973642539837200393211112960389773557809946407549987267664531219018303955838570266778543958126040042469105422996490621584540349497540351738702515276236206080)
private def t2 := Certificate.leaf (weights 26 34536419113390313683084256100648006998450337833336363449146486066952450756311825508724047241218849857400083825546006027911228734420880636493917728748894904701100953806114008829079330816)
private def t3 := Certificate.split 29 t1 t2
private def t4 := Certificate.split 33 t0 t3
private def t5 := Certificate.leaf (weights 30 8121979073553640186181925956211019826337273350932921234012089576673652731998519587100547352498413355835506566645043626559371686324286008106611649373456538822253002735054371499352174810517681219238411297169113899008)
private def t6 := Certificate.split 35 t4 t5
private def t7 := Certificate.leaf (weights 26 51528685369936622720914047527254549660178005038152926545896462362789846232915711327600812850693957888306555361176872065977198627751323875834595946306908408458299458558715811931512381440)
private def t8 := Certificate.leaf (weights 31 181459451914264646059650162595585905124304671699044634518586124500289977101294308715189790973024742223344503257760327861255908536939281426870556884790875235554827181038897549338724147460519694176561789916435826244833009664)
private def t9 := Certificate.leaf (weights 36 151110772687165240946300484226767059006583486891534367791393773270760607781885532869089173665890419028973272779771630651464227061836732374089450123789960576205333937542985919159812149044149777155566668711896786570510059434854763116689745728607203402023194624)
private def t10 := Certificate.split 24 t8 t9
private def t11 := Certificate.split 14 t7 t10
private def t12 := Certificate.leaf (weights 36 541501649574505219411418239019366160424968139779468376997468281579050170594372704197908390991366194024819938200502819667287946837952120208540161465898419066642682648149239024346930183369235852743934767573516208284019287192388603814204614579304236816164544512)
private def t13 := Certificate.leaf (weights 30 5429775446761502207770058239292909247786465341462985224002257649292577578410356658207317832651613486807087770747884254302536606387428832763271150460970382870464195339547862839829078635315352812595844018094590681088)
private def t14 := Certificate.leaf (weights 27 579494597697083236273106419115699165379241171312893694206109963728463693185718818536190437420545002517388233325876753882600899629737756786604433775621312659670047150254176579279662912523739136)
private def t15 := Certificate.split 33 t13 t14
private def t16 := Certificate.split 14 t12 t15
private def t17 := Certificate.leaf (weights 29 323600645632688777558496464491144721019671638186857920424910640246649968088325836547329712729914591603882630611792876964026902315063172629868303443632510031322462316684621386527313660119155422574507976572928)
private def t18 := Certificate.split 30 t16 t17
private def t19 := Certificate.split 31 t11 t18
private def t20 := Certificate.split 32 t6 t19
private def t21 := Certificate.leaf (weights 30 5429446688071700085648058148928593795350956094100914967519782626258161550493615084016611544531269775324743671463118979228709750871389232846206788328132092222281321052841378140202303105401045652683082093139270336512)
private def t22 := Certificate.leaf (weights 29 323620241174107301141579183665182090584078439882317526462012920192982712608902430464153691470055590263319017755887646044972346643733237261502460186140070672663907787359764226365239906298212652193578209001472)
private def t23 := Certificate.split 12 t21 t22
private def t24 := Certificate.leaf (weights 19 46880301931577171564814954726910137168240026597410986508704771990670068437957725646316654518751967224684445412725990128517575400759296)
private def t25 := Certificate.leaf (weights 29 163093632850486648779656585771803956276517730464650114660073497518993090888115283833381010131546717337489462471197335230477938963461366456176585241973016125741028335551047224793570915688047188469052084330496)
private def t26 := Certificate.split 32 t24 t25
private def t27 := Certificate.split 35 t23 t26
private def t28 := Certificate.leaf (weights 33 25639837439680329797595816684212242156421373600964597055249567248448851679469718638949448748310559759082288124876265304095095450998611658044024510780462042786644991726752984447755413245528452053814422915237143852056729824568381330706432)
private def t29 := Certificate.leaf (weights 28 9722306036048981434111074027559649844476492357971886492736017290676492843271008489702878991386473521758940795599571408700521861240862989444104604469226141658692487162589001416221846844744337662697472)
private def t30 := Certificate.leaf (weights 28 9722306036397051045115234265398351870598210173813607520282022814458473825894348108638592154188618643552503191683710869208081481510518692301951012607309490725863901859348831647218165543470737160937472)
private def t31 := Certificate.split 6 t29 t30
private def t32 := Certificate.split 32 t28 t31
private def t33 := Certificate.leaf (weights 18 2794283743673520296954837556172233093748255625569688488824644481042379430358177482273541507095581756116244626098826395026202624)
private def t34 := Certificate.leaf (weights 28 9721137766098314562631161723709485340121595196912800719348541263291851212846873753804177609817277841690564134544541409206878443759984274352577838776762964147161903147076409064584599027071554961809408)
private def t35 := Certificate.split 12 t33 t34
private def t36 := Certificate.split 13 t32 t35
private def t37 := Certificate.split 14 t27 t36
private def t38 := Certificate.leaf (weights 31 136269710226521816551570519586649138975220027367977612830636367444093613257542862349894497539782077183195289682342945761337214197232308064319934357567558544136906472256365388861753858818046217918329089156484722396221161472)
private def t39 := Certificate.leaf (weights 32 1528160842770786919303361363078898710018243013725509138973722755606337031704167897355356980370085856339433384428474039145632509457446035353676557715115095242319202724251476914088634607798829240308171092148894410792973838703411200)
private def t40 := Certificate.split 30 t38 t39
private def t41 := Certificate.leaf (weights 36 361321249263054763754410882436829339310033037721918095697329585074561170747301961753937249939215196097973916163577144581299488145819371437532645954425679358867299649418754234307230280019674457320186754233387838334908065636843580536368246797778488488066367488)
private def t42 := Certificate.leaf (weights 28 19289269517100056807855488548896434879872610762333318596201163461290905525892348772271927891781471223159571530035643187682430949910807004346383622653150760013759871080253659351326876361876332848627712)
private def t43 := Certificate.split 14 t41 t42
private def t44 := Certificate.leaf (weights 30 2736257026294006047546851805826660000162216143145639970371065072872489582951251591377282946039329290721602339891182164488236290204848281099270251890963119382610471128020926443595346344364726853983066876141178466304)
private def t45 := Certificate.leaf (weights 34 430191125145105848795723016997531573182527398383866875798579985751269049012205402499501398257332418770509466548841435957673821461921245522121934800706855830575637797877235360132760767047436738871002921198245836842332922529976824026994711748608)
private def t46 := Certificate.leaf (weights 31 45912292162482662809735676332528527291565224811942112407962645185199008323638756634218322787896338384084118521161274851080265742901906487358350595682493023351450045301993226817872657617710633653443490539807158687808626688)
private def t47 := Certificate.split 14 t45 t46
private def t48 := Certificate.split 29 t44 t47
private def t49 := Certificate.split 31 t43 t48
private def t50 := Certificate.split 32 t40 t49
private def t51 := Certificate.split 33 t37 t50
private def t52 := Certificate.split 34 t20 t51
private def t53 := Certificate.leaf (weights 32 2286226317433229052185912344732584504601724661937081238077553234051357823520707279831833491705095438535114305980180345630487930927293168747376198502326604228488330224911426315214038287110020025373741675829968741740394789312962560)
private def t54 := Certificate.leaf (weights 33 38356514270165887744275878061044696415882411135914534601631566094937343103655585923178098902917751244401307355295736563267103651382083054303039237101079587348589966016761617119640002328093383342901009248481627705508794005590390473777152)
private def t55 := Certificate.split 33 t53 t54
private def t56 := Certificate.leaf (weights 35 14376698519025329160497995896039709065359408384245303284458484516689621954035179584972994045510741264383842620559351139409779492360245144851656158821339514961396290111779622137050748560048967824417840852173597645996326517676638559541758033806250508288)
private def t57 := Certificate.leaf (weights 29 323639836714357554495525726332755596775689232545125984787361480116502306406789480000450586130717598426635727443269462938033386213782264405202099796172481773734832808039513954710515054195367860991075446444032)
private def t58 := Certificate.leaf (weights 33 51077847519680881570719242606208100668484180121892258982878944505460126292750830340663907315168681968365312108863487367061512219774941882096429495970431962031940899873233007321832714596177219487109188622687378784679611260133510289063936)
private def t59 := Certificate.split 33 t57 t58
private def t60 := Certificate.split 14 t56 t59
private def t61 := Certificate.leaf (weights 21 25982313960939207403649952662796483235589782238234346319308177308625445486134659642049471114719611862484658455600411739576553213125754343203058757632)
private def t62 := Certificate.leaf (weights 24 122712754250447681167969818821577024242840305342509340762407363689356329328311723404132989652348773700904018338016584403461070469607260512698876014793552823840926873960448)
private def t63 := Certificate.leaf (weights 26 34540569644745214130612511927936716449963652798767297293791655163988694722905217095379415061266239450718723220644969412724413154356333305582880719571962823691244559937180756154444161024)
private def t64 := Certificate.split 12 t62 t63
private def t65 := Certificate.split 24 t61 t64
private def t66 := Certificate.split 25 t60 t65
private def t67 := Certificate.split 32 t55 t66
private def t68 := Certificate.leaf (weights 26 34532269598068763047372726060967066391221166308959063949287258181300604209259601143555509604816451846363202645275467830374500870633528786087947192894207322143980739032863393898018381824)
private def t69 := Certificate.leaf (weights 27 1149660474225653610805381684356796030315652981146169415349778149411491379891572757405292495560293422948609568769117258738569136044384803643659188399914713755093209279208450989974666055662977024)
private def t70 := Certificate.split 14 t68 t69
private def t71 := Certificate.leaf (weights 24 122683270158459431784721734475313874978330721032078411517101245586715637209871866611302204524767618921254590292946836474480921913402565627068226878383370390148120481644544)
private def t72 := Certificate.leaf (weights 26 68525104177537891151607951318967365626092293159994778374669721614114828560679187904342504931085694084148791482774404276681648261105828701353870651966284521471954120681436870373661491200)
private def t73 := Certificate.split 32 t71 t72
private def t74 := Certificate.split 33 t70 t73
private def t75 := Certificate.split 34 t67 t74
private def t76 := Certificate.leaf (weights 30 4082523058283019112704699525688879685355616795125488614936810599434205840613127806520135949777155787978937683076898955439455717947232291987446697530185733017538101288588963208149339531722558648338270634846407651328)
private def t77 := Certificate.leaf (weights 31 91090999846263455678395460915289402709718524836077273711939965770542480396949111668724621916846156455065272566623840781912889485651356837476772057381055491710092675146050777461632514418317380311655271958206867920794972160)
private def t78 := Certificate.leaf (weights 26 34540569640045936222528335378318699384677770130042249878857934364654592582097014240615257521270975550594495811224536821871776430697156908992956776249759351790852418385916837289514778624)
private def t79 := Certificate.leaf (weights 31 91096515500499189009661756769883023982356034016612960381087122459265442920407804279284384824636985555514094660878060216555106759818675558224205007628146480182318184556085877586464352201410416272570668709441432295632289792)
private def t80 := Certificate.split 24 t78 t79
private def t81 := Certificate.split 13 t77 t80
private def t82 := Certificate.split 25 t76 t81
private def t83 := Certificate.leaf (weights 31 181453936254769017342410489906368823651359808864552123164091139124190621418054564764241251245772039977877808056721335375790149978147147400866062686911605136512822814591081103625381022038956685355376677111314080260658626560)
private def t84 := Certificate.leaf (weights 26 34536420122251020982294778676892820453716173596806709391128335658840803059333959682315423812452252174361589534972177946776624070932563480091114438692330651738755998574225773380090478592)
private def t85 := Certificate.leaf (weights 30 5429446848559126913249462776749980405415893102067653233909769513468075432748624161526831034111029173397964301903428873172924950589912410622946117329478635246680063745626378124225098066269286440442064850536731000832)
private def t86 := Certificate.split 28 t84 t85
private def t87 := Certificate.split 31 t83 t86
private def t88 := Certificate.split 33 t82 t87
private def t89 := Certificate.leaf (weights 30 10816154609849059009469155702860160154375976122455913907782071096313029220841190888332001158129432761759927968240423938978861701634155543660003377518885383128191043770877004381238071751073038496660270161248219357184)
private def t90 := Certificate.leaf (weights 35 71654943351177608350299439561644434746794642772678034577603797994356245163481238620566243568553862338619110918775224982457431347999865295720862422657503117970696968297352807298417425401050267542852576706876941744525466665391482936191878123228141617152)
private def t91 := Certificate.split 24 t89 t90
private def t92 := Certificate.leaf (weights 27 579494597676334645610707407214432052910959633148100748427714288326134195237628257013094071380928456175383587870303906377400451870672653341229163067420203325969218960207941732974348078959042560)
private def t93 := Certificate.leaf (weights 29 163113223598495560287499084835201560800928896825979795468063803918814722145568834411199636691133129029127867234381132357523409016288006059544653215926181792390750168262400465973500479969919346046158451515392)
private def t94 := Certificate.split 13 t92 t93
private def t95 := Certificate.split 15 t91 t94
private def t96 := Certificate.leaf (weights 35 28696151545249363965503384064486685957603747389735868092533176159882826547359903513335133221144806717638726694737798345695731353509530463909684266462126333381384626732210404396843082955252842207804374093686225104169681900539771858596556523268445700096)
private def t97 := Certificate.leaf (weights 28 38425533019869297818555313350628451490530923893136389578725336807069638986236680945591481672764354028904802170249483626514741755497454172846737861529568626563604025856779916419488901691806488931106816)
private def t98 := Certificate.split 31 t96 t97
private def t99 := Certificate.split 33 t95 t98
private def t100 := Certificate.leaf (weights 34 430191131504220713202513456318439665566577956668283888541711097554779187621253654862002742663062699183705228063087690759856880573402584483701436239216017065620254207235568135748644542694062997804140918068688165684566731427982035387545123053568)
private def t101 := Certificate.leaf (weights 26 34540569643755892465751929146469921756402054747415027800462664585518519757513697388825413259462358411490847579084950156882589476591960623286073083261358970523374778542007019777680220160)
private def t102 := Certificate.split 24 t100 t101
private def t103 := Certificate.leaf (weights 23 3715118876138746303841474813651902751185733713016884170114398523138398647677774211644963252296581554292822687740426909640182404693531897123491101292243468882550784)
private def t104 := Certificate.leaf (weights 33 12924713505857078279155969732467046307884331647452834832888589138603048847210720182110042774791000598272118864558448060716138691506369974668549648589515515000104089593882814312599359904062242145731874935393159070720161524528143350636544)
private def t105 := Certificate.leaf (weights 27 579564215003629169852944561544601710420356744881606063775544857979411150705858861479627698038696997713483496930737617165181018148942845154402630955014328448657794210528034353783640455922065408)
private def t106 := Certificate.split 13 t104 t105
private def t107 := Certificate.split 25 t103 t106
private def t108 := Certificate.split 15 t102 t107
private def t109 := Certificate.leaf (weights 36 241200983582042336585959614287473316731234191015973985903759962008324710196424802326361965324459674066470803225520090489340625342484456093588089349984837965307252300016664174322716127456020496796256489638344682784714829468535705547466083890127842767492153344)
private def t110 := Certificate.leaf (weights 29 323620241174107301280847860130356914845282842795725803890718657214609804803292681250421184894127352250898713425682518688289321950432341444093484023768675243863553331189576152405504200797676671983290761101312)
private def t111 := Certificate.split 31 t109 t110
private def t112 := Certificate.split 33 t108 t111
private def t113 := Certificate.split 32 t99 t112
private def t114 := Certificate.split 34 t88 t113
private def t115 := Certificate.split 35 t75 t114
private def t116 := Certificate.split 20 t52 t115
private def cx116 : List Row := (stage .c8).model.input
private def cx115 : List Row := ((splitRow 20).flip :: cx116)
private def cx114 : List Row := ((splitRow 35).flip :: cx115)
private def cx113 : List Row := ((splitRow 34).flip :: cx114)
private def cx112 : List Row := ((splitRow 32).flip :: cx113)
private def cx111 : List Row := ((splitRow 33).flip :: cx112)
private def cx110 : List Row := ((splitRow 31).flip :: cx111)
private def cx109 : List Row := (splitRow 31 :: cx111)
private def cx108 : List Row := (splitRow 33 :: cx112)
private def cx107 : List Row := ((splitRow 15).flip :: cx108)
private def cx106 : List Row := ((splitRow 25).flip :: cx107)
private def cx105 : List Row := ((splitRow 13).flip :: cx106)
private def cx104 : List Row := (splitRow 13 :: cx106)
private def cx103 : List Row := (splitRow 25 :: cx107)
private def cx102 : List Row := (splitRow 15 :: cx108)
private def cx101 : List Row := ((splitRow 24).flip :: cx102)
private def cx100 : List Row := (splitRow 24 :: cx102)
private def cx99 : List Row := (splitRow 32 :: cx113)
private def cx98 : List Row := ((splitRow 33).flip :: cx99)
private def cx97 : List Row := ((splitRow 31).flip :: cx98)
private def cx96 : List Row := (splitRow 31 :: cx98)
private def cx95 : List Row := (splitRow 33 :: cx99)
private def cx94 : List Row := ((splitRow 15).flip :: cx95)
private def cx93 : List Row := ((splitRow 13).flip :: cx94)
private def cx92 : List Row := (splitRow 13 :: cx94)
private def cx91 : List Row := (splitRow 15 :: cx95)
private def cx90 : List Row := ((splitRow 24).flip :: cx91)
private def cx89 : List Row := (splitRow 24 :: cx91)
private def cx88 : List Row := (splitRow 34 :: cx114)
private def cx87 : List Row := ((splitRow 33).flip :: cx88)
private def cx86 : List Row := ((splitRow 31).flip :: cx87)
private def cx85 : List Row := ((splitRow 28).flip :: cx86)
private def cx84 : List Row := (splitRow 28 :: cx86)
private def cx83 : List Row := (splitRow 31 :: cx87)
private def cx82 : List Row := (splitRow 33 :: cx88)
private def cx81 : List Row := ((splitRow 25).flip :: cx82)
private def cx80 : List Row := ((splitRow 13).flip :: cx81)
private def cx79 : List Row := ((splitRow 24).flip :: cx80)
private def cx78 : List Row := (splitRow 24 :: cx80)
private def cx77 : List Row := (splitRow 13 :: cx81)
private def cx76 : List Row := (splitRow 25 :: cx82)
private def cx75 : List Row := (splitRow 35 :: cx115)
private def cx74 : List Row := ((splitRow 34).flip :: cx75)
private def cx73 : List Row := ((splitRow 33).flip :: cx74)
private def cx72 : List Row := ((splitRow 32).flip :: cx73)
private def cx71 : List Row := (splitRow 32 :: cx73)
private def cx70 : List Row := (splitRow 33 :: cx74)
private def cx69 : List Row := ((splitRow 14).flip :: cx70)
private def cx68 : List Row := (splitRow 14 :: cx70)
private def cx67 : List Row := (splitRow 34 :: cx75)
private def cx66 : List Row := ((splitRow 32).flip :: cx67)
private def cx65 : List Row := ((splitRow 25).flip :: cx66)
private def cx64 : List Row := ((splitRow 24).flip :: cx65)
private def cx63 : List Row := ((splitRow 12).flip :: cx64)
private def cx62 : List Row := (splitRow 12 :: cx64)
private def cx61 : List Row := (splitRow 24 :: cx65)
private def cx60 : List Row := (splitRow 25 :: cx66)
private def cx59 : List Row := ((splitRow 14).flip :: cx60)
private def cx58 : List Row := ((splitRow 33).flip :: cx59)
private def cx57 : List Row := (splitRow 33 :: cx59)
private def cx56 : List Row := (splitRow 14 :: cx60)
private def cx55 : List Row := (splitRow 32 :: cx67)
private def cx54 : List Row := ((splitRow 33).flip :: cx55)
private def cx53 : List Row := (splitRow 33 :: cx55)
private def cx52 : List Row := (splitRow 20 :: cx116)
private def cx51 : List Row := ((splitRow 34).flip :: cx52)
private def cx50 : List Row := ((splitRow 33).flip :: cx51)
private def cx49 : List Row := ((splitRow 32).flip :: cx50)
private def cx48 : List Row := ((splitRow 31).flip :: cx49)
private def cx47 : List Row := ((splitRow 29).flip :: cx48)
private def cx46 : List Row := ((splitRow 14).flip :: cx47)
private def cx45 : List Row := (splitRow 14 :: cx47)
private def cx44 : List Row := (splitRow 29 :: cx48)
private def cx43 : List Row := (splitRow 31 :: cx49)
private def cx42 : List Row := ((splitRow 14).flip :: cx43)
private def cx41 : List Row := (splitRow 14 :: cx43)
private def cx40 : List Row := (splitRow 32 :: cx50)
private def cx39 : List Row := ((splitRow 30).flip :: cx40)
private def cx38 : List Row := (splitRow 30 :: cx40)
private def cx37 : List Row := (splitRow 33 :: cx51)
private def cx36 : List Row := ((splitRow 14).flip :: cx37)
private def cx35 : List Row := ((splitRow 13).flip :: cx36)
private def cx34 : List Row := ((splitRow 12).flip :: cx35)
private def cx33 : List Row := (splitRow 12 :: cx35)
private def cx32 : List Row := (splitRow 13 :: cx36)
private def cx31 : List Row := ((splitRow 32).flip :: cx32)
private def cx30 : List Row := ((splitRow 6).flip :: cx31)
private def cx29 : List Row := (splitRow 6 :: cx31)
private def cx28 : List Row := (splitRow 32 :: cx32)
private def cx27 : List Row := (splitRow 14 :: cx37)
private def cx26 : List Row := ((splitRow 35).flip :: cx27)
private def cx25 : List Row := ((splitRow 32).flip :: cx26)
private def cx24 : List Row := (splitRow 32 :: cx26)
private def cx23 : List Row := (splitRow 35 :: cx27)
private def cx22 : List Row := ((splitRow 12).flip :: cx23)
private def cx21 : List Row := (splitRow 12 :: cx23)
private def cx20 : List Row := (splitRow 34 :: cx52)
private def cx19 : List Row := ((splitRow 32).flip :: cx20)
private def cx18 : List Row := ((splitRow 31).flip :: cx19)
private def cx17 : List Row := ((splitRow 30).flip :: cx18)
private def cx16 : List Row := (splitRow 30 :: cx18)
private def cx15 : List Row := ((splitRow 14).flip :: cx16)
private def cx14 : List Row := ((splitRow 33).flip :: cx15)
private def cx13 : List Row := (splitRow 33 :: cx15)
private def cx12 : List Row := (splitRow 14 :: cx16)
private def cx11 : List Row := (splitRow 31 :: cx19)
private def cx10 : List Row := ((splitRow 14).flip :: cx11)
private def cx9 : List Row := ((splitRow 24).flip :: cx10)
private def cx8 : List Row := (splitRow 24 :: cx10)
private def cx7 : List Row := (splitRow 14 :: cx11)
private def cx6 : List Row := (splitRow 32 :: cx20)
private def cx5 : List Row := ((splitRow 35).flip :: cx6)
private def cx4 : List Row := (splitRow 35 :: cx6)
private def cx3 : List Row := ((splitRow 33).flip :: cx4)
private def cx2 : List Row := ((splitRow 29).flip :: cx3)
private def cx1 : List Row := (splitRow 29 :: cx3)
private def cx0 : List Row := (splitRow 33 :: cx4)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := by decide +kernel
private theorem v3 : check cx3 t3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 t4 = true := Bool.and_eq_true_iff.mpr ⟨v0,v3⟩
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 t7 = true := by decide +kernel
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := Bool.and_eq_true_iff.mpr ⟨v8,v9⟩
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v7,v10⟩
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v12,v15⟩
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v16,v17⟩
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v11,v18⟩
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v6,v19⟩
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := Bool.and_eq_true_iff.mpr ⟨v21,v22⟩
private theorem v24 : check cx24 t24 = true := by decide +kernel
private theorem v25 : check cx25 t25 = true := by decide +kernel
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v24,v25⟩
private theorem v27 : check cx27 t27 = true := Bool.and_eq_true_iff.mpr ⟨v23,v26⟩
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := by decide +kernel
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := Bool.and_eq_true_iff.mpr ⟨v29,v30⟩
private theorem v32 : check cx32 t32 = true := Bool.and_eq_true_iff.mpr ⟨v28,v31⟩
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := by decide +kernel
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v33,v34⟩
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v32,v35⟩
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v27,v36⟩
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v38,v39⟩
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v41,v42⟩
private theorem v44 : check cx44 t44 = true := by decide +kernel
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v45,v46⟩
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v44,v47⟩
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v43,v48⟩
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v40,v49⟩
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v37,v50⟩
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v20,v51⟩
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := Bool.and_eq_true_iff.mpr ⟨v53,v54⟩
private theorem v56 : check cx56 t56 = true := by decide +kernel
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v57,v58⟩
private theorem v60 : check cx60 t60 = true := Bool.and_eq_true_iff.mpr ⟨v56,v59⟩
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := by decide +kernel
private theorem v63 : check cx63 t63 = true := by decide +kernel
private theorem v64 : check cx64 t64 = true := Bool.and_eq_true_iff.mpr ⟨v62,v63⟩
private theorem v65 : check cx65 t65 = true := Bool.and_eq_true_iff.mpr ⟨v61,v64⟩
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v60,v65⟩
private theorem v67 : check cx67 t67 = true := Bool.and_eq_true_iff.mpr ⟨v55,v66⟩
private theorem v68 : check cx68 t68 = true := by decide +kernel
private theorem v69 : check cx69 t69 = true := by decide +kernel
private theorem v70 : check cx70 t70 = true := Bool.and_eq_true_iff.mpr ⟨v68,v69⟩
private theorem v71 : check cx71 t71 = true := by decide +kernel
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v71,v72⟩
private theorem v74 : check cx74 t74 = true := Bool.and_eq_true_iff.mpr ⟨v70,v73⟩
private theorem v75 : check cx75 t75 = true := Bool.and_eq_true_iff.mpr ⟨v67,v74⟩
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := by decide +kernel
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := by decide +kernel
private theorem v80 : check cx80 t80 = true := Bool.and_eq_true_iff.mpr ⟨v78,v79⟩
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v77,v80⟩
private theorem v82 : check cx82 t82 = true := Bool.and_eq_true_iff.mpr ⟨v76,v81⟩
private theorem v83 : check cx83 t83 = true := by decide +kernel
private theorem v84 : check cx84 t84 = true := by decide +kernel
private theorem v85 : check cx85 t85 = true := by decide +kernel
private theorem v86 : check cx86 t86 = true := Bool.and_eq_true_iff.mpr ⟨v84,v85⟩
private theorem v87 : check cx87 t87 = true := Bool.and_eq_true_iff.mpr ⟨v83,v86⟩
private theorem v88 : check cx88 t88 = true := Bool.and_eq_true_iff.mpr ⟨v82,v87⟩
private theorem v89 : check cx89 t89 = true := by decide +kernel
private theorem v90 : check cx90 t90 = true := by decide +kernel
private theorem v91 : check cx91 t91 = true := Bool.and_eq_true_iff.mpr ⟨v89,v90⟩
private theorem v92 : check cx92 t92 = true := by decide +kernel
private theorem v93 : check cx93 t93 = true := by decide +kernel
private theorem v94 : check cx94 t94 = true := Bool.and_eq_true_iff.mpr ⟨v92,v93⟩
private theorem v95 : check cx95 t95 = true := Bool.and_eq_true_iff.mpr ⟨v91,v94⟩
private theorem v96 : check cx96 t96 = true := by decide +kernel
private theorem v97 : check cx97 t97 = true := by decide +kernel
private theorem v98 : check cx98 t98 = true := Bool.and_eq_true_iff.mpr ⟨v96,v97⟩
private theorem v99 : check cx99 t99 = true := Bool.and_eq_true_iff.mpr ⟨v95,v98⟩
private theorem v100 : check cx100 t100 = true := by decide +kernel
private theorem v101 : check cx101 t101 = true := by decide +kernel
private theorem v102 : check cx102 t102 = true := Bool.and_eq_true_iff.mpr ⟨v100,v101⟩
private theorem v103 : check cx103 t103 = true := by decide +kernel
private theorem v104 : check cx104 t104 = true := by decide +kernel
private theorem v105 : check cx105 t105 = true := by decide +kernel
private theorem v106 : check cx106 t106 = true := Bool.and_eq_true_iff.mpr ⟨v104,v105⟩
private theorem v107 : check cx107 t107 = true := Bool.and_eq_true_iff.mpr ⟨v103,v106⟩
private theorem v108 : check cx108 t108 = true := Bool.and_eq_true_iff.mpr ⟨v102,v107⟩
private theorem v109 : check cx109 t109 = true := by decide +kernel
private theorem v110 : check cx110 t110 = true := by decide +kernel
private theorem v111 : check cx111 t111 = true := Bool.and_eq_true_iff.mpr ⟨v109,v110⟩
private theorem v112 : check cx112 t112 = true := Bool.and_eq_true_iff.mpr ⟨v108,v111⟩
private theorem v113 : check cx113 t113 = true := Bool.and_eq_true_iff.mpr ⟨v99,v112⟩
private theorem v114 : check cx114 t114 = true := Bool.and_eq_true_iff.mpr ⟨v88,v113⟩
private theorem v115 : check cx115 t115 = true := Bool.and_eq_true_iff.mpr ⟨v75,v114⟩
private theorem v116 : check cx116 t116 = true := Bool.and_eq_true_iff.mpr ⟨v52,v115⟩
theorem reject (x : List Int) (h : Holds (stage .c8).model.input x) : False := sound t116 v116 h
end Case8

end FleetHelpers.ElevenBroadCases
