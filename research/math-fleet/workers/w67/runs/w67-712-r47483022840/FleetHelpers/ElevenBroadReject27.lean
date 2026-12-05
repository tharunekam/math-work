import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case27
private def t0 := Certificate.leaf (weights 33 38356512372688745910849247853155141579384866071628966646849492712691312920709959250788037088355571403537114343720901369142277705443611198841913348291296512577492608000354651912717783385865799294521063173429044053862600255461092541644800)
private def t1 := Certificate.leaf (weights 30 8122636269821231600143457109319198024580532372993467295651550493144529756549609969982200203887573058150963424639470059853465898066588766588253940418571590917575034969477559825506507219756910666485998295382759620608)
private def t2 := Certificate.leaf (weights 31 68498889523850103279886312448813962620742589834229880289704672235555135275364326863879608933490588500345407759061435132241324406472630905126448060838447320587527138500334352523110160284407884259339765189418572451242061824)
private def t3 := Certificate.split 20 t1 t2
private def t4 := Certificate.split 21 t0 t3
private def t5 := Certificate.leaf (weights 26 34536419107207113690592083088286941809526590615116332709956873111811630813714032126803670555648210626332056432668825086374403021083466420747432235291476268465345745882585057773756628992)
private def t6 := Certificate.leaf (weights 32 1528253380093277089248297668742916181005069403002190860809643711249296797181862483272500855773534328600279058688540672198782819840905950263166654000518997198479123938456910493239995504750514411751722319257820813581121333370044416)
private def t7 := Certificate.split 25 t5 t6
private def t8 := Certificate.leaf (weights 29 243356936976089016227822750424436551323420089399431379646011824947575569226930644518021400901864732324045936169541278688175815293731139165094706076024690426710074520574945512654876489365644896780712841093120)
private def t9 := Certificate.leaf (weights 31 91091002540110714236784821703631190155403189159531507510342515220208843080380332124043351795087510078248769157668927223920877677710286987054179210056221318147653471254773289818194496229830073546077430945320775708456271872)
private def t10 := Certificate.split 24 t8 t9
private def t11 := Certificate.split 33 t7 t10
private def t12 := Certificate.split 34 t4 t11
private def t13 := Certificate.leaf (weights 29 323600645602321171206387791525004035931719496676256888481294837088084815928693794928459802290424521606136972674639383799916683872664560725590278378216853522110395968638020573598063270654891886352646849716224)
private def t14 := Certificate.leaf (weights 33 38356512754960243382617268229793591946088163783200819133934846706026133550384573033553516141650415611295203915693509603740375403591196441097227761880980517860175014176526416196226438791066643885263965367930399432736753273584884757061632)
private def t15 := Certificate.split 29 t13 t14
private def t16 := Certificate.leaf (weights 32 3044291837290919099897295137611697656456861851779565493777058649519576109055619772162963677275127817431222339571199688773002866726527171125522657492128422735643393375977929461684318542046712405619089420116790293913840108183814144)
private def t17 := Certificate.leaf (weights 30 8122307832243442298960331561111868416817131467793055179256907019370139010905246015499532127906299287922548729388054898869945670944927697814378595134713003181858374755259962118446477585363293895282803578690804408320)
private def t18 := Certificate.split 24 t16 t17
private def t19 := Certificate.split 33 t15 t18
private def t20 := Certificate.split 35 t12 t19
private def t21 := Certificate.leaf (weights 31 136269710223562588300554747044257818397914835165244400073944426857551129560049676341019617751875450906042876411572107341758656971896323959274638687906025105359995479896335643931736475456724439631076911760042681789168246784)
private def t22 := Certificate.leaf (weights 30 5429117929048769108494562709443444241930863134082867121363383838318170756733340396467152878594468202020249255742034749949340516519149144427505475432618577978662263590147250022304376377660208935236192485111482040320)
private def t23 := Certificate.split 29 t21 t22
private def t24 := Certificate.leaf (weights 32 2286133825394235883725501431258490325601531228994547857860473440994837407012728749369760917239328029763446377296955012886580651051144538825766949455426322425999345233554070453591856766106204597753635869117972843080125525388189696)
private def t25 := Certificate.split 35 t23 t24
private def t26 := Certificate.leaf (weights 30 10815168655401168499650305710354335513158424598484821279811277642466871747535498873029282610368001307678131624827242197646971805951110651013737458458204199501744913374244656935305102365328517797741664090719852232704)
private def t27 := Certificate.leaf (weights 32 1528160842792849529670562399765966619143509015187430732652375610508814623079013054400783778936470344740510560719269373341609334086644432937035521265308328554244018971270554489995501686861184389569345382029101319504341903060516864)
private def t28 := Certificate.leaf (weights 31 181453933568483204083705531071653946817285907249538068128963465263897245836454210751589835194743726332776778978446672246431077667738735127585786465907879525718147154068859533570884698984888179334598472901391987826202017792)
private def t29 := Certificate.split 30 t27 t28
private def t30 := Certificate.split 33 t26 t29
private def t31 := Certificate.split 34 t25 t30
private def t32 := Certificate.split 15 t20 t31
private def t33 := Certificate.leaf (weights 36 301253786649143959771558548457042540085159332928216165025392641260488501102913254696895498611715657097077945555719064428727499774348923150888762936203764980307748789647457609155398730635782235844123557742445200855137314479742522066620006141969632097447477248)
private def t34 := Certificate.leaf (weights 23 7312492737678255616981788215638143363911752852611791118487438905205724446521760520205706896072718794718416189124297555350488270970812110150249164696910688652632064)
private def t35 := Certificate.split 35 t33 t34
private def t36 := Certificate.leaf (weights 33 89227873082786754724163799495862350244673785410230813067352775035116964038107396121737990910149040373899762602194896578739794953864473026918500385829198643740567346199704327678022484819426096542494678785164531357161157011940076075147264)
private def t37 := Certificate.split 5 t35 t36
private def t38 := Certificate.leaf (weights 20 786334881082046580047540164042113025452400340816977727610397357174814553671450323295497186838021441543993724595231326574695835950926501257216)
private def t39 := Certificate.leaf (weights 33 51074743240913948671458867173183373209575373300146417655725774387968725629270354870230603361549619646817524167642541227929936391467090480818221065981291031431474778451251810160898483401616291333376397838392996882777073912547695248048128)
private def t40 := Certificate.split 5 t38 t39
private def t41 := Certificate.leaf (weights 32 1528160887943976258946344061250859836257211236106982890092763211755846385720155764937594257427072758751356311582006959261656484070936750630000202959567149132105495189513128310675598089320861114234659187471303597416444017810374656)
private def t42 := Certificate.leaf (weights 32 2286411392166463881548727627288077464820478516582394852349317983353738525749666677629087167425947278588311277157473420877083889275250376270042383762538607920174851596092655844761499056924100146923135380311824455277110603620065280)
private def t43 := Certificate.leaf (weights 29 323639836708517915100620288738306711783605560304627953530089818200900243281875615270347442014893809680102284422655924239630276022673946160187598806479742142196053244871635044040030939090714917476878453325824)
private def t44 := Certificate.split 7 t42 t43
private def t45 := Certificate.leaf (weights 36 721682089264447923180823617267896072366540471310872711432132843738311331256422031162385545722934902495013054501237833115324104021916236838936449754057803410418180441716447215498912554986676515067374456176319397247694672158606480959682435977727283686629539840)
private def t46 := Certificate.split 35 t44 t45
private def t47 := Certificate.split 18 t41 t46
private def t48 := Certificate.split 32 t40 t47
private def t49 := Certificate.split 34 t37 t48
private def t50 := Certificate.leaf (weights 31 271822382933760575212049128145416738852459281700717212375236691099691199986835808621639498880277368829755010880103637709541316017877269870131852071740698430160481078358830600100006683250228405107133754246605770204364521472)
private def t51 := Certificate.leaf (weights 27 1149660440170581355957139241794508575556725147260228004695766163745559599294969106387984286266697231759573081867747949439934219373659485463640548491256259083938532024029369273072199098676822016)
private def t52 := Certificate.split 32 t50 t51
private def t53 := Certificate.leaf (weights 32 1528160842809393788996506670987196794953004429837862084300035910320980086946967268567523931815210388940152538207007053813874947017149244573244668103556301638953655086422987763721148295020993074124501889705388176806972842032783360)
private def t54 := Certificate.leaf (weights 32 3044291792316297290715113030726154569425070337857774443896680200922390963461396299276512157687152243018110233124187329231415367012733906720950560255102119010053331482968831784270118906107380431681602253883213950189278686859001856)
private def t55 := Certificate.split 32 t53 t54
private def t56 := Certificate.split 35 t52 t55
private def t57 := Certificate.leaf (weights 30 8122307511190235217517375172538259119302358970533969274720003389725938140944303305053660997132985869579032736421508995029727105532477885953141420914474177577484593922611664729391654199980636554993558221744517439488)
private def t58 := Certificate.leaf (weights 30 5429117849353740213474977128087348479422551134775418193999703942624973015629763704194749622150413428288593261221119348014809946416661008158289908134325294725560134518804620341276636159268219564320914478865831706624)
private def t59 := Certificate.split 34 t57 t58
private def t60 := Certificate.leaf (weights 32 1528160842792846834837268914602353628293954040102404063328525385550939246079586321511079613995026390676348442897571301254715308969249629174184882013171944958535689566292495683392584980934052666299640187282496786067865267467223040)
private def t61 := Certificate.leaf (weights 26 34532269600047466760492688768348761839751431179786002077439163417021835038706514954023301892269251971136777321601955819912283009475856924262780146355829296788183837780784388334908612608)
private def t62 := Certificate.split 32 t60 t61
private def t63 := Certificate.split 35 t59 t62
private def t64 := Certificate.split 33 t56 t63
private def t65 := Certificate.split 23 t49 t64
private def t66 := Certificate.split 11 t32 t65
private def cx66 : List Row := (stage .c27).model.input
private def cx65 : List Row := ((splitRow 11).flip :: cx66)
private def cx64 : List Row := ((splitRow 23).flip :: cx65)
private def cx63 : List Row := ((splitRow 33).flip :: cx64)
private def cx62 : List Row := ((splitRow 35).flip :: cx63)
private def cx61 : List Row := ((splitRow 32).flip :: cx62)
private def cx60 : List Row := (splitRow 32 :: cx62)
private def cx59 : List Row := (splitRow 35 :: cx63)
private def cx58 : List Row := ((splitRow 34).flip :: cx59)
private def cx57 : List Row := (splitRow 34 :: cx59)
private def cx56 : List Row := (splitRow 33 :: cx64)
private def cx55 : List Row := ((splitRow 35).flip :: cx56)
private def cx54 : List Row := ((splitRow 32).flip :: cx55)
private def cx53 : List Row := (splitRow 32 :: cx55)
private def cx52 : List Row := (splitRow 35 :: cx56)
private def cx51 : List Row := ((splitRow 32).flip :: cx52)
private def cx50 : List Row := (splitRow 32 :: cx52)
private def cx49 : List Row := (splitRow 23 :: cx65)
private def cx48 : List Row := ((splitRow 34).flip :: cx49)
private def cx47 : List Row := ((splitRow 32).flip :: cx48)
private def cx46 : List Row := ((splitRow 18).flip :: cx47)
private def cx45 : List Row := ((splitRow 35).flip :: cx46)
private def cx44 : List Row := (splitRow 35 :: cx46)
private def cx43 : List Row := ((splitRow 7).flip :: cx44)
private def cx42 : List Row := (splitRow 7 :: cx44)
private def cx41 : List Row := (splitRow 18 :: cx47)
private def cx40 : List Row := (splitRow 32 :: cx48)
private def cx39 : List Row := ((splitRow 5).flip :: cx40)
private def cx38 : List Row := (splitRow 5 :: cx40)
private def cx37 : List Row := (splitRow 34 :: cx49)
private def cx36 : List Row := ((splitRow 5).flip :: cx37)
private def cx35 : List Row := (splitRow 5 :: cx37)
private def cx34 : List Row := ((splitRow 35).flip :: cx35)
private def cx33 : List Row := (splitRow 35 :: cx35)
private def cx32 : List Row := (splitRow 11 :: cx66)
private def cx31 : List Row := ((splitRow 15).flip :: cx32)
private def cx30 : List Row := ((splitRow 34).flip :: cx31)
private def cx29 : List Row := ((splitRow 33).flip :: cx30)
private def cx28 : List Row := ((splitRow 30).flip :: cx29)
private def cx27 : List Row := (splitRow 30 :: cx29)
private def cx26 : List Row := (splitRow 33 :: cx30)
private def cx25 : List Row := (splitRow 34 :: cx31)
private def cx24 : List Row := ((splitRow 35).flip :: cx25)
private def cx23 : List Row := (splitRow 35 :: cx25)
private def cx22 : List Row := ((splitRow 29).flip :: cx23)
private def cx21 : List Row := (splitRow 29 :: cx23)
private def cx20 : List Row := (splitRow 15 :: cx32)
private def cx19 : List Row := ((splitRow 35).flip :: cx20)
private def cx18 : List Row := ((splitRow 33).flip :: cx19)
private def cx17 : List Row := ((splitRow 24).flip :: cx18)
private def cx16 : List Row := (splitRow 24 :: cx18)
private def cx15 : List Row := (splitRow 33 :: cx19)
private def cx14 : List Row := ((splitRow 29).flip :: cx15)
private def cx13 : List Row := (splitRow 29 :: cx15)
private def cx12 : List Row := (splitRow 35 :: cx20)
private def cx11 : List Row := ((splitRow 34).flip :: cx12)
private def cx10 : List Row := ((splitRow 33).flip :: cx11)
private def cx9 : List Row := ((splitRow 24).flip :: cx10)
private def cx8 : List Row := (splitRow 24 :: cx10)
private def cx7 : List Row := (splitRow 33 :: cx11)
private def cx6 : List Row := ((splitRow 25).flip :: cx7)
private def cx5 : List Row := (splitRow 25 :: cx7)
private def cx4 : List Row := (splitRow 34 :: cx12)
private def cx3 : List Row := ((splitRow 21).flip :: cx4)
private def cx2 : List Row := ((splitRow 20).flip :: cx3)
private def cx1 : List Row := (splitRow 20 :: cx3)
private def cx0 : List Row := (splitRow 21 :: cx4)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := by decide +kernel
private theorem v3 : check cx3 t3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 t4 = true := Bool.and_eq_true_iff.mpr ⟨v0,v3⟩
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := by decide +kernel
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := Bool.and_eq_true_iff.mpr ⟨v8,v9⟩
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v7,v10⟩
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v4,v11⟩
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 t16 = true := by decide +kernel
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v16,v17⟩
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v15,v18⟩
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v12,v19⟩
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := Bool.and_eq_true_iff.mpr ⟨v21,v22⟩
private theorem v24 : check cx24 t24 = true := by decide +kernel
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v23,v24⟩
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v27,v28⟩
private theorem v30 : check cx30 t30 = true := Bool.and_eq_true_iff.mpr ⟨v26,v29⟩
private theorem v31 : check cx31 t31 = true := Bool.and_eq_true_iff.mpr ⟨v25,v30⟩
private theorem v32 : check cx32 t32 = true := Bool.and_eq_true_iff.mpr ⟨v20,v31⟩
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := by decide +kernel
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v33,v34⟩
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v35,v36⟩
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v38,v39⟩
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := by decide +kernel
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v42,v43⟩
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := Bool.and_eq_true_iff.mpr ⟨v44,v45⟩
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v41,v46⟩
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v40,v47⟩
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v37,v48⟩
private theorem v50 : check cx50 t50 = true := by decide +kernel
private theorem v51 : check cx51 t51 = true := by decide +kernel
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v50,v51⟩
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := Bool.and_eq_true_iff.mpr ⟨v53,v54⟩
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v52,v55⟩
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v57,v58⟩
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := Bool.and_eq_true_iff.mpr ⟨v60,v61⟩
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v59,v62⟩
private theorem v64 : check cx64 t64 = true := Bool.and_eq_true_iff.mpr ⟨v56,v63⟩
private theorem v65 : check cx65 t65 = true := Bool.and_eq_true_iff.mpr ⟨v49,v64⟩
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v32,v65⟩
theorem reject (x : List Int) (h : Holds (stage .c27).model.input x) : False := sound t66 v66 h
end Case27

end FleetHelpers.ElevenBroadCases
