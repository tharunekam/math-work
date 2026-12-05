import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case20
private def t0 := Certificate.leaf (weights 35 10798146514171550798297890131121047700276109941215505220049117390772171067926322213572562613859277160513981296253642032471248507073255108659195826814525760018020428768805283458052576830390811319345015524169271607320268152344817965682713658634872569856)
private def t1 := Certificate.leaf (weights 31 45923322119756558961069683323364576513038724062491226922520008550069079311794179888305026547475981701714476209101376966964208625605571179723887816327294662730686237101099575418268940018400021960616522974978699731943825408)
private def t2 := Certificate.split 34 t0 t1
private def t3 := Certificate.leaf (weights 22 436068028969676012887246017802687337375011907284467719944012530610619150207566174525256203692602190134002472529567075025671016024442293758845641878375792640)
private def t4 := Certificate.leaf (weights 34 643671781074127205939120644828415967627579279118397928888913216323716123927662882068759377771144649720527566754941075679087467747619798462839925343357457712974523150391160697818644125207321379432681868118944479740854906741143406657843199229952)
private def t5 := Certificate.leaf (weights 35 96715737166852112162097768168235255981048872879315259243951566867679842677640250709343670424428672967949104128898875600916820908317012828423727948429377471029656867689160044677487456515219139559757290007525754157039926107720973854613300782801799569408)
private def t6 := Certificate.split 27 t4 t5
private def t7 := Certificate.leaf (weights 35 14378883493994701587154461106183412965207350229866445980891385415813573650287305138574416362526275997365789410471773322078558979701910365867394646868624257186969858499280845069916469674750381862390695710964924660439042811672797710180646860879302778880)
private def t8 := Certificate.leaf (weights 25 2059767644957073671597033064726053572751441625556517199254852680270097618618025320068059068038475580444291737050277127059062154052314625269024002015321039066191560563680482435072)
private def t9 := Certificate.split 18 t7 t8
private def t10 := Certificate.split 19 t6 t9
private def t11 := Certificate.split 29 t3 t10
private def t12 := Certificate.split 20 t2 t11
private def t13 := Certificate.leaf (weights 22 436120403222524099893552945579571655599355092780670467693687486892232559932137990098857379988746496536934627849325146209012539805531291041022640348486205440)
private def t14 := Certificate.leaf (weights 31 271849961196720359060385033674581148750669290911582514596753980704408025075503016326293432185711329365878784450118532608002553857825640312720359659283001693060413905459584779599472215378329401358435016783804131436094603264)
private def t15 := Certificate.split 29 t13 t14
private def t16 := Certificate.leaf (weights 19 46924664646022048476169926575156123270916718282876873077024921524169527458312542238769850848962805184860341623315724200280058060873728)
private def t17 := Certificate.leaf (weights 32 6077016377837755047826213986020574449279686951871310361128852218979020623471546420013085932478121881717857392326378332268525711142949670751007491864266804051706768387324266738208793818101351277936382737578660803206672516651220992)
private def t18 := Certificate.split 20 t16 t17
private def t19 := Certificate.split 24 t15 t18
private def t20 := Certificate.leaf (weights 25 2059272984463706739647890797547828319150287545909270591011719576037850356621733149887427028077055311883645357057727545051778575194180615362622048060096429994962966685150361952256)
private def t21 := Certificate.leaf (weights 34 430243225363871789667617711107587350060063353484879150888462048902411906596965166065482484450108828390518942391106969497164347563371687021381811809640434230405963530902999725512312003407881619465212109751709551915600259447073600223136299630592)
private def t22 := Certificate.split 31 t20 t21
private def t23 := Certificate.split 32 t19 t22
private def t24 := Certificate.split 25 t12 t23
private def t25 := Certificate.leaf (weights 29 323659441776020164281304905920785971287053220440430604310451222601554411176178856897367662083586103180511504646131103147761919732044912973691897867224817629354005629525094889153820663677897123659046560243712)
private def t26 := Certificate.leaf (weights 33 51079398521642165029511148604798892932537951089852782792073862713488848031316867613513244048012970011581017590754991742915855734724269086707749523364909398366803117624069928195041464884259740157963175311427598622341606971847085062651904)
private def t27 := Certificate.split 20 t25 t26
private def t28 := Certificate.leaf (weights 33 63797629004819886996007751211834549497297119673220206850930223725772062538583150491809734355723585502763874062693805853654561644429774834176992605180300425918102764414657331091274925533347537916577662542845348768768491374750406925238272)
private def t29 := Certificate.leaf (weights 26 34548867661086338769187342289062379164843447361969927564188724442744846417404961750518386343845816043455470000825011735754117096119378828236505620061072541322883085558033180988199161856)
private def t30 := Certificate.leaf (weights 27 1149938892545580342629965971529542771561426504038981480658105949279897645976706582363103625775869838158222939912748845731908996683530004202116636032286884410624944223098780924019016172964954112)
private def t31 := Certificate.split 29 t29 t30
private def t32 := Certificate.split 31 t28 t31
private def t33 := Certificate.split 33 t27 t32
private def t34 := Certificate.split 35 t24 t33
private def t35 := Certificate.leaf (weights 32 770650569131282459699643893533188679662749577848884697603470602356659828379321240515010350856321091321995150474688253623349796702736972721297173306234151308890220228871874954427939924175240142872749997041531568610819976420417536)
private def t36 := Certificate.leaf (weights 23 7317764688437174292604499260448067831788560021452081901142116259787958108776592073782001765967826879491989625603708715135686484549056943855019325806550455376945152)
private def t37 := Certificate.split 29 t35 t36
private def t38 := Certificate.leaf (weights 29 323698628119175184750566421981598948364583528942483280200491795681229295465823352905604971024999923341502304607634054836164058356182172491591800832477982299941325285550656603762327964653137024342927364603904)
private def t39 := Certificate.split 32 t37 t38
private def t40 := Certificate.leaf (weights 30 5430761882671668359096128026492726236920059139509761875340961555536024649773299507964008296019027083346560808051098401024985167147303423387305929423325861470124577511715814929027066900900470718856825630839095189504)
private def t41 := Certificate.leaf (weights 25 2059520314820953713229132805005852695823131417049610114693959587611008785937934678689706363311172947524553708448880460817211127944491097842149290681810131539960523263875183812608)
private def t42 := Certificate.split 7 t40 t41
private def t43 := Certificate.split 34 t39 t42
private def t44 := Certificate.leaf (weights 29 243396128082286043394841179401842068370731691427069057908768514362332100072865538880176658663811475540040204480149007524139731180878016183024362796000881269909067509675403050740477652178854924262477223964672)
private def t45 := Certificate.split 23 t43 t44
private def t46 := Certificate.leaf (weights 30 10816483368362530014609890398944723686135466405431353307385987817239156192014609976798217273740526393204782618026920194130816002278171443100254704396456655462207103621312943982714961016634996381094721836948182335488)
private def t47 := Certificate.leaf (weights 31 91107545459088119097177452470888827863804749059045741070167295821058016456822574648395513925593032571120984937846617142890313504954092942122429547927818465374326415839314990293996841703823027655789149531946113192905682944)
private def t48 := Certificate.leaf (weights 32 1528531014581163879088538827466976596504246390257041600968231036161446735099019987618438477204629651358631113677798853423791490127875134765186324696466068284056125030287368844132346645689184087581091741304994878581229248447528960)
private def t49 := Certificate.split 32 t47 t48
private def t50 := Certificate.split 1 t46 t49
private def t51 := Certificate.split 9 t45 t50
private def t52 := Certificate.leaf (weights 30 6777356592950025023920612729826824159350495635945437164427847793652824220988681625520628658298704152826085953509388470395282073799497896313453371558494258630026350245344053739796878666083094387636415993926918373376)
private def t53 := Certificate.leaf (weights 24 243523785131775004282569318675154994763903464800481228145348055132493550590144854520106189634898603594908791864496458568949778695039245484427319053506561283539773541072896)
private def t54 := Certificate.split 32 t52 t53
private def t55 := Certificate.leaf (weights 26 68541702233135614652430668055264764010991485329113384090882479651032859963470201343881505032216088670942969582130191487716889324966177633823534192601504640167741748468600988920321163264)
private def t56 := Certificate.split 33 t54 t55
private def t57 := Certificate.leaf (weights 29 323679037345470322392468454042993391899495042942359677556405998345230137060401076514990094124389435944072935172254394428183028688431260773695624691632214479836506066865223929115630987561568367052184304525312)
private def t58 := Certificate.leaf (weights 24 122742234731002960889809695112896556057912949441716409523087781143383668503317834143334226445836386655169678353471621889109506542915833344091456789571901687008233074466816)
private def t59 := Certificate.split 33 t57 t58
private def t60 := Certificate.split 34 t56 t59
private def t61 := Certificate.leaf (weights 32 3044569404035568830158439095573420738599807435151875296428011320091398643349419183659115318025804213197989512442619507631493984791936085600827008237262766976273032919861278825851900910949371968900519217224383783638677020091695104)
private def t62 := Certificate.leaf (weights 29 323659432230080124304476368934007001486614299204874015842546538445375599753927744210895473325822667702999026407123854656164310519788001408277117116351922230435895383659331487648376036552221501359130572505088)
private def t63 := Certificate.split 33 t61 t62
private def t64 := Certificate.split 26 t60 t63
private def t65 := Certificate.split 35 t51 t64
private def t66 := Certificate.split 12 t34 t65
private def cx66 : List Row := (stage .c20).model.input
private def cx65 : List Row := ((splitRow 12).flip :: cx66)
private def cx64 : List Row := ((splitRow 35).flip :: cx65)
private def cx63 : List Row := ((splitRow 26).flip :: cx64)
private def cx62 : List Row := ((splitRow 33).flip :: cx63)
private def cx61 : List Row := (splitRow 33 :: cx63)
private def cx60 : List Row := (splitRow 26 :: cx64)
private def cx59 : List Row := ((splitRow 34).flip :: cx60)
private def cx58 : List Row := ((splitRow 33).flip :: cx59)
private def cx57 : List Row := (splitRow 33 :: cx59)
private def cx56 : List Row := (splitRow 34 :: cx60)
private def cx55 : List Row := ((splitRow 33).flip :: cx56)
private def cx54 : List Row := (splitRow 33 :: cx56)
private def cx53 : List Row := ((splitRow 32).flip :: cx54)
private def cx52 : List Row := (splitRow 32 :: cx54)
private def cx51 : List Row := (splitRow 35 :: cx65)
private def cx50 : List Row := ((splitRow 9).flip :: cx51)
private def cx49 : List Row := ((splitRow 1).flip :: cx50)
private def cx48 : List Row := ((splitRow 32).flip :: cx49)
private def cx47 : List Row := (splitRow 32 :: cx49)
private def cx46 : List Row := (splitRow 1 :: cx50)
private def cx45 : List Row := (splitRow 9 :: cx51)
private def cx44 : List Row := ((splitRow 23).flip :: cx45)
private def cx43 : List Row := (splitRow 23 :: cx45)
private def cx42 : List Row := ((splitRow 34).flip :: cx43)
private def cx41 : List Row := ((splitRow 7).flip :: cx42)
private def cx40 : List Row := (splitRow 7 :: cx42)
private def cx39 : List Row := (splitRow 34 :: cx43)
private def cx38 : List Row := ((splitRow 32).flip :: cx39)
private def cx37 : List Row := (splitRow 32 :: cx39)
private def cx36 : List Row := ((splitRow 29).flip :: cx37)
private def cx35 : List Row := (splitRow 29 :: cx37)
private def cx34 : List Row := (splitRow 12 :: cx66)
private def cx33 : List Row := ((splitRow 35).flip :: cx34)
private def cx32 : List Row := ((splitRow 33).flip :: cx33)
private def cx31 : List Row := ((splitRow 31).flip :: cx32)
private def cx30 : List Row := ((splitRow 29).flip :: cx31)
private def cx29 : List Row := (splitRow 29 :: cx31)
private def cx28 : List Row := (splitRow 31 :: cx32)
private def cx27 : List Row := (splitRow 33 :: cx33)
private def cx26 : List Row := ((splitRow 20).flip :: cx27)
private def cx25 : List Row := (splitRow 20 :: cx27)
private def cx24 : List Row := (splitRow 35 :: cx34)
private def cx23 : List Row := ((splitRow 25).flip :: cx24)
private def cx22 : List Row := ((splitRow 32).flip :: cx23)
private def cx21 : List Row := ((splitRow 31).flip :: cx22)
private def cx20 : List Row := (splitRow 31 :: cx22)
private def cx19 : List Row := (splitRow 32 :: cx23)
private def cx18 : List Row := ((splitRow 24).flip :: cx19)
private def cx17 : List Row := ((splitRow 20).flip :: cx18)
private def cx16 : List Row := (splitRow 20 :: cx18)
private def cx15 : List Row := (splitRow 24 :: cx19)
private def cx14 : List Row := ((splitRow 29).flip :: cx15)
private def cx13 : List Row := (splitRow 29 :: cx15)
private def cx12 : List Row := (splitRow 25 :: cx24)
private def cx11 : List Row := ((splitRow 20).flip :: cx12)
private def cx10 : List Row := ((splitRow 29).flip :: cx11)
private def cx9 : List Row := ((splitRow 19).flip :: cx10)
private def cx8 : List Row := ((splitRow 18).flip :: cx9)
private def cx7 : List Row := (splitRow 18 :: cx9)
private def cx6 : List Row := (splitRow 19 :: cx10)
private def cx5 : List Row := ((splitRow 27).flip :: cx6)
private def cx4 : List Row := (splitRow 27 :: cx6)
private def cx3 : List Row := (splitRow 29 :: cx11)
private def cx2 : List Row := (splitRow 20 :: cx12)
private def cx1 : List Row := ((splitRow 34).flip :: cx2)
private def cx0 : List Row := (splitRow 34 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 t7 = true := by decide +kernel
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 t10 = true := Bool.and_eq_true_iff.mpr ⟨v6,v9⟩
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v3,v10⟩
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v2,v11⟩
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 t16 = true := by decide +kernel
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v16,v17⟩
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v15,v18⟩
private theorem v20 : check cx20 t20 = true := by decide +kernel
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := Bool.and_eq_true_iff.mpr ⟨v20,v21⟩
private theorem v23 : check cx23 t23 = true := Bool.and_eq_true_iff.mpr ⟨v19,v22⟩
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v12,v23⟩
private theorem v25 : check cx25 t25 = true := by decide +kernel
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := Bool.and_eq_true_iff.mpr ⟨v25,v26⟩
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := by decide +kernel
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := Bool.and_eq_true_iff.mpr ⟨v29,v30⟩
private theorem v32 : check cx32 t32 = true := Bool.and_eq_true_iff.mpr ⟨v28,v31⟩
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v27,v32⟩
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v24,v33⟩
private theorem v35 : check cx35 t35 = true := by decide +kernel
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v35,v36⟩
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v37,v38⟩
private theorem v40 : check cx40 t40 = true := by decide +kernel
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v40,v41⟩
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v39,v42⟩
private theorem v44 : check cx44 t44 = true := by decide +kernel
private theorem v45 : check cx45 t45 = true := Bool.and_eq_true_iff.mpr ⟨v43,v44⟩
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v47,v48⟩
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v46,v49⟩
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v45,v50⟩
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := Bool.and_eq_true_iff.mpr ⟨v52,v53⟩
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v54,v55⟩
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v57,v58⟩
private theorem v60 : check cx60 t60 = true := Bool.and_eq_true_iff.mpr ⟨v56,v59⟩
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := by decide +kernel
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v61,v62⟩
private theorem v64 : check cx64 t64 = true := Bool.and_eq_true_iff.mpr ⟨v60,v63⟩
private theorem v65 : check cx65 t65 = true := Bool.and_eq_true_iff.mpr ⟨v51,v64⟩
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v34,v65⟩
theorem reject (x : List Int) (h : Holds (stage .c20).model.input x) : False := sound t66 v66 h
end Case20

end FleetHelpers.ElevenBroadCases
