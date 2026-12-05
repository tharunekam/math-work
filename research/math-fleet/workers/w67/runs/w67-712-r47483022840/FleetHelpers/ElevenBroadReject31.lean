import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case31
private def t0 := Certificate.leaf (weights 34 856865952547346973599177950622169248266892503489517280343247298225530289110140614893495101468348748341641706146670501413479011542132108443436092338294550074818005345336736696013244641483669233069453679597717262426875743701233336542042175651840)
private def t1 := Certificate.leaf (weights 36 481426876869881878413131572811289705059829122480508015571120471901296053947798428216080516498481141133511012794185098652308861923055601315749265462813979244589693466754707333975764087003940379603927196579106225017197062160373425617336809715399264189540270080)
private def t2 := Certificate.split 29 t0 t1
private def t3 := Certificate.leaf (weights 29 243337336682140921662765185355394079028883719033638555262415149334066544080418510198537572409166570726632719343226739233407745302347066501899431694167771014897786230214262409222774909512656176188690450628608)
private def t4 := Certificate.leaf (weights 32 2286318854866029584723579116160656355922925621396202025399200334221824306303081070595958509316249256336756569615754179281844365418896106023170621489875694726111863646555947700881754882924978033761099975264660422993409519086796800)
private def t5 := Certificate.leaf (weights 28 9721137765332524008047211272073728252519918681724866748152904766324456271531957242265360674622889044937064812255927813814819372688714125320422962036681702414618872742306583214633848900276739041665024)
private def t6 := Certificate.split 33 t4 t5
private def t7 := Certificate.split 29 t3 t6
private def t8 := Certificate.leaf (weights 27 1149660474180008937569047166735261864310725466138808675177666739019966366578155158868594634022055540137223387983912558040030128516828943402902073936317658096530406014525850168644223102475059200)
private def t9 := Certificate.leaf (weights 25 4084414371828797451965239548934123944836096709746749856443035718396978942499448912687683380816454863124678108349115962317343622902154529384519452177642779648961049611167816761344)
private def t10 := Certificate.split 29 t8 t9
private def t11 := Certificate.split 30 t7 t10
private def t12 := Certificate.split 34 t2 t11
private def t13 := Certificate.leaf (weights 32 2286226317422197747002191343231371772807015819895273358185962724783756499328285910408888351589745584355120540913383134459920132578053173800079020216552139965563054119510144363571891376646291236964313533754207485352623280591241216)
private def t14 := Certificate.leaf (weights 35 21535988569751116599215854671649238181422831594432628964282682864337868081241289663503015561341916682365136011071660762839120350255223606191127389278793605669141764312434569933625142480000684562802701109494520728066142374189328137981321080177346789376)
private def t15 := Certificate.split 18 t13 t14
private def t16 := Certificate.leaf (weights 27 579564214970433037139992809066470241086060010192937293000990481910039274026411271338504081480421344028477005224356528122684734032868204618519295802925837306106873294960240251764529827091070976)
private def t17 := Certificate.leaf (weights 31 91102032500672115749130859564203844500882824822439295539837367075308321211482584652099047750224895722288215451193582688356594215125492770907166892977359506213350774713032712555009839432532922088830554863031718611355975680)
private def t18 := Certificate.split 7 t16 t17
private def t19 := Certificate.leaf (weights 32 3044476866928183722286349406720856475868405578451305884777623205804505161623044120990318867633048105946179413256090224288057070131183384420905345421938810930546205433819124390754677748060427324563078043708123832669685612850216960)
private def t20 := Certificate.split 12 t18 t19
private def t21 := Certificate.leaf (weights 29 323620250748078120676193978400894030280178874548208374089938601090279537095633600421530982209402898962806533670878371711360373077509620360478613744966604070629990140588677772484583457279881632160179839582208)
private def t22 := Certificate.split 13 t20 t21
private def t23 := Certificate.leaf (weights 30 5429117849451713113141878706839357235759805151583653874650434162825564054243541148023740234783984990287542215043916155139277344124394133636176739758493809743774328793259170320819961063202596504975150920948359643136)
private def t24 := Certificate.split 25 t22 t23
private def t25 := Certificate.split 33 t15 t24
private def t26 := Certificate.leaf (weights 19 46869211252139632257782361290091468973942343543809137200809503433484513004676486737771752212962399771862693586466613429500152106721280)
private def t27 := Certificate.leaf (weights 29 323600645626848281661664506661787522875905516924506364057560584863685999567816208492126340243436965653633815461798371578664782760455072465392119943215834515332147526608023751075779903199074310519203167223808)
private def t28 := Certificate.split 30 t26 t27
private def t29 := Certificate.leaf (weights 27 579424980336592586490499715221397161403019508157494548159407766452578744020615913006880749564573753983798116233242131930617567047866433310243139079135302984006697754340708779358779116187828224)
private def t30 := Certificate.leaf (weights 32 3044384465141816607957812712434389011994957365378109215016280639175051569794518254705889263056532866523736105442957476871444887565370202786297117162892888091946666056759054215408311030237487144115773275241994605988450026829938688)
private def t31 := Certificate.split 27 t29 t30
private def t32 := Certificate.leaf (weights 35 17956124620607204177800243252496410454268468687660484817026150129922911362434308327651391529125191527196408142314745329508678944531252302477574044009463801304852769528781716702521706432921979944742277370949433848226357083806844906657571658169451585536)
private def t33 := Certificate.split 33 t31 t32
private def t34 := Certificate.split 11 t28 t33
private def t35 := Certificate.split 31 t25 t34
private def t36 := Certificate.split 32 t12 t35
private def t37 := Certificate.leaf (weights 35 9006467358626751519563739651272937256880438397230558420494207697822054746922259995691173396459248523994900036119297586954696256120993888689309899458261957007273214123654888091942404483197581173012118500089041176124550546975728778992159900115690078208)
private def t38 := Certificate.leaf (weights 31 91085482848720676937458581865287219236256945291150127690698450346983824703178970369675267023756422875503917549557726559665719373432689899671612271852472640014317458419262661130498007793581482425656963421451035548437200896)
private def t39 := Certificate.split 25 t37 t38
private def t40 := Certificate.leaf (weights 31 136264191880082536064451565668461445148569756073053756175558220201932662205954320224568794341706125314118994833570414720769378089188444925865907004356939845991039561053487272495329916866754148251446003257951422926609735680)
private def t41 := Certificate.split 32 t39 t40
private def t42 := Certificate.leaf (weights 31 91074451541564324885951506208074380846555464380222196125758057014668947518737562112207774316263959245359785886846163045558120265192698870894008798080919004433305464843397538765910629826307694742683289696528941320501215232)
private def t43 := Certificate.split 33 t41 t42
private def t44 := Certificate.leaf (weights 29 323600655193811763617765043932496914182952076221257161307455303477174581267894126901576845134911855618049369885313085278227542474249738422528726772209805126301205531592472508939772997159899401098704380297216)
private def t45 := Certificate.leaf (weights 30 5429117929323120940104676433775338007925651713087659703965899876696245774247791530425076509976190995181954133222551977778971461331735631047681810674170927815243297731962853313925675610816341107013793185519303147520)
private def t46 := Certificate.split 25 t44 t45
private def t47 := Certificate.leaf (weights 27 579424980324144033105935483794892909637003261236851654668718350120626274047332182984832072873989096336554737763468000558603401033863638156253311146943342693704264831175956771208431787978022912)
private def t48 := Certificate.leaf (weights 28 14505203498605220910695487147221793063492649268401268311118856581464472688181095115523059847142364316758988745744045107514460922543731520813938473594528551371356520798350377069831696473404239100522496)
private def t49 := Certificate.split 25 t47 t48
private def t50 := Certificate.leaf (weights 25 2058283662489263280616623264997989531702246969512922563493974235661902557633644320042008012403505121952382550644606952551122539656856485938745425060697246965628665126795100561408)
private def t51 := Certificate.split 30 t49 t50
private def t52 := Certificate.split 33 t46 t51
private def t53 := Certificate.leaf (weights 26 68520953645441120266461591126565750496753915085650844556391303933827538507872211655035916002582698680544269806287587227429676000310213747045454383303518402040217641842603557609881513984)
private def t54 := Certificate.leaf (weights 32 9108815996963284830821429460803677339687104430188514977583055185474142392232935123823095165172618365169686993530326417108606451360165482298147302598988282024541483965372505431316339839913632910371387371760480784348847650533113856)
private def t55 := Certificate.leaf (weights 32 3044291837467426714495269450857364038050752549579218115632241689245335284498246950905945540289511893070808689252638054665870695401777872632310641366909634931210218450899253020730208753434982435543293286656571054801028074354802688)
private def t56 := Certificate.split 30 t54 t55
private def t57 := Certificate.split 28 t53 t56
private def t58 := Certificate.split 31 t52 t57
private def t59 := Certificate.split 34 t43 t58
private def t60 := Certificate.split 35 t36 t59
private def cx60 : List Row := (stage .c31).model.input
private def cx59 : List Row := ((splitRow 35).flip :: cx60)
private def cx58 : List Row := ((splitRow 34).flip :: cx59)
private def cx57 : List Row := ((splitRow 31).flip :: cx58)
private def cx56 : List Row := ((splitRow 28).flip :: cx57)
private def cx55 : List Row := ((splitRow 30).flip :: cx56)
private def cx54 : List Row := (splitRow 30 :: cx56)
private def cx53 : List Row := (splitRow 28 :: cx57)
private def cx52 : List Row := (splitRow 31 :: cx58)
private def cx51 : List Row := ((splitRow 33).flip :: cx52)
private def cx50 : List Row := ((splitRow 30).flip :: cx51)
private def cx49 : List Row := (splitRow 30 :: cx51)
private def cx48 : List Row := ((splitRow 25).flip :: cx49)
private def cx47 : List Row := (splitRow 25 :: cx49)
private def cx46 : List Row := (splitRow 33 :: cx52)
private def cx45 : List Row := ((splitRow 25).flip :: cx46)
private def cx44 : List Row := (splitRow 25 :: cx46)
private def cx43 : List Row := (splitRow 34 :: cx59)
private def cx42 : List Row := ((splitRow 33).flip :: cx43)
private def cx41 : List Row := (splitRow 33 :: cx43)
private def cx40 : List Row := ((splitRow 32).flip :: cx41)
private def cx39 : List Row := (splitRow 32 :: cx41)
private def cx38 : List Row := ((splitRow 25).flip :: cx39)
private def cx37 : List Row := (splitRow 25 :: cx39)
private def cx36 : List Row := (splitRow 35 :: cx60)
private def cx35 : List Row := ((splitRow 32).flip :: cx36)
private def cx34 : List Row := ((splitRow 31).flip :: cx35)
private def cx33 : List Row := ((splitRow 11).flip :: cx34)
private def cx32 : List Row := ((splitRow 33).flip :: cx33)
private def cx31 : List Row := (splitRow 33 :: cx33)
private def cx30 : List Row := ((splitRow 27).flip :: cx31)
private def cx29 : List Row := (splitRow 27 :: cx31)
private def cx28 : List Row := (splitRow 11 :: cx34)
private def cx27 : List Row := ((splitRow 30).flip :: cx28)
private def cx26 : List Row := (splitRow 30 :: cx28)
private def cx25 : List Row := (splitRow 31 :: cx35)
private def cx24 : List Row := ((splitRow 33).flip :: cx25)
private def cx23 : List Row := ((splitRow 25).flip :: cx24)
private def cx22 : List Row := (splitRow 25 :: cx24)
private def cx21 : List Row := ((splitRow 13).flip :: cx22)
private def cx20 : List Row := (splitRow 13 :: cx22)
private def cx19 : List Row := ((splitRow 12).flip :: cx20)
private def cx18 : List Row := (splitRow 12 :: cx20)
private def cx17 : List Row := ((splitRow 7).flip :: cx18)
private def cx16 : List Row := (splitRow 7 :: cx18)
private def cx15 : List Row := (splitRow 33 :: cx25)
private def cx14 : List Row := ((splitRow 18).flip :: cx15)
private def cx13 : List Row := (splitRow 18 :: cx15)
private def cx12 : List Row := (splitRow 32 :: cx36)
private def cx11 : List Row := ((splitRow 34).flip :: cx12)
private def cx10 : List Row := ((splitRow 30).flip :: cx11)
private def cx9 : List Row := ((splitRow 29).flip :: cx10)
private def cx8 : List Row := (splitRow 29 :: cx10)
private def cx7 : List Row := (splitRow 30 :: cx11)
private def cx6 : List Row := ((splitRow 29).flip :: cx7)
private def cx5 : List Row := ((splitRow 33).flip :: cx6)
private def cx4 : List Row := (splitRow 33 :: cx6)
private def cx3 : List Row := (splitRow 29 :: cx7)
private def cx2 : List Row := (splitRow 34 :: cx12)
private def cx1 : List Row := ((splitRow 29).flip :: cx2)
private def cx0 : List Row := (splitRow 29 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v3,v6⟩
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := Bool.and_eq_true_iff.mpr ⟨v8,v9⟩
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v7,v10⟩
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v2,v11⟩
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 t16 = true := by decide +kernel
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v16,v17⟩
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v18,v19⟩
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := Bool.and_eq_true_iff.mpr ⟨v20,v21⟩
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v22,v23⟩
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v15,v24⟩
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := Bool.and_eq_true_iff.mpr ⟨v26,v27⟩
private theorem v29 : check cx29 t29 = true := by decide +kernel
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := Bool.and_eq_true_iff.mpr ⟨v29,v30⟩
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v31,v32⟩
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v28,v33⟩
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v25,v34⟩
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v12,v35⟩
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v37,v38⟩
private theorem v40 : check cx40 t40 = true := by decide +kernel
private theorem v41 : check cx41 t41 = true := Bool.and_eq_true_iff.mpr ⟨v39,v40⟩
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v41,v42⟩
private theorem v44 : check cx44 t44 = true := by decide +kernel
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := Bool.and_eq_true_iff.mpr ⟨v44,v45⟩
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v47,v48⟩
private theorem v50 : check cx50 t50 = true := by decide +kernel
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v49,v50⟩
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v46,v51⟩
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v54,v55⟩
private theorem v57 : check cx57 t57 = true := Bool.and_eq_true_iff.mpr ⟨v53,v56⟩
private theorem v58 : check cx58 t58 = true := Bool.and_eq_true_iff.mpr ⟨v52,v57⟩
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v43,v58⟩
private theorem v60 : check cx60 t60 = true := Bool.and_eq_true_iff.mpr ⟨v36,v59⟩
theorem reject (x : List Int) (h : Holds (stage .c31).model.input x) : False := sound t60 v60 h
end Case31

end FleetHelpers.ElevenBroadCases
