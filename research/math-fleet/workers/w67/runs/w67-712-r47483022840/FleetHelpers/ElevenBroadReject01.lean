import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case1
private def t0 := Certificate.leaf (weights 27 3143848525717084388269760211554972953167560990030483236077608957887180433135912561869242449132084882249945835978134138480424223597960041158573302658150707708031412372502402719140240326326829056)
private def t1 := Certificate.leaf (weights 28 76666525004423215439451905208422448015663470857523917174331074290551242808511511120926527975372110192758116944809326108544001094293764249208955310048823426783938907561120720385632690665849078826418176)
private def t2 := Certificate.leaf (weights 27 1147850389818629646673385176085148041571834771323603435940264947138028403546955115589843851240384230628276668907013308683119848613238235688977355101941641474185778468782367239162341114349895680)
private def t3 := Certificate.split 25 t1 t2
private def t4 := Certificate.split 26 t0 t3
private def t5 := Certificate.leaf (weights 20 1543456613909073588368401334697796800833462213845188795465160587072156968255008824765186865234686391730475004397802731621045326871714791960576)
private def t6 := Certificate.leaf (weights 28 105369750847006685613404352892127782506533951571470288835483674490446682566770059327081240537465064093993242184015864555382641141855056095405959930112423048459391738150118622040909454571647757451354112)
private def t7 := Certificate.split 17 t5 t6
private def t8 := Certificate.split 22 t4 t7
private def t9 := Certificate.leaf (weights 28 86234657896104695478614503174378952755430495031045055109181627788314438265066661929081533326448013831416534313772102477121014021660329169557057879418318578947932062454805722509074244646214849859276800)
private def t10 := Certificate.leaf (weights 27 2858835340794990816586315321237604041326653586215728260515291705481956966587830318627982118705946932900708010376920806542123100556570930779366606721914440683773854124277327268200874015474122752)
private def t11 := Certificate.leaf (weights 24 122314719135138074585238693099750149010500207341991390323940625611905503841528681053868976955868618112936242479800808098492308712317919773752927531658193114466210847662080)
private def t12 := Certificate.split 16 t10 t11
private def t13 := Certificate.split 17 t9 t12
private def t14 := Certificate.leaf (weights 28 47963296594631473078432976422141556167475778302723474501941883190303866442566454590805173387802299295791903563859931690744060438599304627746049744764614114010114079097267044529401563637850922503180288)
private def t15 := Certificate.leaf (weights 21 25901148498258850034615847057632532104903300411853141501734829781561884886784588702473809801138654048700061124204530642112102592308273587267756367872)
private def t16 := Certificate.split 17 t14 t15
private def t17 := Certificate.leaf (weights 25 4077983781154624085164616503895700171782628138834331435242594129151622526742287759409756148245858336192252741690909234343167457258767174578390396562171127727280257907131200585728)
private def t18 := Certificate.split 19 t16 t17
private def t19 := Certificate.split 20 t13 t18
private def t20 := Certificate.leaf (weights 29 483617765297421758727228543572349406265232337911752701903271327304766027703477421450460488749494934622248542537252788830007049834937305636758101005664744415552600681197082809700486954325102429584124735946752)
private def t21 := Certificate.leaf (weights 22 434496788744272768137868485744340392514666550737259317395644604939612053669826637145554277206657544380560452103971112056954202356419182370942618534737354752)
private def t22 := Certificate.split 17 t20 t21
private def t23 := Certificate.leaf (weights 24 243052032641832833920137612259532005363042246699881952823457875315985873211856047225439496270408375482452929267868389975244974744354959424066554263502018755022302721622016)
private def t24 := Certificate.split 20 t22 t23
private def t25 := Certificate.split 26 t19 t24
private def t26 := Certificate.split 21 t8 t25
private def t27 := Certificate.leaf (weights 26 102405900820613882221387488791888692327357261499146554418878594101198568126831075590743469268050329126476219725268228840435227016743948241097112816965301110679122255846127335612010749952)
private def t28 := Certificate.leaf (weights 27 1147780755557162091763564641259084251047231125960535818251255484354609225393477024533862804590163170078678446827144991392095670060193177993372003844227781036321286872072843921843339839550799872)
private def t29 := Certificate.split 6 t27 t28
private def t30 := Certificate.leaf (weights 28 47962128895334037961316334250987038707415798913626633675052617909537037860153769641454537907760163770638126329671654581544857484607111737239554485981507443083877901038982239675560735908648305446412288)
private def t31 := Certificate.leaf (weights 28 19258901626500434647236278646808725139860170109311072586729660236626987561236848383347720211361824712143412564317896162870365092106589537885505751391118437456521417816652606697333752154317479900889088)
private def t32 := Certificate.leaf (weights 19 92019364566407269698383203355831116590775919547692880955369808629931942150216284025838077150740680044224900338373768656176231219208192)
private def t33 := Certificate.split 18 t31 t32
private def t34 := Certificate.split 24 t30 t33
private def t35 := Certificate.leaf (weights 26 68413064215261556860001026903042088015760168940513622039885722694900353478837432389361973439528345190962819931107989732394159306936062545843630061249490125718022573068696234747823669248)
private def t36 := Certificate.split 19 t34 t35
private def t37 := Certificate.split 21 t29 t36
private def t38 := Certificate.leaf (weights 27 2288460578275105243121667546002657230677346914516643097183868626239738038148967027176425491247946048800199035666584551193125814701624376240141567214513541079033943987635378466784037904744251392)
private def t39 := Certificate.leaf (weights 23 14487908976440388019766560347632410525843896106416952318925562287435115765939048841870081449144474159128943430012184550951037202950851699678883567807722633983705088)
private def t40 := Certificate.split 21 t38 t39
private def t41 := Certificate.leaf (weights 21 25894905000600006031891523651491147129078165569434456609679644710005720057734427547811298234378202315238518261904112020290573583131789374608501645312)
private def t42 := Certificate.split 22 t40 t41
private def t43 := Certificate.leaf (weights 29 563881093379561463143374405744945474190069818281924088253773915067276694846428658151371497035387768487742612194661850869483113597419489839434296300445148225446831942071240669630487624442637473169077329473536)
private def t44 := Certificate.leaf (weights 25 10156376029851539594773417881024329414821990442486274130521927054211720500850311370552193471675297332035618529612626483479543730210519660015628994613008735674460374976429123739648)
private def t45 := Certificate.split 18 t43 t44
private def t46 := Certificate.leaf (weights 22 649021741196718446477918779606354028607228403386448445461940017496720424217923463507848679763518903980257462930353518562914955271234255979717962051639844864)
private def t47 := Certificate.leaf (weights 18 2777096288957797942966962070110989496011387400901693607988749020423035436148965074321588977616564882804378348022389715127771136)
private def t48 := Certificate.leaf (weights 26 34428532719438758598292513728367680919590942532291735423644102045132381551423769163745633528170987962859466588481493473076735737849850212771861801168374156129214799087454554392543371264)
private def t49 := Certificate.split 5 t47 t48
private def t50 := Certificate.split 9 t46 t49
private def t51 := Certificate.split 6 t45 t50
private def t52 := Certificate.split 10 t42 t51
private def t53 := Certificate.split 13 t37 t52
private def t54 := Certificate.split 11 t26 t53
private def t55 := Certificate.leaf (weights 28 95800450256236758443522864377791735415332090772457217354357713295050402140734911104400979377173727019682014385051214457209419343014957568561833035215371900731661842812938428781526695306187903233785856)
private def t56 := Certificate.leaf (weights 27 2288390960943660187277501430177446419065644992955149736212357093396771933508285435480586047744130078243942569411075403743891224282197237763030732932968823035610032284367887064291624536814665728)
private def t57 := Certificate.leaf (weights 27 2288390960951961246276863044318455449765017746047586797781189715038102004898919349405587241361729483865745845628312125929417655508211208722795337356983707852543769404182908323996431671124590592)
private def t58 := Certificate.split 20 t56 t57
private def t59 := Certificate.split 21 t55 t58
private def t60 := Certificate.leaf (weights 21 25898027511296009529805333963301171165742120222348889613228820428740915831313040970855092727401514953386782368150434278572367018626822115295223627776)
private def t61 := Certificate.leaf (weights 27 2288460578275103217238590701850871861037930090238330199786845189405648515852150694507962888318521676555633050239988280899075530109189000706351740346935821197585746851096690625452979919406530560)
private def t62 := Certificate.split 21 t60 t61
private def t63 := Certificate.leaf (weights 21 25898026748778180552918148917196087519912776632018960031005816303764063003583002340685747644466285651020603132329137367193385120779282700569245917184)
private def t64 := Certificate.leaf (weights 27 1718155467079501326649075735273886655523577029313362674125187674510481285306662655569037356354449944789029210220805567282263777865498966826225654129567761815622640483343705616779455349391384576)
private def t65 := Certificate.split 21 t63 t64
private def t66 := Certificate.split 9 t62 t65
private def t67 := Certificate.leaf (weights 29 644124802001119967526975399944807595732318798406498927248150536506843609529532136951349945895390016022797554436645919250270010791410800611831527970487648609722824768290954199371052513117235870562207418843136)
private def t68 := Certificate.leaf (weights 23 7288767781811426307182969307322903396201552096478468316133172251934635773596303301706126903724931544375080016827629458502944690352498307560203101488928547959480320)
private def t69 := Certificate.split 24 t67 t68
private def t70 := Certificate.split 25 t66 t69
private def t71 := Certificate.split 13 t59 t70
private def t72 := Certificate.leaf (weights 27 3428931633997397238287149232874875754680419052253338826281354282443323997223635462934823988369066413861819433943054365132173022765905033940234573663054598104858259447296873222737785851394170880)
private def t73 := Certificate.leaf (weights 29 1928318063489874514117820361519308736696629732562171580414082080090193271386290936603445474242706566120669340949585431369678043526807797475288454719410603534573114863643639522050533650412777986352950521462784)
private def t74 := Certificate.split 25 t72 t73
private def t75 := Certificate.leaf (weights 23 14486151373452583650554487857285230254247691273640896932929459673599727108878678318931450166267925246415258002599761781329463914489293766817503168918807026941870080)
private def t76 := Certificate.leaf (weights 25 6103867341316588166345138230052485735896663294960040506540755831596110399143851873840193012983769972862599833595636054549699647194338812319907209291077496705648377969610693050368)
private def t77 := Certificate.leaf (weights 23 10888777940753443873987219039467832247089877694666322515512470500337607925929918847049014151792083982526270609660788774830282261824803772679464304641507848680914944)
private def t78 := Certificate.leaf (weights 27 5139986168245968522542339282797460196947637570358350490681190704636184580790222860329855590650137066145297211917108328489457518194469810956525223438092450009986966842900370760281612470305497088)
private def t79 := Certificate.split 12 t77 t78
private def t80 := Certificate.split 5 t76 t79
private def t81 := Certificate.split 10 t75 t80
private def t82 := Certificate.split 4 t74 t81
private def t83 := Certificate.split 26 t71 t82
private def t84 := Certificate.split 27 t54 t83
private def cx84 : List Row := (stage .c1).model.input
private def cx83 : List Row := ((splitRow 27).flip :: cx84)
private def cx82 : List Row := ((splitRow 26).flip :: cx83)
private def cx81 : List Row := ((splitRow 4).flip :: cx82)
private def cx80 : List Row := ((splitRow 10).flip :: cx81)
private def cx79 : List Row := ((splitRow 5).flip :: cx80)
private def cx78 : List Row := ((splitRow 12).flip :: cx79)
private def cx77 : List Row := (splitRow 12 :: cx79)
private def cx76 : List Row := (splitRow 5 :: cx80)
private def cx75 : List Row := (splitRow 10 :: cx81)
private def cx74 : List Row := (splitRow 4 :: cx82)
private def cx73 : List Row := ((splitRow 25).flip :: cx74)
private def cx72 : List Row := (splitRow 25 :: cx74)
private def cx71 : List Row := (splitRow 26 :: cx83)
private def cx70 : List Row := ((splitRow 13).flip :: cx71)
private def cx69 : List Row := ((splitRow 25).flip :: cx70)
private def cx68 : List Row := ((splitRow 24).flip :: cx69)
private def cx67 : List Row := (splitRow 24 :: cx69)
private def cx66 : List Row := (splitRow 25 :: cx70)
private def cx65 : List Row := ((splitRow 9).flip :: cx66)
private def cx64 : List Row := ((splitRow 21).flip :: cx65)
private def cx63 : List Row := (splitRow 21 :: cx65)
private def cx62 : List Row := (splitRow 9 :: cx66)
private def cx61 : List Row := ((splitRow 21).flip :: cx62)
private def cx60 : List Row := (splitRow 21 :: cx62)
private def cx59 : List Row := (splitRow 13 :: cx71)
private def cx58 : List Row := ((splitRow 21).flip :: cx59)
private def cx57 : List Row := ((splitRow 20).flip :: cx58)
private def cx56 : List Row := (splitRow 20 :: cx58)
private def cx55 : List Row := (splitRow 21 :: cx59)
private def cx54 : List Row := (splitRow 27 :: cx84)
private def cx53 : List Row := ((splitRow 11).flip :: cx54)
private def cx52 : List Row := ((splitRow 13).flip :: cx53)
private def cx51 : List Row := ((splitRow 10).flip :: cx52)
private def cx50 : List Row := ((splitRow 6).flip :: cx51)
private def cx49 : List Row := ((splitRow 9).flip :: cx50)
private def cx48 : List Row := ((splitRow 5).flip :: cx49)
private def cx47 : List Row := (splitRow 5 :: cx49)
private def cx46 : List Row := (splitRow 9 :: cx50)
private def cx45 : List Row := (splitRow 6 :: cx51)
private def cx44 : List Row := ((splitRow 18).flip :: cx45)
private def cx43 : List Row := (splitRow 18 :: cx45)
private def cx42 : List Row := (splitRow 10 :: cx52)
private def cx41 : List Row := ((splitRow 22).flip :: cx42)
private def cx40 : List Row := (splitRow 22 :: cx42)
private def cx39 : List Row := ((splitRow 21).flip :: cx40)
private def cx38 : List Row := (splitRow 21 :: cx40)
private def cx37 : List Row := (splitRow 13 :: cx53)
private def cx36 : List Row := ((splitRow 21).flip :: cx37)
private def cx35 : List Row := ((splitRow 19).flip :: cx36)
private def cx34 : List Row := (splitRow 19 :: cx36)
private def cx33 : List Row := ((splitRow 24).flip :: cx34)
private def cx32 : List Row := ((splitRow 18).flip :: cx33)
private def cx31 : List Row := (splitRow 18 :: cx33)
private def cx30 : List Row := (splitRow 24 :: cx34)
private def cx29 : List Row := (splitRow 21 :: cx37)
private def cx28 : List Row := ((splitRow 6).flip :: cx29)
private def cx27 : List Row := (splitRow 6 :: cx29)
private def cx26 : List Row := (splitRow 11 :: cx54)
private def cx25 : List Row := ((splitRow 21).flip :: cx26)
private def cx24 : List Row := ((splitRow 26).flip :: cx25)
private def cx23 : List Row := ((splitRow 20).flip :: cx24)
private def cx22 : List Row := (splitRow 20 :: cx24)
private def cx21 : List Row := ((splitRow 17).flip :: cx22)
private def cx20 : List Row := (splitRow 17 :: cx22)
private def cx19 : List Row := (splitRow 26 :: cx25)
private def cx18 : List Row := ((splitRow 20).flip :: cx19)
private def cx17 : List Row := ((splitRow 19).flip :: cx18)
private def cx16 : List Row := (splitRow 19 :: cx18)
private def cx15 : List Row := ((splitRow 17).flip :: cx16)
private def cx14 : List Row := (splitRow 17 :: cx16)
private def cx13 : List Row := (splitRow 20 :: cx19)
private def cx12 : List Row := ((splitRow 17).flip :: cx13)
private def cx11 : List Row := ((splitRow 16).flip :: cx12)
private def cx10 : List Row := (splitRow 16 :: cx12)
private def cx9 : List Row := (splitRow 17 :: cx13)
private def cx8 : List Row := (splitRow 21 :: cx26)
private def cx7 : List Row := ((splitRow 22).flip :: cx8)
private def cx6 : List Row := ((splitRow 17).flip :: cx7)
private def cx5 : List Row := (splitRow 17 :: cx7)
private def cx4 : List Row := (splitRow 22 :: cx8)
private def cx3 : List Row := ((splitRow 26).flip :: cx4)
private def cx2 : List Row := ((splitRow 25).flip :: cx3)
private def cx1 : List Row := (splitRow 25 :: cx3)
private def cx0 : List Row := (splitRow 26 :: cx4)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := by decide +kernel
private theorem v3 : check cx3 t3 = true := Bool.and_eq_true_iff.mpr ⟨v1,v2⟩
private theorem v4 : check cx4 t4 = true := Bool.and_eq_true_iff.mpr ⟨v0,v3⟩
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := by decide +kernel
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 t8 = true := Bool.and_eq_true_iff.mpr ⟨v4,v7⟩
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v10,v11⟩
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v9,v12⟩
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
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v22,v23⟩
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v19,v24⟩
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v8,v25⟩
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v27,v28⟩
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v31,v32⟩
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v30,v33⟩
private theorem v35 : check cx35 t35 = true := by decide +kernel
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v34,v35⟩
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v29,v36⟩
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v38,v39⟩
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v40,v41⟩
private theorem v43 : check cx43 t43 = true := by decide +kernel
private theorem v44 : check cx44 t44 = true := by decide +kernel
private theorem v45 : check cx45 t45 = true := Bool.and_eq_true_iff.mpr ⟨v43,v44⟩
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v47,v48⟩
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v46,v49⟩
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v45,v50⟩
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v42,v51⟩
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v37,v52⟩
private theorem v54 : check cx54 t54 = true := Bool.and_eq_true_iff.mpr ⟨v26,v53⟩
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := by decide +kernel
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := Bool.and_eq_true_iff.mpr ⟨v56,v57⟩
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v55,v58⟩
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := Bool.and_eq_true_iff.mpr ⟨v60,v61⟩
private theorem v63 : check cx63 t63 = true := by decide +kernel
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := Bool.and_eq_true_iff.mpr ⟨v63,v64⟩
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v62,v65⟩
private theorem v67 : check cx67 t67 = true := by decide +kernel
private theorem v68 : check cx68 t68 = true := by decide +kernel
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v67,v68⟩
private theorem v70 : check cx70 t70 = true := Bool.and_eq_true_iff.mpr ⟨v66,v69⟩
private theorem v71 : check cx71 t71 = true := Bool.and_eq_true_iff.mpr ⟨v59,v70⟩
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := by decide +kernel
private theorem v74 : check cx74 t74 = true := Bool.and_eq_true_iff.mpr ⟨v72,v73⟩
private theorem v75 : check cx75 t75 = true := by decide +kernel
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := by decide +kernel
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := Bool.and_eq_true_iff.mpr ⟨v77,v78⟩
private theorem v80 : check cx80 t80 = true := Bool.and_eq_true_iff.mpr ⟨v76,v79⟩
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v75,v80⟩
private theorem v82 : check cx82 t82 = true := Bool.and_eq_true_iff.mpr ⟨v74,v81⟩
private theorem v83 : check cx83 t83 = true := Bool.and_eq_true_iff.mpr ⟨v71,v82⟩
private theorem v84 : check cx84 t84 = true := Bool.and_eq_true_iff.mpr ⟨v54,v83⟩
theorem reject (x : List Int) (h : Holds (stage .c1).model.input x) : False := sound t84 v84 h
end Case1

end FleetHelpers.ElevenBroadCases
