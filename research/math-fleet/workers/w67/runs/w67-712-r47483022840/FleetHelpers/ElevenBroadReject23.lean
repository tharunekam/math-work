import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case23
private def t0 := Certificate.leaf (weights 21 13195631895123488766973176905382139014133984597006567419198268823992806715946946434660063271445684623896704284880082554272467599306049304370475966464)
private def t1 := Certificate.leaf (weights 30 5429446688071709632755797771312819103631536328123990500053758684174079382918686435349371927357351796231948715070962621180781460743755793472183459100612823352515635039580520625070387128665584781118919902541041909760)
private def t2 := Certificate.split 25 t0 t1
private def t3 := Certificate.leaf (weights 33 25639837815844365849122540664098249982745240020493930441944953265749918545227876587921663417698858267547810107801653437515160310360291706989682714134744159975422495829266119849783268041303770283999886118482356723717779705653404178079744)
private def t4 := Certificate.leaf (weights 27 579424980336593594361945762454230482560883864838742246877035945975172412632111270227946168539219557411838723504972571371223173915280012478786486239038913004382334939018799687982941440101588992)
private def t5 := Certificate.split 25 t3 t4
private def t6 := Certificate.split 29 t2 t5
private def t7 := Certificate.leaf (weights 29 323581059637210007964278935405934121254567996427777733495558873714951816875251757907569603532652891624075922990278412123616390435329483113979833322630835646731345042879009922854942935111939830628478458281984)
private def t8 := Certificate.split 33 t6 t7
private def t9 := Certificate.leaf (weights 28 28857400982392304807882147653577807578973551155631388285455215331928276382740363278096360944117369934605073237166347382242973889846877843369828355712625005495004364884472431454141142032395844915855360)
private def t10 := Certificate.leaf (weights 36 421381387466363008305870027229085406505360169723241519740528806453218975403502452947894132450160248557231454926416957786303765152014974917668868197202314553630327985713911774118750299645989098297573700446251626572283591267577020480148719233911083120254312448)
private def t11 := Certificate.split 29 t9 t10
private def t12 := Certificate.leaf (weights 27 579424980286799409514017102966644429973072169109002507725985405401977170548127138225815389040595049951417186141015036421424380997142137859447582401296369550017912328464271523485479288826781696)
private def t13 := Certificate.leaf (weights 28 9721137765750227934461626137617888614616145096737459514356514547847020293904300459510374291226445589793316533342702450942317124687429085172866803042505758073793119241521378703672710854974621502939136)
private def t14 := Certificate.split 31 t12 t13
private def t15 := Certificate.split 15 t11 t14
private def t16 := Certificate.leaf (weights 18 2793622687744132054552279980092458007794879519548794602749341318644082508031156420044398348694481558334196390634309463039819776)
private def t17 := Certificate.leaf (weights 30 10815497574284426150177622959857842002617816848993346971107961062748562351336668552180063481047663853015815149106038171512083615293723984541195623204968857239178489982804687189896019034790121644006172173515802836992)
private def t18 := Certificate.split 31 t16 t17
private def t19 := Certificate.split 33 t15 t18
private def t20 := Certificate.split 35 t8 t19
private def t21 := Certificate.leaf (weights 25 2058530993170838745697225924481502362380482577909126279691996766043643475562609330623534300606446857851108874108288920924641751290857224230801948867859939796779881393700728750080)
private def t22 := Certificate.leaf (weights 36 241200980000431579422191043705799992927591951605735171269179085956051617678583438523425805460395742992977150241794169354557411716889313351738733146337118468694461227051309400398607035377685648087031480243519305814750640168507798555264413058509085812600111104)
private def t23 := Certificate.split 9 t21 t22
private def t24 := Certificate.leaf (weights 30 5429446607906368821168806004593679669959670432077087047257062685603747268864818858831487526021855425676221691267351985255988656664915487314973764817646501820878171498801849731871113395003528317395453321405058260992)
private def t25 := Certificate.leaf (weights 34 1817112137483211916294739853812133089429821664632706279732428466001167201890893502225162553230272418341960063712741484548985485240425521798198982240512230642888295823942224557482505396898188602769497214736489291657558937449274181909917410070528)
private def t26 := Certificate.split 32 t24 t25
private def t27 := Certificate.split 35 t23 t26
private def t28 := Certificate.leaf (weights 25 2058531053480527339232091621300612843384178414981651893737592099819895805683506860418163564874828409138127703640246145923305906546073958628339821343103989631453269563808260571136)
private def t29 := Certificate.leaf (weights 33 25639837060647524632128084029015305558396239958692577485365761743839380991061626892881542641760647755006968874673351334333217640461096430627397370530126078825568998989391022139054369439529621889931258293094110045217793358683912808710144)
private def t30 := Certificate.split 7 t28 t29
private def t31 := Certificate.leaf (weights 18 2794283743555314278365653138647062926958626275952389603511581766199883194815601361789808264395469227951647088034708699113070592)
private def t32 := Certificate.leaf (weights 29 323620250742238196964157846193794817432317980675590822071906095602214195600533434969108184347117980138205464552589320054420871997605984936411891731668075382148454272301575176982157335176340902092576271646720)
private def t33 := Certificate.split 12 t31 t32
private def t34 := Certificate.split 13 t30 t33
private def t35 := Certificate.split 14 t27 t34
private def t36 := Certificate.leaf (weights 31 91085484194986708926466889820768610889483828102739175468084251466350911656371097803810043928600928731669376642789909917377411693436327902290674437923983843726305653416327662766576343955160327857577387214058144572517670912)
private def t37 := Certificate.leaf (weights 35 17956561508938893400334996014338267839335170821601033429934708635635640899906486038949774711858302008400776799612376542268024477850418769156969394290256167291909394208588842912800560162617929920337529717523251969978400995998070469985027653537242316800)
private def t38 := Certificate.leaf (weights 29 163093628066420915646228289045928879225353336427395012732246353541866188400029990654240285352593937815668167642373921829284255958615531132993762931000902182557269046950965300902475308323602961791967320612864)
private def t39 := Certificate.split 14 t37 t38
private def t40 := Certificate.split 28 t36 t39
private def t41 := Certificate.leaf (weights 22 435858519271496798697835683286250705783917594365113715908165203216967840880770033755287665918132845460026520582253078560655675690204141130437394689228300288)
private def t42 := Certificate.leaf (weights 30 21588913096746803249334238081197066198150718830641323570629773613110303272148341659154374913757041288806404716953631838154046552129069980373754430875632411318583850693756524713492452233307006878082201205244631744512)
private def t43 := Certificate.leaf (weights 26 34540568630690568002431672675956692348919718701824890382877808769914568439936141660033938877357863660026118902320768287922545025448389982224686813130658127502819053891679082220762439680)
private def t44 := Certificate.split 32 t42 t43
private def t45 := Certificate.leaf (weights 29 323620241174106730697267376095924533005377817592724104026947400137473359524303515748116136589253089823390105403690510977300395914555927307516215900359159900327112196082009208990058440386580384743386419052544)
private def t46 := Certificate.split 14 t44 t45
private def t47 := Certificate.split 35 t41 t46
private def t48 := Certificate.split 31 t40 t47
private def t49 := Certificate.split 33 t35 t48
private def t50 := Certificate.split 34 t20 t49
private def t51 := Certificate.leaf (weights 30 5428789171181989003253495684018610721054060213584150066754506266250324000540770093912075492474130793061415704872845337737987251207848359082535164343189249675004848777084455777132945743843937710783341718041641635840)
private def t52 := Certificate.leaf (weights 27 1149590822922128641330956709860694325041936090044951404501097662421679097830508227042979872186436377702370381958936692342602539110338841936713061064860352208463774858503430013606382621914316800)
private def t53 := Certificate.split 14 t51 t52
private def t54 := Certificate.leaf (weights 33 51073189205210101748027301951774379818330041367609495252274810753765602822599737981302192316900749645143045304845821720279386401346686830211750393427708345595790568417293268872344975077753561854939762176716750765678509290050668225183744)
private def t55 := Certificate.leaf (weights 31 271822391019576052916515821406111965510781291859362094371713724266443393111474461648029588492838315328794573564385368767364951488739497359852299478817939731432196677850966276987030531000946927385039874207902684148939161600)
private def t56 := Certificate.leaf (weights 25 2058778383837770735649436714932117877242902804006960960859416645628824998796382087804239151895180626125842711647409685260184620877028024480997709027540899091245800363299407167488)
private def t57 := Certificate.leaf (weights 33 25641390337268009186017413006306342583792528356715674537210338346113262841492225288542601484420113180467717162067929260810943642590089183633287827023078423265511301646912950531829105519757858917562125122390268244083200985163570511626240)
private def t58 := Certificate.split 20 t56 t57
private def t59 := Certificate.leaf (weights 30 2736257106635692350503161915471906908406623101778048502507077735884740039470783100529335984525299008277993570002846389446367048823125864164991159888050087876417063935083844985016520637436903084248857790084603191296)
private def t60 := Certificate.split 23 t58 t59
private def t61 := Certificate.split 24 t55 t60
private def t62 := Certificate.split 25 t54 t61
private def t63 := Certificate.split 29 t53 t62
private def t64 := Certificate.leaf (weights 32 1528160887905366692447113280053767207900458904183995100700178264601762212783740689282122964644134377010895862874718312520342065816411238689856186189121307362857936962564155210788393829195090795222760667094642195728245942848077824)
private def t65 := Certificate.leaf (weights 30 5429118009978321439097644441561329898366879337262686944667195258703962637226329987266322372287385939766705718720635715849660363105044562674975270148953694037473174483433532386756922869919664771396199300423569391616)
private def t66 := Certificate.split 25 t64 t65
private def t67 := Certificate.leaf (weights 18 2793622689044398259033297374145502141663252097430970325430779841751312958293248935669220503752646050277039417949210954094886912)
private def t68 := Certificate.leaf (weights 31 181453930874965024523690268165085869440443459650206963644264839925498177555335899399248890464864198311553193485975998431582348873424142472899266025018164793717520805412731169700784232764123670970456142525945403669538177024)
private def t69 := Certificate.split 31 t67 t68
private def t70 := Certificate.split 33 t66 t69
private def t71 := Certificate.leaf (weights 33 38354959857742668039271624685624167685643106436432970695416342169850791427008325334329405984494457904362623361949254948409438910931412399172601368413561039288226440757617563066779120645650279912943029954430032328058489050352418641997824)
private def t72 := Certificate.leaf (weights 33 63792969179215126391038681250613192850877676639910777219255586303336640968980421103719983351493321362879942385918351079629799419000856445653322712949829125904294499635510271426963398388846585206145465688363641075552319135522928017383424)
private def t73 := Certificate.leaf (weights 29 484127253965653023570525756951277591272151628352931968270266969272799759144458773670578763149279141045618715044671960727200869201652847852329389828493798366874338821001804401154478291899629399805436962562048)
private def t74 := Certificate.split 31 t72 t73
private def t75 := Certificate.split 33 t71 t74
private def t76 := Certificate.split 28 t70 t75
private def t77 := Certificate.split 35 t63 t76
private def t78 := Certificate.split 30 t50 t77
private def cx78 : List Row := (stage .c23).model.input
private def cx77 : List Row := ((splitRow 30).flip :: cx78)
private def cx76 : List Row := ((splitRow 35).flip :: cx77)
private def cx75 : List Row := ((splitRow 28).flip :: cx76)
private def cx74 : List Row := ((splitRow 33).flip :: cx75)
private def cx73 : List Row := ((splitRow 31).flip :: cx74)
private def cx72 : List Row := (splitRow 31 :: cx74)
private def cx71 : List Row := (splitRow 33 :: cx75)
private def cx70 : List Row := (splitRow 28 :: cx76)
private def cx69 : List Row := ((splitRow 33).flip :: cx70)
private def cx68 : List Row := ((splitRow 31).flip :: cx69)
private def cx67 : List Row := (splitRow 31 :: cx69)
private def cx66 : List Row := (splitRow 33 :: cx70)
private def cx65 : List Row := ((splitRow 25).flip :: cx66)
private def cx64 : List Row := (splitRow 25 :: cx66)
private def cx63 : List Row := (splitRow 35 :: cx77)
private def cx62 : List Row := ((splitRow 29).flip :: cx63)
private def cx61 : List Row := ((splitRow 25).flip :: cx62)
private def cx60 : List Row := ((splitRow 24).flip :: cx61)
private def cx59 : List Row := ((splitRow 23).flip :: cx60)
private def cx58 : List Row := (splitRow 23 :: cx60)
private def cx57 : List Row := ((splitRow 20).flip :: cx58)
private def cx56 : List Row := (splitRow 20 :: cx58)
private def cx55 : List Row := (splitRow 24 :: cx61)
private def cx54 : List Row := (splitRow 25 :: cx62)
private def cx53 : List Row := (splitRow 29 :: cx63)
private def cx52 : List Row := ((splitRow 14).flip :: cx53)
private def cx51 : List Row := (splitRow 14 :: cx53)
private def cx50 : List Row := (splitRow 30 :: cx78)
private def cx49 : List Row := ((splitRow 34).flip :: cx50)
private def cx48 : List Row := ((splitRow 33).flip :: cx49)
private def cx47 : List Row := ((splitRow 31).flip :: cx48)
private def cx46 : List Row := ((splitRow 35).flip :: cx47)
private def cx45 : List Row := ((splitRow 14).flip :: cx46)
private def cx44 : List Row := (splitRow 14 :: cx46)
private def cx43 : List Row := ((splitRow 32).flip :: cx44)
private def cx42 : List Row := (splitRow 32 :: cx44)
private def cx41 : List Row := (splitRow 35 :: cx47)
private def cx40 : List Row := (splitRow 31 :: cx48)
private def cx39 : List Row := ((splitRow 28).flip :: cx40)
private def cx38 : List Row := ((splitRow 14).flip :: cx39)
private def cx37 : List Row := (splitRow 14 :: cx39)
private def cx36 : List Row := (splitRow 28 :: cx40)
private def cx35 : List Row := (splitRow 33 :: cx49)
private def cx34 : List Row := ((splitRow 14).flip :: cx35)
private def cx33 : List Row := ((splitRow 13).flip :: cx34)
private def cx32 : List Row := ((splitRow 12).flip :: cx33)
private def cx31 : List Row := (splitRow 12 :: cx33)
private def cx30 : List Row := (splitRow 13 :: cx34)
private def cx29 : List Row := ((splitRow 7).flip :: cx30)
private def cx28 : List Row := (splitRow 7 :: cx30)
private def cx27 : List Row := (splitRow 14 :: cx35)
private def cx26 : List Row := ((splitRow 35).flip :: cx27)
private def cx25 : List Row := ((splitRow 32).flip :: cx26)
private def cx24 : List Row := (splitRow 32 :: cx26)
private def cx23 : List Row := (splitRow 35 :: cx27)
private def cx22 : List Row := ((splitRow 9).flip :: cx23)
private def cx21 : List Row := (splitRow 9 :: cx23)
private def cx20 : List Row := (splitRow 34 :: cx50)
private def cx19 : List Row := ((splitRow 35).flip :: cx20)
private def cx18 : List Row := ((splitRow 33).flip :: cx19)
private def cx17 : List Row := ((splitRow 31).flip :: cx18)
private def cx16 : List Row := (splitRow 31 :: cx18)
private def cx15 : List Row := (splitRow 33 :: cx19)
private def cx14 : List Row := ((splitRow 15).flip :: cx15)
private def cx13 : List Row := ((splitRow 31).flip :: cx14)
private def cx12 : List Row := (splitRow 31 :: cx14)
private def cx11 : List Row := (splitRow 15 :: cx15)
private def cx10 : List Row := ((splitRow 29).flip :: cx11)
private def cx9 : List Row := (splitRow 29 :: cx11)
private def cx8 : List Row := (splitRow 35 :: cx20)
private def cx7 : List Row := ((splitRow 33).flip :: cx8)
private def cx6 : List Row := (splitRow 33 :: cx8)
private def cx5 : List Row := ((splitRow 29).flip :: cx6)
private def cx4 : List Row := ((splitRow 25).flip :: cx5)
private def cx3 : List Row := (splitRow 25 :: cx5)
private def cx2 : List Row := (splitRow 29 :: cx6)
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
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := Bool.and_eq_true_iff.mpr ⟨v12,v13⟩
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v11,v14⟩
private theorem v16 : check cx16 t16 = true := by decide +kernel
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v16,v17⟩
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v15,v18⟩
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v8,v19⟩
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := Bool.and_eq_true_iff.mpr ⟨v21,v22⟩
private theorem v24 : check cx24 t24 = true := by decide +kernel
private theorem v25 : check cx25 t25 = true := by decide +kernel
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v24,v25⟩
private theorem v27 : check cx27 t27 = true := Bool.and_eq_true_iff.mpr ⟨v23,v26⟩
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := by decide +kernel
private theorem v30 : check cx30 t30 = true := Bool.and_eq_true_iff.mpr ⟨v28,v29⟩
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v31,v32⟩
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v30,v33⟩
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v27,v34⟩
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v37,v38⟩
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v36,v39⟩
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := by decide +kernel
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v42,v43⟩
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := Bool.and_eq_true_iff.mpr ⟨v44,v45⟩
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v41,v46⟩
private theorem v48 : check cx48 t48 = true := Bool.and_eq_true_iff.mpr ⟨v40,v47⟩
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v35,v48⟩
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v20,v49⟩
private theorem v51 : check cx51 t51 = true := by decide +kernel
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v51,v52⟩
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := by decide +kernel
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := Bool.and_eq_true_iff.mpr ⟨v56,v57⟩
private theorem v59 : check cx59 t59 = true := by decide +kernel
private theorem v60 : check cx60 t60 = true := Bool.and_eq_true_iff.mpr ⟨v58,v59⟩
private theorem v61 : check cx61 t61 = true := Bool.and_eq_true_iff.mpr ⟨v55,v60⟩
private theorem v62 : check cx62 t62 = true := Bool.and_eq_true_iff.mpr ⟨v54,v61⟩
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v53,v62⟩
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v64,v65⟩
private theorem v67 : check cx67 t67 = true := by decide +kernel
private theorem v68 : check cx68 t68 = true := by decide +kernel
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v67,v68⟩
private theorem v70 : check cx70 t70 = true := Bool.and_eq_true_iff.mpr ⟨v66,v69⟩
private theorem v71 : check cx71 t71 = true := by decide +kernel
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := by decide +kernel
private theorem v74 : check cx74 t74 = true := Bool.and_eq_true_iff.mpr ⟨v72,v73⟩
private theorem v75 : check cx75 t75 = true := Bool.and_eq_true_iff.mpr ⟨v71,v74⟩
private theorem v76 : check cx76 t76 = true := Bool.and_eq_true_iff.mpr ⟨v70,v75⟩
private theorem v77 : check cx77 t77 = true := Bool.and_eq_true_iff.mpr ⟨v63,v76⟩
private theorem v78 : check cx78 t78 = true := Bool.and_eq_true_iff.mpr ⟨v50,v77⟩
theorem reject (x : List Int) (h : Holds (stage .c23).model.input x) : False := sound t78 v78 h
end Case23

end FleetHelpers.ElevenBroadCases
