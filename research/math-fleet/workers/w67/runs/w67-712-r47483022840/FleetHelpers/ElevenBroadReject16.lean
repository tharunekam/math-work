import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case16
private def t0 := Certificate.leaf (weights 27 579424963377523464345327570501704512079798966998726113927287276595488800726036604185411818287509584116828417612289604310621869152008743315927611246025673697151833013569430617004908506582634496)
private def t1 := Certificate.leaf (weights 30 2736257026352797398636896612845761466079115911597386424212390861170603908629774506146565125408054696249898995088229092796839319024499197026000179221514667036076806746602603131785224833206031511346071233119020654592)
private def t2 := Certificate.split 32 t0 t1
private def t3 := Certificate.leaf (weights 32 2286226362700181789413517413716341731019809611112228985992303742104102295109825429750573286718848719689865524258982681669120907139872766941586428439521507541527883820484250029311604105868222354130228480169353150473110355796058112)
private def t4 := Certificate.split 31 t2 t3
private def t5 := Certificate.leaf (weights 33 38354960236405369032808788233197114013538824957013315486266494945509725901483234892334014430613635465609648566701149735369663729213777549971082261637231667828825951009215646792307254089361951199702787065491652640800412975809091174686720)
private def t6 := Certificate.split 35 t4 t5
private def t7 := Certificate.leaf (weights 29 243356936997113028094451038948583415195398570858326910218760084800408039123981831487932777039037286147411718679054223837340106657058024227414888593977156936766641985181263183241627764584345779174251960516608)
private def t8 := Certificate.leaf (weights 29 163093632856326856948109064723908289989940721890108907400253798540031186375064487144980052311092900365712098882604567010717227269212906093351706391220594696394341688313575956998716663199454312475787591163904)
private def t9 := Certificate.split 25 t7 t8
private def t10 := Certificate.leaf (weights 19 46891392613658934747008528468280549999480205938004351459488909603601220708491832036542934679118582864646951384074885025837265398538240)
private def t11 := Certificate.leaf (weights 24 122712750650437949652178623498845305538095445416940582385029556613429845874995029769331945599242243633986385468446181126939910349051952492629078303931302135397230879711232)
private def t12 := Certificate.split 25 t10 t11
private def t13 := Certificate.leaf (weights 29 323620241170602775537142950688992110312266439278151243116747857857237007247679864069774282599617410446978765676842819980599824374080912779320917024456944004974531842057007290260978772130554165600228883841024)
private def t14 := Certificate.split 35 t12 t13
private def t15 := Certificate.split 28 t9 t14
private def t16 := Certificate.leaf (weights 28 9719969781509055241788139581512108778374861830444716658392471480166489146612765912718856166677464533472601971039776685745422368386284592379688807430026343387001425065879814017931336041771952341282816)
private def t17 := Certificate.leaf (weights 20 786520951895282365060926094671996818565812952588463726025520329227586939448453076017366069649819431519316172414373133254486060534364981174272)
private def t18 := Certificate.leaf (weights 34 1710423893832699374522481360059774139140038961320118600757469605218794555570883580093639993826776308432864211721921128263404701310089010735566242476993800161027637871954690504919905299212311669498657422359342089764383462924381119133217426833408)
private def t19 := Certificate.split 35 t17 t18
private def t20 := Certificate.split 31 t16 t19
private def t21 := Certificate.split 33 t15 t20
private def t22 := Certificate.split 29 t6 t21
private def t23 := Certificate.leaf (weights 27 579424963360924393456426420831447304722775603543840338683758883131690066309641467255652655261511377698025205357012610714796569351652554972222799492047406441805136401511469324721212555536642048)
private def t24 := Certificate.leaf (weights 28 19289269515220338085420266369877077850505734307278517651312021046195051808307787122807296841966688618640210935271066072504260804657453242906542155022337817049373192893985335377750035059599740556558336)
private def t25 := Certificate.split 29 t23 t24
private def t26 := Certificate.leaf (weights 24 122698012191273144497526722558527721266698115928462536802440286077213214144060415102494521462599729502257509215036222812171018307792123315974455882233690975456602735263744)
private def t27 := Certificate.leaf (weights 29 323620245958172178678174038803759599483996169378255296737527012200140280847885248822683878234406312505941336807299667395968073319948211371201943063987358851599187804578137507676132284372488451722584831049728)
private def t28 := Certificate.split 32 t26 t27
private def t29 := Certificate.split 35 t25 t28
private def t30 := Certificate.leaf (weights 22 221385966645263332110958000368942088562471212092322993144045243029327963274415664670654486123891161636922311941799517880030904485884900034143330959783632896)
private def t31 := Certificate.leaf (weights 33 38358066030840407007138015372928019538779395718863332244599225065516911226224176230603986325693607727330814448055362718195060359936654196965391735261339837275918339861490661889880162637624621126260773635063475537993131861536285413892096)
private def t32 := Certificate.split 7 t30 t31
private def t33 := Certificate.leaf (weights 18 2794283743594716286910590340617229924760870035708010824492792262246907925492896503321868895609092787222707178116920382662385664)
private def t34 := Certificate.leaf (weights 31 91090999847578569956277762731514125277324725924565687390659379393614547020994022693672347682975043338335976076884272024890789080244357387679746267973058178846644886107597090339631848025508650088029290484821279556889493504)
private def t35 := Certificate.split 12 t33 t34
private def t36 := Certificate.split 13 t32 t35
private def t37 := Certificate.split 14 t29 t36
private def t38 := Certificate.leaf (weights 35 7216972432822558381714387589278601112690888595640590460833553373998029025523883465123473619834096187969621086269729360945610510415406976640785348209694351701029911734959170645192980224009556318312742967130430067854209575584925642523105487493418467328)
private def t39 := Certificate.leaf (weights 29 163093632850486648849290884582982995803154177449024949176831652801008321150154428862365762590721598729947864569127851461317190509291342669632012626898273473978008076470396223312758887891413482415096124678144)
private def t40 := Certificate.split 14 t38 t39
private def t41 := Certificate.leaf (weights 28 9721137765819845236859051030639302418781259488023276753984765403318168365905604780196593231186760021632828146965799880709469542587516556254729627603257354539925753754517322343060264023267201182081024)
private def t42 := Certificate.leaf (weights 29 323620250738734242430589453567282062007906273394394729958959333138689801170641697887461363301434558253795108492996101576900423166253683932990322456533221349065380384112209392299852671870188046404169393782784)
private def t43 := Certificate.split 14 t41 t42
private def t44 := Certificate.split 28 t40 t43
private def t45 := Certificate.leaf (weights 34 1070294476486869494874393532592752902784515712635792248119282674915924915602509496577780557095096591812991112789286022956853456564096401518564698240823248172580510086955203588135460715558852668735592096639752294957766462963555436590416391086080)
private def t46 := Certificate.leaf (weights 27 1149730057555966065892988517373855633257518333067697563992958147036811656105079484412985071098652168637753787098332392158914300721862581964894918633093065730162831911652832993498037547694047232)
private def t47 := Certificate.split 14 t45 t46
private def t48 := Certificate.leaf (weights 33 140105448415127479482619757267173238212970094350454326511147804574329737742400179811514826227907569558351577692116574334531098573770234381009430582604174262479537295209232076765563264276036060573124265453048697003759604451231941940830208)
private def t49 := Certificate.leaf (weights 30 2736585784748666539639228407182754701936232137928830618322585747935793194739027345473163391753842141227660025174388835881313663106124369766989988631830260935887707513285229810237858809835931351508218889547003469824)
private def t50 := Certificate.split 32 t48 t49
private def t51 := Certificate.leaf (weights 26 34536420127939620673183071711786695282965643233880721643448805083587259274947350121297277588822122222777512113616002678302068325123788483450876785633002339756407856798188074199712538624)
private def t52 := Certificate.split 14 t50 t51
private def t53 := Certificate.split 35 t47 t52
private def t54 := Certificate.split 31 t44 t53
private def t55 := Certificate.split 33 t37 t54
private def t56 := Certificate.split 34 t22 t55
private def t57 := Certificate.leaf (weights 33 38356514267852477980068077926456858282492554717552508881177147730416208262408387757662381476421283607221183259814967551011873719985756900834208104405129916093241681350884247929625874703582447759197636009762730801564928860897280444628992)
private def t58 := Certificate.leaf (weights 32 2286226362744309699721478837919022949471956772726585646620053868428803072773549011816608907434056340630725124045002272597348584777504416912932057745738312833331054949828377728036528356881812716597864901405513367039874449214038016)
private def t59 := Certificate.split 34 t57 t58
private def t60 := Certificate.leaf (weights 33 38356512754960288423430947969755213578996051334774891952775426832950177545368726390867582202025514486483344342480090010985381352611545910890682217750122241952748169824156698946017751370490602719623876174552453975378080837844474414546944)
private def t61 := Certificate.leaf (weights 34 1283644897768316429331973252145508003843879278071045091647100176334168292904021236979024107842226152435700749175910283186993608679718196748113708348859469959485424278207425874275211590831211422993878326995202656895751701718437467116557148667904)
private def t62 := Certificate.split 22 t60 t61
private def t63 := Certificate.split 23 t59 t62
private def t64 := Certificate.leaf (weights 25 2058283722990601991244970553330158074057243303324898863266744454512473872461951314244289118317588468235104027413163067550504345382258432513197843781452661505983883480367005450240)
private def t65 := Certificate.leaf (weights 31 91085484194986708926466892156738485581340354001341992889267733966280912983692370571514983359635208981014913352483410545660796807302573717391038822000146138340472206703598356158639859967546372537464147521675294624308019200)
private def t66 := Certificate.split 14 t64 t65
private def t67 := Certificate.leaf (weights 29 644673457824851419719187258024830863153389788547979094041102082303100425619064557582197779746009333119803923496482555553158350988872669792605472807189646440010643819036043922582536327696260199225755294572544)
private def t68 := Certificate.leaf (weights 27 1149730091511451963078188799112035593008099299238992017695044905209972570425371513931150763534477897547698804685300948245619341613469464072362212095238074362407625033909612942173176495949758464)
private def t69 := Certificate.split 25 t67 t68
private def t70 := Certificate.leaf (weights 33 51074742103908273782418916380613604226899586365836937220394320060470138243310770078483688626795177246066988218368455996083376134005296085546502720793411143062918255422702007020706889581467915440771408991677479676680407704391838089641984)
private def t71 := Certificate.split 27 t69 t70
private def t72 := Certificate.split 29 t66 t71
private def t73 := Certificate.split 28 t63 t72
private def t74 := Certificate.leaf (weights 37 4046557997695353481704849971550679967382227138905163323662029715069498383092948864837463234821892089818195424544721618742195942959181766399629199490326210654785608097184942127264111780715428478491783591764059912918859594236837617214861999609445451952015499539300352)
private def t75 := Certificate.leaf (weights 25 2058283662504005322217276825634634675248822075130940658591672579747978538253053572410076327640479552535249309432872758899171670352546700276591072649502677870313109140478288207872)
private def t76 := Certificate.split 29 t74 t75
private def t77 := Certificate.leaf (weights 20 786334881215134735942234935553888669270721167774254552960627147715503820006211774658232220205740919340701560786484393549848657538481226006528)
private def t78 := Certificate.leaf (weights 26 68525104175806578208628652233407006073151528934052384555019636733684245171609730623222393262705120763964995576544009881735729154366373038123272535376758933233262523479523689566335680512)
private def t79 := Certificate.split 31 t77 t78
private def t80 := Certificate.split 33 t76 t79
private def t81 := Certificate.leaf (weights 33 51073188447144717283046619685817704822511515563899159545305908702253785663008465902423403429753141363404182494185480910888945276646945563740576809069672641044001509741965656170840046264899567768367590717426447847617336119229999237644288)
private def t82 := Certificate.leaf (weights 34 856918020993827884394438460620849711403548744490795260818015247937529917066226440980591499572161670533982647712814924793855994756052539018215550277309076554781510592349456357857310810149893174485856733100140265357882253777066672021685030436864)
private def t83 := Certificate.leaf (weights 28 19289269517308908735790288854255103784019052708728080870213444586447991122548721205549760220945225567992627263394661816403506986708889440153449971701509774056627110829866124182135503656713325943734272)
private def t84 := Certificate.split 31 t82 t83
private def t85 := Certificate.leaf (weights 27 1149660440232824097404927351855361327743857544722726437921403777884360456021754076971371771024264096967884635137119753506976272091674565605160545924547337995313996694831109357822089116881272832)
private def t86 := Certificate.split 32 t84 t85
private def t87 := Certificate.split 33 t81 t86
private def t88 := Certificate.split 34 t80 t87
private def t89 := Certificate.split 35 t73 t88
private def t90 := Certificate.split 16 t56 t89
private def cx90 : List Row := (stage .c16).model.input
private def cx89 : List Row := ((splitRow 16).flip :: cx90)
private def cx88 : List Row := ((splitRow 35).flip :: cx89)
private def cx87 : List Row := ((splitRow 34).flip :: cx88)
private def cx86 : List Row := ((splitRow 33).flip :: cx87)
private def cx85 : List Row := ((splitRow 32).flip :: cx86)
private def cx84 : List Row := (splitRow 32 :: cx86)
private def cx83 : List Row := ((splitRow 31).flip :: cx84)
private def cx82 : List Row := (splitRow 31 :: cx84)
private def cx81 : List Row := (splitRow 33 :: cx87)
private def cx80 : List Row := (splitRow 34 :: cx88)
private def cx79 : List Row := ((splitRow 33).flip :: cx80)
private def cx78 : List Row := ((splitRow 31).flip :: cx79)
private def cx77 : List Row := (splitRow 31 :: cx79)
private def cx76 : List Row := (splitRow 33 :: cx80)
private def cx75 : List Row := ((splitRow 29).flip :: cx76)
private def cx74 : List Row := (splitRow 29 :: cx76)
private def cx73 : List Row := (splitRow 35 :: cx89)
private def cx72 : List Row := ((splitRow 28).flip :: cx73)
private def cx71 : List Row := ((splitRow 29).flip :: cx72)
private def cx70 : List Row := ((splitRow 27).flip :: cx71)
private def cx69 : List Row := (splitRow 27 :: cx71)
private def cx68 : List Row := ((splitRow 25).flip :: cx69)
private def cx67 : List Row := (splitRow 25 :: cx69)
private def cx66 : List Row := (splitRow 29 :: cx72)
private def cx65 : List Row := ((splitRow 14).flip :: cx66)
private def cx64 : List Row := (splitRow 14 :: cx66)
private def cx63 : List Row := (splitRow 28 :: cx73)
private def cx62 : List Row := ((splitRow 23).flip :: cx63)
private def cx61 : List Row := ((splitRow 22).flip :: cx62)
private def cx60 : List Row := (splitRow 22 :: cx62)
private def cx59 : List Row := (splitRow 23 :: cx63)
private def cx58 : List Row := ((splitRow 34).flip :: cx59)
private def cx57 : List Row := (splitRow 34 :: cx59)
private def cx56 : List Row := (splitRow 16 :: cx90)
private def cx55 : List Row := ((splitRow 34).flip :: cx56)
private def cx54 : List Row := ((splitRow 33).flip :: cx55)
private def cx53 : List Row := ((splitRow 31).flip :: cx54)
private def cx52 : List Row := ((splitRow 35).flip :: cx53)
private def cx51 : List Row := ((splitRow 14).flip :: cx52)
private def cx50 : List Row := (splitRow 14 :: cx52)
private def cx49 : List Row := ((splitRow 32).flip :: cx50)
private def cx48 : List Row := (splitRow 32 :: cx50)
private def cx47 : List Row := (splitRow 35 :: cx53)
private def cx46 : List Row := ((splitRow 14).flip :: cx47)
private def cx45 : List Row := (splitRow 14 :: cx47)
private def cx44 : List Row := (splitRow 31 :: cx54)
private def cx43 : List Row := ((splitRow 28).flip :: cx44)
private def cx42 : List Row := ((splitRow 14).flip :: cx43)
private def cx41 : List Row := (splitRow 14 :: cx43)
private def cx40 : List Row := (splitRow 28 :: cx44)
private def cx39 : List Row := ((splitRow 14).flip :: cx40)
private def cx38 : List Row := (splitRow 14 :: cx40)
private def cx37 : List Row := (splitRow 33 :: cx55)
private def cx36 : List Row := ((splitRow 14).flip :: cx37)
private def cx35 : List Row := ((splitRow 13).flip :: cx36)
private def cx34 : List Row := ((splitRow 12).flip :: cx35)
private def cx33 : List Row := (splitRow 12 :: cx35)
private def cx32 : List Row := (splitRow 13 :: cx36)
private def cx31 : List Row := ((splitRow 7).flip :: cx32)
private def cx30 : List Row := (splitRow 7 :: cx32)
private def cx29 : List Row := (splitRow 14 :: cx37)
private def cx28 : List Row := ((splitRow 35).flip :: cx29)
private def cx27 : List Row := ((splitRow 32).flip :: cx28)
private def cx26 : List Row := (splitRow 32 :: cx28)
private def cx25 : List Row := (splitRow 35 :: cx29)
private def cx24 : List Row := ((splitRow 29).flip :: cx25)
private def cx23 : List Row := (splitRow 29 :: cx25)
private def cx22 : List Row := (splitRow 34 :: cx56)
private def cx21 : List Row := ((splitRow 29).flip :: cx22)
private def cx20 : List Row := ((splitRow 33).flip :: cx21)
private def cx19 : List Row := ((splitRow 31).flip :: cx20)
private def cx18 : List Row := ((splitRow 35).flip :: cx19)
private def cx17 : List Row := (splitRow 35 :: cx19)
private def cx16 : List Row := (splitRow 31 :: cx20)
private def cx15 : List Row := (splitRow 33 :: cx21)
private def cx14 : List Row := ((splitRow 28).flip :: cx15)
private def cx13 : List Row := ((splitRow 35).flip :: cx14)
private def cx12 : List Row := (splitRow 35 :: cx14)
private def cx11 : List Row := ((splitRow 25).flip :: cx12)
private def cx10 : List Row := (splitRow 25 :: cx12)
private def cx9 : List Row := (splitRow 28 :: cx15)
private def cx8 : List Row := ((splitRow 25).flip :: cx9)
private def cx7 : List Row := (splitRow 25 :: cx9)
private def cx6 : List Row := (splitRow 29 :: cx22)
private def cx5 : List Row := ((splitRow 35).flip :: cx6)
private def cx4 : List Row := (splitRow 35 :: cx6)
private def cx3 : List Row := ((splitRow 31).flip :: cx4)
private def cx2 : List Row := (splitRow 31 :: cx4)
private def cx1 : List Row := ((splitRow 32).flip :: cx2)
private def cx0 : List Row := (splitRow 32 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := Bool.and_eq_true_iff.mpr ⟨v2,v3⟩
private theorem v5 : check cx5 t5 = true := by decide +kernel
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v4,v5⟩
private theorem v7 : check cx7 t7 = true := by decide +kernel
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v10,v11⟩
private theorem v13 : check cx13 t13 = true := by decide +kernel
private theorem v14 : check cx14 t14 = true := Bool.and_eq_true_iff.mpr ⟨v12,v13⟩
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v9,v14⟩
private theorem v16 : check cx16 t16 = true := by decide +kernel
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := by decide +kernel
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v17,v18⟩
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v16,v19⟩
private theorem v21 : check cx21 t21 = true := Bool.and_eq_true_iff.mpr ⟨v15,v20⟩
private theorem v22 : check cx22 t22 = true := Bool.and_eq_true_iff.mpr ⟨v6,v21⟩
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := by decide +kernel
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v23,v24⟩
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := Bool.and_eq_true_iff.mpr ⟨v26,v27⟩
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v25,v28⟩
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := Bool.and_eq_true_iff.mpr ⟨v30,v31⟩
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := by decide +kernel
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v33,v34⟩
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v32,v35⟩
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v29,v36⟩
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v38,v39⟩
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v41,v42⟩
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v40,v43⟩
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v45,v46⟩
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := by decide +kernel
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v48,v49⟩
private theorem v51 : check cx51 t51 = true := by decide +kernel
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v50,v51⟩
private theorem v53 : check cx53 t53 = true := Bool.and_eq_true_iff.mpr ⟨v47,v52⟩
private theorem v54 : check cx54 t54 = true := Bool.and_eq_true_iff.mpr ⟨v44,v53⟩
private theorem v55 : check cx55 t55 = true := Bool.and_eq_true_iff.mpr ⟨v37,v54⟩
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v22,v55⟩
private theorem v57 : check cx57 t57 = true := by decide +kernel
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v57,v58⟩
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := Bool.and_eq_true_iff.mpr ⟨v60,v61⟩
private theorem v63 : check cx63 t63 = true := Bool.and_eq_true_iff.mpr ⟨v59,v62⟩
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := Bool.and_eq_true_iff.mpr ⟨v64,v65⟩
private theorem v67 : check cx67 t67 = true := by decide +kernel
private theorem v68 : check cx68 t68 = true := by decide +kernel
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v67,v68⟩
private theorem v70 : check cx70 t70 = true := by decide +kernel
private theorem v71 : check cx71 t71 = true := Bool.and_eq_true_iff.mpr ⟨v69,v70⟩
private theorem v72 : check cx72 t72 = true := Bool.and_eq_true_iff.mpr ⟨v66,v71⟩
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v63,v72⟩
private theorem v74 : check cx74 t74 = true := by decide +kernel
private theorem v75 : check cx75 t75 = true := by decide +kernel
private theorem v76 : check cx76 t76 = true := Bool.and_eq_true_iff.mpr ⟨v74,v75⟩
private theorem v77 : check cx77 t77 = true := by decide +kernel
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := Bool.and_eq_true_iff.mpr ⟨v77,v78⟩
private theorem v80 : check cx80 t80 = true := Bool.and_eq_true_iff.mpr ⟨v76,v79⟩
private theorem v81 : check cx81 t81 = true := by decide +kernel
private theorem v82 : check cx82 t82 = true := by decide +kernel
private theorem v83 : check cx83 t83 = true := by decide +kernel
private theorem v84 : check cx84 t84 = true := Bool.and_eq_true_iff.mpr ⟨v82,v83⟩
private theorem v85 : check cx85 t85 = true := by decide +kernel
private theorem v86 : check cx86 t86 = true := Bool.and_eq_true_iff.mpr ⟨v84,v85⟩
private theorem v87 : check cx87 t87 = true := Bool.and_eq_true_iff.mpr ⟨v81,v86⟩
private theorem v88 : check cx88 t88 = true := Bool.and_eq_true_iff.mpr ⟨v80,v87⟩
private theorem v89 : check cx89 t89 = true := Bool.and_eq_true_iff.mpr ⟨v73,v88⟩
private theorem v90 : check cx90 t90 = true := Bool.and_eq_true_iff.mpr ⟨v56,v89⟩
theorem reject (x : List Int) (h : Holds (stage .c16).model.input x) : False := sound t90 v90 h
end Case16

end FleetHelpers.ElevenBroadCases
