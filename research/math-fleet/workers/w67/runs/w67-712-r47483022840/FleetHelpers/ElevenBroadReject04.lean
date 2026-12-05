import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case4
private def t0 := Certificate.leaf (weights 29 1607735130096853670833554568083120397706533950609462277624573700688469565570612585189557742834011948063797843776632316006988902996849967732089891353128129242416522252189585876901864206346681971235553334607872)
private def t1 := Certificate.leaf (weights 26 68508504090121039741096672339358715735104721603194497579885387772979283417827566083521930877099977160119615400609116617648836206199309697439317973013872685701162925906559974021164711936)
private def t2 := Certificate.split 26 t0 t1
private def t3 := Certificate.leaf (weights 29 243317741172257419064009087009984611701251431903216111922180961442874897788655003737259194694818731010369059211150214956222742331278094797250499055937219436920394233281496336757339403271007889947206208217088)
private def t4 := Certificate.leaf (weights 26 34528120085962507940394425941495944456929952383493775690536046642001453574967367558383399097841294027550355864307634812843295700281075045162713945541385005550109641102224068871777689600)
private def t5 := Certificate.split 26 t3 t4
private def t6 := Certificate.leaf (weights 19 46858120599144332805615897053107744913951451734480424342527152413178991402587592862009526804378480503654907608217008157482480159432704)
private def t7 := Certificate.leaf (weights 23 7311614044415746944508427011692017072537211642360932432974534406312012736219883945603942481095837075388497560572156050379962594123642461666916007866338131220373504)
private def t8 := Certificate.split 16 t6 t7
private def t9 := Certificate.split 17 t5 t8
private def t10 := Certificate.leaf (weights 22 435753783599308918569655072971263588969217855720530479825126611279883894045018756745344039492558878212191284316372239676138401453480600690770898106810646528)
private def t11 := Certificate.leaf (weights 28 67126422894109759207064547408440520471356472314549127151883204635809066491949929015912138376942126291691701734607919605124222857906063932877804369775452381870464948622111420795074260044555760045187072)
private def t12 := Certificate.split 4 t10 t11
private def t13 := Certificate.split 6 t9 t12
private def t14 := Certificate.leaf (weights 29 644595104400945814679471949970253742052279151887000737281013182211903063625135603868894628433578020322307984979482137191677644957174843336306924972592931210574597428645937092507348910352386671728457288830976)
private def t15 := Certificate.leaf (weights 26 136498317701280198117815257818791635897122145079369379075585691626794018264028109525118163502758197571175094655798367963044001377950283034972442452647033135677191516582867862799972859904)
private def t16 := Certificate.split 17 t14 t15
private def t17 := Certificate.split 21 t13 t16
private def t18 := Certificate.split 5 t2 t17
private def t19 := Certificate.leaf (weights 28 57557125723916877534941711478935441273376287933924616494258615881759836512577741239897226830889666543022858865673827585947620804099674697595178795067705778393449249196399739806961799635528662204301312)
private def t20 := Certificate.leaf (weights 29 644595094825807294663791531850682654561696988628892428370031768770536967544935697979554813777567503969901389409091797028908671400885162886342471775512519462492180954115791978282424301438444243222596685955072)
private def t21 := Certificate.split 25 t19 t20
private def t22 := Certificate.leaf (weights 28 9718802082211586173335118267402936551943154819055575558897479930239889222926780248283402889286842354458911744019798131198243405544004681120348653965793000647074472048888548742868933223944717988806656)
private def t23 := Certificate.leaf (weights 23 7311614044415734154704616181001298039963028831928219349781826042268514235396679660725112237739816483008041557475996674485455985475482299320051999672063063790460928)
private def t24 := Certificate.split 6 t22 t23
private def t25 := Certificate.leaf (weights 24 122653786090195712465640069811089955424752274275318837433205141422011278386926386244070685541488771846721547014356772524987365912692586804143769948346334247292869000830976)
private def t26 := Certificate.split 17 t24 t25
private def t27 := Certificate.leaf (weights 21 25969827732232858665079765332448323480490976566933949893931706369479148184870158276589900077057644715445206664476232456909435381100247260751546294272)
private def t28 := Certificate.split 21 t26 t27
private def t29 := Certificate.split 16 t21 t28
private def t30 := Certificate.leaf (weights 25 12188195097141992704903887466168629678666286864546515814650131698674102208179090774408142868190392638548821737033139000932357810616306650120367044788189829068375017512574631559168)
private def t31 := Certificate.leaf (weights 24 243420590881868627378539930846027417008545373128233511480170098669996717241060609515739609533731390269246824141692317026473425951947758615281884538572664899856176112480256)
private def t32 := Certificate.leaf (weights 27 2290131462012074690572424467629660623476903955565118704434427080307277836549924636797638990312995212143862788005302733222135214749669026583896138692525767896267653888849230222318689201405591552)
private def t33 := Certificate.split 25 t31 t32
private def t34 := Certificate.split 20 t30 t33
private def t35 := Certificate.leaf (weights 26 136502468229914645063466672031649679469140680340843495224982511761052817995096676919818043805291862578962237278585415773568792498701705102301966313702062074585180111916488799008090767360)
private def t36 := Certificate.leaf (weights 19 92274450191487666101720903392815839664121560058564670729275123947209773439431668776501055443896839924701156915028049157449771066073088)
private def t37 := Certificate.split 23 t35 t36
private def t38 := Certificate.leaf (weights 20 1548108427438162049427297196318203731364293862157252185274002539815515559761459509009951067245534241974147348252376163586146600501134560866304)
private def t39 := Certificate.leaf (weights 28 19285765563471479523676939896557740313976930419896680736151431501385882535752188461490894196034512462637286742553551563501508148671910042620635922009798978859666652230997563808740212336575370850484224)
private def t40 := Certificate.split 16 t38 t39
private def t41 := Certificate.split 17 t37 t40
private def t42 := Certificate.split 2 t34 t41
private def t43 := Certificate.split 26 t29 t42
private def t44 := Certificate.split 27 t18 t43
private def t45 := Certificate.leaf (weights 28 38420861651121096587245850018519376368724580721508229176120830873022994866734550309817015567353900351660214763532013149236795534567970341796423124442876067222300515212429112775023892336717741995114496)
private def t46 := Certificate.leaf (weights 27 5711892477882185383890992343056729723736676575439439107625821275642347692455616114068655761409246264294327931910408512846625623798816469878722379157320568336694457353542684951171690180884119552)
private def t47 := Certificate.split 24 t45 t46
private def t48 := Certificate.leaf (weights 24 484924694785469331402484638415959257591466824621510350293182016470604451434417358947607231534909780324365899106194593753537253039191739609677077807244481463366621572661248)
private def t49 := Certificate.split 25 t47 t48
private def t50 := Certificate.leaf (weights 22 864698914365829030051283492295168622485374422330457793044164200829159000207620880973188168609613739534024667569246419247793226914226184392146583577635610624)
private def t51 := Certificate.leaf (weights 28 114964749957714961111089490105906334070310097151328106320674576112497696493729514422824378548873799505818714031240406277668730344549370197468655001444085256201654495725849038729050796407848874151084032)
private def t52 := Certificate.split 16 t50 t51
private def t53 := Certificate.split 26 t49 t52
private def t54 := Certificate.leaf (weights 21 25969827731302504876170486954433177303152589630903991754738757601902480687119382523154667268181364725019835540342727280993783116910959079660913180672)
private def t55 := Certificate.leaf (weights 26 136498318713108749733247778744663496653048850175047265649515919156524414960192634326681481200894245316673456890893214298881687397884834691767847096879704262048378170851985008881985159168)
private def t56 := Certificate.split 27 t54 t55
private def t57 := Certificate.leaf (weights 24 122653786091074406513762535006520632420605993587170894550939757783769840006141933447351947328922777720457542571795117696016713070378431185783211308883046644458796389244928)
private def t58 := Certificate.leaf (weights 22 435753783602430667492067075709710428973635569396065283688611647124042145117596381116559328079910981492217556781528596806371698432025554765367996252348751872)
private def t59 := Certificate.split 27 t57 t58
private def t60 := Certificate.leaf (weights 25 2058036332515312982511024579894449139825447610545069498621709647511065510214499925278739204704294853419601667667730867214042469673215961096031264668082242935409289348467637886976)
private def t61 := Certificate.leaf (weights 23 7311614044468108413795438700510250095130740349559065921258544935450486051928191036131977561450356398708804254333611875596787309152122508562066251185119331761528832)
private def t62 := Certificate.split 21 t60 t61
private def t63 := Certificate.leaf (weights 21 13189388405651756465253600376047755380879009489821523724421653711052118115064022206413947115485417232119949339290901028525218348996852224222388301824)
private def t64 := Certificate.leaf (weights 23 3713361488461495399357058804715539228217632026734424889966873655608620531481328336433525224326106095034147945480136846892956995541477205476360148053520419729186816)
private def t65 := Certificate.leaf (weights 29 725054330384530162651794873418909553131834156267082445699861229530147201442285864996143570236661211512316697833212692340279123789929576477411354708713209722484486346281599291794748669957275413055894758400000)
private def t66 := Certificate.leaf (weights 28 9728145676140094071077894033307923955978463034879443119202225928590608176254604338507930326710933392825837783151822152149012303028694519158990550922329597664357546922993472805949687690336768930881536)
private def t67 := Certificate.split 17 t65 t66
private def t68 := Certificate.leaf (weights 28 14511043424336176439539811937624802478621865904031577721119613659539478109758730261295198420664230936730297753352721845267777971644765644866949668943919837708289477132787075958182410039783656861478912)
private def t69 := Certificate.split 18 t67 t68
private def t70 := Certificate.leaf (weights 27 864855971300532252268543784397317395070631961021135051937764354089597554501205732385260625531829678104906527438744123339057595677621288062347882876735235164647995293495706253622616287770324992)
private def t71 := Certificate.split 23 t69 t70
private def t72 := Certificate.leaf (weights 27 864786353977388257155172948260292086672565056886544128819148325187754024113846212261249485995343461039447530689884305839393498447831370071513773918280155100450666825500872635895588903584804864)
private def t73 := Certificate.split 20 t71 t72
private def t74 := Certificate.leaf (weights 27 579564198052857060876728872024956091121376844672106679507539047202848835147380496736326351279533329525849986245672779063061996241674367843429761082055475501085890078399459070772542952806817792)
private def t75 := Certificate.split 21 t73 t74
private def t76 := Certificate.leaf (weights 29 243376532560723265139002741507005348471363897235223081262570950335706448778783507018366078780563294949444809447803116109218367357874037593171312483598247750841668003382913696751015506825339002110836100575232)
private def t77 := Certificate.split 3 t75 t76
private def t78 := Certificate.leaf (weights 28 19289269803296838259984821136718770263693283278634913589709569417281458857998187082503888262858686429907760636972762026699961290049164078619957518550799814432947057989030385036067114325384304925884416)
private def t79 := Certificate.split 27 t77 t78
private def t80 := Certificate.split 9 t64 t79
private def t81 := Certificate.split 10 t63 t80
private def t82 := Certificate.split 13 t62 t81
private def t83 := Certificate.split 16 t59 t82
private def t84 := Certificate.split 24 t56 t83
private def t85 := Certificate.leaf (weights 28 86261518411941552348358519364764646320644046858409896072176299447274548959346749996188027545176551821431904554930062822786501115363440770148462390874191639019453796660928507922237615233929776583516160)
private def t86 := Certificate.leaf (weights 28 95830820144157109733248287845694226121361423990701487980422152930549763109702914323696398124568758673722545007348636129303251794347564558914352175516471114379200311458213054334278086252220175362310144)
private def t87 := Certificate.leaf (weights 26 85513219905697446417397551549334309071226504238665415773678292720937074976020761320624811787997717830560407286922559741167517441553156360152752978996114177346938003797473124262363549696)
private def t88 := Certificate.split 3 t86 t87
private def t89 := Certificate.split 5 t85 t88
private def t90 := Certificate.leaf (weights 25 8135934040954956455986770670733266030680841576000356171095769035499212567036982253362587927203332867558662679920244276044654680246879569038937539218932333674046192465474226274304)
private def t91 := Certificate.leaf (weights 22 864751288684232322742811618513875165755309704760850736030974530143769608795476361224420348977123004319581144499092726258146631477329433074139664966846791680)
private def t92 := Certificate.split 10 t90 t91
private def t93 := Certificate.split 11 t89 t92
private def t94 := Certificate.split 6 t84 t93
private def t95 := Certificate.split 4 t53 t94
private def t96 := Certificate.split 12 t44 t95
private def cx96 : List Row := (stage .c4).model.input
private def cx95 : List Row := ((splitRow 12).flip :: cx96)
private def cx94 : List Row := ((splitRow 4).flip :: cx95)
private def cx93 : List Row := ((splitRow 6).flip :: cx94)
private def cx92 : List Row := ((splitRow 11).flip :: cx93)
private def cx91 : List Row := ((splitRow 10).flip :: cx92)
private def cx90 : List Row := (splitRow 10 :: cx92)
private def cx89 : List Row := (splitRow 11 :: cx93)
private def cx88 : List Row := ((splitRow 5).flip :: cx89)
private def cx87 : List Row := ((splitRow 3).flip :: cx88)
private def cx86 : List Row := (splitRow 3 :: cx88)
private def cx85 : List Row := (splitRow 5 :: cx89)
private def cx84 : List Row := (splitRow 6 :: cx94)
private def cx83 : List Row := ((splitRow 24).flip :: cx84)
private def cx82 : List Row := ((splitRow 16).flip :: cx83)
private def cx81 : List Row := ((splitRow 13).flip :: cx82)
private def cx80 : List Row := ((splitRow 10).flip :: cx81)
private def cx79 : List Row := ((splitRow 9).flip :: cx80)
private def cx78 : List Row := ((splitRow 27).flip :: cx79)
private def cx77 : List Row := (splitRow 27 :: cx79)
private def cx76 : List Row := ((splitRow 3).flip :: cx77)
private def cx75 : List Row := (splitRow 3 :: cx77)
private def cx74 : List Row := ((splitRow 21).flip :: cx75)
private def cx73 : List Row := (splitRow 21 :: cx75)
private def cx72 : List Row := ((splitRow 20).flip :: cx73)
private def cx71 : List Row := (splitRow 20 :: cx73)
private def cx70 : List Row := ((splitRow 23).flip :: cx71)
private def cx69 : List Row := (splitRow 23 :: cx71)
private def cx68 : List Row := ((splitRow 18).flip :: cx69)
private def cx67 : List Row := (splitRow 18 :: cx69)
private def cx66 : List Row := ((splitRow 17).flip :: cx67)
private def cx65 : List Row := (splitRow 17 :: cx67)
private def cx64 : List Row := (splitRow 9 :: cx80)
private def cx63 : List Row := (splitRow 10 :: cx81)
private def cx62 : List Row := (splitRow 13 :: cx82)
private def cx61 : List Row := ((splitRow 21).flip :: cx62)
private def cx60 : List Row := (splitRow 21 :: cx62)
private def cx59 : List Row := (splitRow 16 :: cx83)
private def cx58 : List Row := ((splitRow 27).flip :: cx59)
private def cx57 : List Row := (splitRow 27 :: cx59)
private def cx56 : List Row := (splitRow 24 :: cx84)
private def cx55 : List Row := ((splitRow 27).flip :: cx56)
private def cx54 : List Row := (splitRow 27 :: cx56)
private def cx53 : List Row := (splitRow 4 :: cx95)
private def cx52 : List Row := ((splitRow 26).flip :: cx53)
private def cx51 : List Row := ((splitRow 16).flip :: cx52)
private def cx50 : List Row := (splitRow 16 :: cx52)
private def cx49 : List Row := (splitRow 26 :: cx53)
private def cx48 : List Row := ((splitRow 25).flip :: cx49)
private def cx47 : List Row := (splitRow 25 :: cx49)
private def cx46 : List Row := ((splitRow 24).flip :: cx47)
private def cx45 : List Row := (splitRow 24 :: cx47)
private def cx44 : List Row := (splitRow 12 :: cx96)
private def cx43 : List Row := ((splitRow 27).flip :: cx44)
private def cx42 : List Row := ((splitRow 26).flip :: cx43)
private def cx41 : List Row := ((splitRow 2).flip :: cx42)
private def cx40 : List Row := ((splitRow 17).flip :: cx41)
private def cx39 : List Row := ((splitRow 16).flip :: cx40)
private def cx38 : List Row := (splitRow 16 :: cx40)
private def cx37 : List Row := (splitRow 17 :: cx41)
private def cx36 : List Row := ((splitRow 23).flip :: cx37)
private def cx35 : List Row := (splitRow 23 :: cx37)
private def cx34 : List Row := (splitRow 2 :: cx42)
private def cx33 : List Row := ((splitRow 20).flip :: cx34)
private def cx32 : List Row := ((splitRow 25).flip :: cx33)
private def cx31 : List Row := (splitRow 25 :: cx33)
private def cx30 : List Row := (splitRow 20 :: cx34)
private def cx29 : List Row := (splitRow 26 :: cx43)
private def cx28 : List Row := ((splitRow 16).flip :: cx29)
private def cx27 : List Row := ((splitRow 21).flip :: cx28)
private def cx26 : List Row := (splitRow 21 :: cx28)
private def cx25 : List Row := ((splitRow 17).flip :: cx26)
private def cx24 : List Row := (splitRow 17 :: cx26)
private def cx23 : List Row := ((splitRow 6).flip :: cx24)
private def cx22 : List Row := (splitRow 6 :: cx24)
private def cx21 : List Row := (splitRow 16 :: cx29)
private def cx20 : List Row := ((splitRow 25).flip :: cx21)
private def cx19 : List Row := (splitRow 25 :: cx21)
private def cx18 : List Row := (splitRow 27 :: cx44)
private def cx17 : List Row := ((splitRow 5).flip :: cx18)
private def cx16 : List Row := ((splitRow 21).flip :: cx17)
private def cx15 : List Row := ((splitRow 17).flip :: cx16)
private def cx14 : List Row := (splitRow 17 :: cx16)
private def cx13 : List Row := (splitRow 21 :: cx17)
private def cx12 : List Row := ((splitRow 6).flip :: cx13)
private def cx11 : List Row := ((splitRow 4).flip :: cx12)
private def cx10 : List Row := (splitRow 4 :: cx12)
private def cx9 : List Row := (splitRow 6 :: cx13)
private def cx8 : List Row := ((splitRow 17).flip :: cx9)
private def cx7 : List Row := ((splitRow 16).flip :: cx8)
private def cx6 : List Row := (splitRow 16 :: cx8)
private def cx5 : List Row := (splitRow 17 :: cx9)
private def cx4 : List Row := ((splitRow 26).flip :: cx5)
private def cx3 : List Row := (splitRow 26 :: cx5)
private def cx2 : List Row := (splitRow 5 :: cx18)
private def cx1 : List Row := ((splitRow 26).flip :: cx2)
private def cx0 : List Row := (splitRow 26 :: cx2)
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
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v10,v11⟩
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v9,v12⟩
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v13,v16⟩
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v2,v17⟩
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := by decide +kernel
private theorem v21 : check cx21 t21 = true := Bool.and_eq_true_iff.mpr ⟨v19,v20⟩
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v22,v23⟩
private theorem v25 : check cx25 t25 = true := by decide +kernel
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v24,v25⟩
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := Bool.and_eq_true_iff.mpr ⟨v26,v27⟩
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v21,v28⟩
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v31,v32⟩
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v30,v33⟩
private theorem v35 : check cx35 t35 = true := by decide +kernel
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v35,v36⟩
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := by decide +kernel
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v38,v39⟩
private theorem v41 : check cx41 t41 = true := Bool.and_eq_true_iff.mpr ⟨v37,v40⟩
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v34,v41⟩
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v29,v42⟩
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v18,v43⟩
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := by decide +kernel
private theorem v47 : check cx47 t47 = true := Bool.and_eq_true_iff.mpr ⟨v45,v46⟩
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v47,v48⟩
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
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := by decide +kernel
private theorem v62 : check cx62 t62 = true := Bool.and_eq_true_iff.mpr ⟨v60,v61⟩
private theorem v63 : check cx63 t63 = true := by decide +kernel
private theorem v64 : check cx64 t64 = true := by decide +kernel
private theorem v65 : check cx65 t65 = true := by decide +kernel
private theorem v66 : check cx66 t66 = true := by decide +kernel
private theorem v67 : check cx67 t67 = true := Bool.and_eq_true_iff.mpr ⟨v65,v66⟩
private theorem v68 : check cx68 t68 = true := by decide +kernel
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v67,v68⟩
private theorem v70 : check cx70 t70 = true := by decide +kernel
private theorem v71 : check cx71 t71 = true := Bool.and_eq_true_iff.mpr ⟨v69,v70⟩
private theorem v72 : check cx72 t72 = true := by decide +kernel
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v71,v72⟩
private theorem v74 : check cx74 t74 = true := by decide +kernel
private theorem v75 : check cx75 t75 = true := Bool.and_eq_true_iff.mpr ⟨v73,v74⟩
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := Bool.and_eq_true_iff.mpr ⟨v75,v76⟩
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := Bool.and_eq_true_iff.mpr ⟨v77,v78⟩
private theorem v80 : check cx80 t80 = true := Bool.and_eq_true_iff.mpr ⟨v64,v79⟩
private theorem v81 : check cx81 t81 = true := Bool.and_eq_true_iff.mpr ⟨v63,v80⟩
private theorem v82 : check cx82 t82 = true := Bool.and_eq_true_iff.mpr ⟨v62,v81⟩
private theorem v83 : check cx83 t83 = true := Bool.and_eq_true_iff.mpr ⟨v59,v82⟩
private theorem v84 : check cx84 t84 = true := Bool.and_eq_true_iff.mpr ⟨v56,v83⟩
private theorem v85 : check cx85 t85 = true := by decide +kernel
private theorem v86 : check cx86 t86 = true := by decide +kernel
private theorem v87 : check cx87 t87 = true := by decide +kernel
private theorem v88 : check cx88 t88 = true := Bool.and_eq_true_iff.mpr ⟨v86,v87⟩
private theorem v89 : check cx89 t89 = true := Bool.and_eq_true_iff.mpr ⟨v85,v88⟩
private theorem v90 : check cx90 t90 = true := by decide +kernel
private theorem v91 : check cx91 t91 = true := by decide +kernel
private theorem v92 : check cx92 t92 = true := Bool.and_eq_true_iff.mpr ⟨v90,v91⟩
private theorem v93 : check cx93 t93 = true := Bool.and_eq_true_iff.mpr ⟨v89,v92⟩
private theorem v94 : check cx94 t94 = true := Bool.and_eq_true_iff.mpr ⟨v84,v93⟩
private theorem v95 : check cx95 t95 = true := Bool.and_eq_true_iff.mpr ⟨v53,v94⟩
private theorem v96 : check cx96 t96 = true := Bool.and_eq_true_iff.mpr ⟨v44,v95⟩
theorem reject (x : List Int) (h : Holds (stage .c4).model.input x) : False := sound t96 v96 h
end Case4

end FleetHelpers.ElevenBroadCases
