import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case18
private def t0 := Certificate.leaf (weights 31 91090999846263696017610658404241769390283035248038533350151424913015710731163760781746545432448426039268814545439868774325882360538735251440278648370934661683797320928063437216886502701860036602355773635100993912915935232)
private def t1 := Certificate.leaf (weights 30 2736257026274410482768345854850949154532733719084913753092173722222995977592390843387772976102131435415905874419137718005558272080251417493439839139920202480475359535996842566186036322801718441535073057156263583744)
private def t2 := Certificate.split 14 t0 t1
private def t3 := Certificate.leaf (weights 35 14376698731724589835342201067326242712654354281970237592337269701367242536955317185846805835377591668091426805332028697497845494148509384150849966268902809952393789397746123948740642071371073484357463946008145954646376085246860984530553540713837019136)
private def t4 := Certificate.leaf (weights 30 5429446688071709632755797771312806656098389730721070016631502729481988751537794151835257991547534942515604297528271644583053010200814687782517175000985535326698597532306795838449984315552013267206408058649192710144)
private def t5 := Certificate.split 14 t3 t4
private def t6 := Certificate.split 20 t2 t5
private def t7 := Certificate.leaf (weights 29 323639846240441850676742126102236929746241052601885324063675480816902828820629196144916156448141663401158793606132409867026894403431949273967103418254310245136643745590598572067484337524457912246690771922944)
private def t8 := Certificate.leaf (weights 34 536879362400799777455193061694896781186069079669336962605596124702764677277665468006588167610323550931056788559982609454565278920699295265810044689950857368167447449257130420443029764422523884129721530681800931651391878726077006364514604568576)
private def t9 := Certificate.split 33 t7 t8
private def t10 := Certificate.leaf (weights 22 221438340923085409194429297864637559045801790193046726358266822428200502866231560744679828782116295833953817779106814170099262063677319330505191810691768320)
private def t11 := Certificate.leaf (weights 33 114668991612487529825139646691818692188469102366823138159455802438712902691988765052979146213541780099100101493146112635286543475289380827854268566376601332662625682415465038491197545382252293004887963443827380769903282864969655297056768)
private def t12 := Certificate.split 12 t10 t11
private def t13 := Certificate.split 32 t9 t12
private def t14 := Certificate.leaf (weights 31 45917806478013728659294475290210949120349651937863462579700828043086935648007565723947150623430139656030335776757841281414344468866954797978564916708295934964920909434025812562504672179907751868710414692335250314891378688)
private def t15 := Certificate.leaf (weights 30 2736914543379682052689745624421917458882055927783599604950400590267029909618279790633501298650825995235923444517429325567832317119080552303714556257172111115474409230060603149169307611553875889536876415204752105472)
private def t16 := Certificate.split 14 t14 t15
private def t17 := Certificate.leaf (weights 32 4560700353735508045348520026462636840846211027481719290602139658358502066953525849816262202836695476497334381748561847427430799594369589775112400000743871881751519733514662305216693413349136135376441300481447133664279187047882752)
private def t18 := Certificate.leaf (weights 26 34544718145764727735338553303617978720998250473592550494252466895013732433272582996323271213450973823478455777878081440298257060522794559757538087362170498576887309826384296669236699136)
private def t19 := Certificate.split 14 t17 t18
private def t20 := Certificate.split 20 t16 t19
private def t21 := Certificate.leaf (weights 29 323620241149578762974375440152473745875887684328731571104530667332301099463053718009181674042264322658615962971667798766099459821446862721634668482156392574973705147714261052158974184969517432281815645700096)
private def t22 := Certificate.split 23 t20 t21
private def t23 := Certificate.split 24 t13 t22
private def t24 := Certificate.split 25 t6 t23
private def t25 := Certificate.leaf (weights 25 3071596438371468942243145934314418976560789065000677252490396450539699574577092645481983099561457129643512090101913456380983315873555861414592440316538225203670276367845316108288)
private def t26 := Certificate.leaf (weights 28 19289269517378526083833400791046939037014078241130979809006624863556549157627610232843240240880148046974009014941331684419275584527599313897085539028730888934525224810534589596467172916583216724328448)
private def t27 := Certificate.split 32 t25 t26
private def t28 := Certificate.leaf (weights 30 8122965188724113463780976669344606605470581951316570460457413972428379293822499186541425356934884950792325065454722369123110127701030790898624617487190965105174753897073611347585016204723736776934965889574648168448)
private def t29 := Certificate.leaf (weights 27 1149799708880240632417215404954042027921250637675289113463539446334599236899209432712809277601093167395133939804641319088076823060850791497846233303566053689810760897847921153943907369746448384)
private def t30 := Certificate.split 30 t28 t29
private def t31 := Certificate.leaf (weights 27 1149730091548797606166082568157946788366362517453788480558182620537478788991912201108712182201340829014820619251570546545634024524860271703812211898258022927060202142652575615465336533468332032)
private def t32 := Certificate.split 32 t30 t31
private def t33 := Certificate.split 33 t27 t32
private def t34 := Certificate.leaf (weights 25 2058778383896742486245499575470767846365578190106287763996405566451956673721257391024160152807161981432211112333304743200353401707686364798481135874384080943744846343232831897600)
private def t35 := Certificate.leaf (weights 34 856944055267528590474537723301584291163621658910926517219379060236277726694622482871204228604392423556105465058446268378123619574553749378949688706525087198508116848116858808729256643218036720609712690457147648025620803120881044039127718199296)
private def t36 := Certificate.split 7 t34 t35
private def t37 := Certificate.leaf (weights 28 19290438072481714448244783330889887240630990048228916408478617419885239351476949226561057633279991227517836525581720429973642277608264734194963788272745607949502610381348465027473498691259703318560768)
private def t38 := Certificate.leaf (weights 28 9722306036048981429960544403972248500620649814175084015927031014920455527314434676971207658458786564491463365657332969959104710717174779532085575770655167179881337751159103890135739372730200853848064)
private def t39 := Certificate.split 32 t37 t38
private def t40 := Certificate.split 33 t36 t39
private def t41 := Certificate.leaf (weights 32 5318580979635467538719648636386450461446276760405011957161878186733017643817006887759368593941806585672579946485952926245253990608964523532441599719806820295481533529964369093896028429285478222972043583254428779682893162631823360)
private def t42 := Certificate.leaf (weights 35 14376698732505985101939500924156175566686248342970581367418077481834877325536938438321478329686433547077720152075034519618215459609388042335835449960431486765393265501725572069171269780724208481916229530090001590295931726971925293233575440141990789120)
private def t43 := Certificate.split 12 t41 t42
private def t44 := Certificate.split 13 t40 t43
private def t45 := Certificate.split 14 t33 t44
private def t46 := Certificate.split 34 t24 t45
private def t47 := Certificate.leaf (weights 31 68498886829345407448437388517629362994955539028042313611167035661041525893447577777004033302196366253978155730841145017674675486606763031770274762783080673104611003642361175093277415890234929478607984377471759545362563072)
private def t48 := Certificate.leaf (weights 30 5429446688130481909485822951279504903945331063857363897896507551675961836351365015414062846559267360444745423457713378927799767437528515892472515244991058029700829007541677434607233385563726207489597508468003061760)
private def t49 := Certificate.split 14 t47 t48
private def t50 := Certificate.leaf (weights 32 3044291792321804863738228616015876983522560061510535324644796271310044757573714188084087234026969514889873120831673684536429867303825631610897811319847191673808651407804287923707635682538261807295490628839913585275350693686837248)
private def t51 := Certificate.split 25 t49 t50
private def t52 := Certificate.leaf (weights 28 28856234139178956433592758796034848262064399777911204315013067449393791778480266083539942942371895852516912883483917570202149856480753346690767927320106255525144146538296701039200590031261063287160832)
private def t53 := Certificate.leaf (weights 20 786520952028370528227236483474503203003165745388992565995533784393994210358001494402044675833206166740968992322466139926580575244160952442880)
private def t54 := Certificate.leaf (weights 33 38358064893742285224732128982450954598246178884090086080440986255099300224322345016636744043842474444052099265449821172638688204011283275133444973908177367139321727706177416548819473377802875838254926798862032103864309372452620327739392)
private def t55 := Certificate.split 13 t53 t54
private def t56 := Certificate.split 32 t52 t55
private def t57 := Certificate.split 34 t51 t56
private def t58 := Certificate.leaf (weights 33 51073188448255119582639302142561529447000268629148830999134181689327254550306662962833718963428909722489858653132526180927546848284761418657547932332707004961165148256374086222997862150880787690478028384114854087512617002493435378237440)
private def t59 := Certificate.leaf (weights 30 5429775526907233152604692505151628975702021718327530994237186722018863161353975322362172885390651032684895607015442365016128920553388218041836891910111561927399626782583932824489772918048296204504571804294330753024)
private def t60 := Certificate.leaf (weights 32 4560607861624823515834625022775213354310484762627150431495767473181573302145431504441511819602867387906211760859178962159517679636715981171478959306048054514232806061015829540431991452643126972711620428602161057029837263418212352)
private def t61 := Certificate.split 25 t59 t60
private def t62 := Certificate.leaf (weights 31 91096515499841832470184841943170487839124790856095428707375345331865205254566500333520381297505197053883737189228203082782675016272057984138065312700708166040893759523994982383124865198823149380512988518941023677307707392)
private def t63 := Certificate.leaf (weights 31 181464964871037017543458110749264578411251967850205732572693679457933876521296789216508201049930313198175541715397885420641102869622570256286783596911361228783854061262809280262687319333593481185840104110946207354805321728)
private def t64 := Certificate.split 25 t62 t63
private def t65 := Certificate.split 28 t61 t64
private def t66 := Certificate.leaf (weights 32 3044384374795429846801471812074695887933836498652840217720819916685488075905836993662845914215731967835206723998591203260510990690282846367247663150331737222462632303201413191432348256544246554067059599620482246058374242590801920)
private def t67 := Certificate.leaf (weights 30 5429775446604747505288834951339089427928840772280453713279739955073831100267845261923017112310891004975569480589543916530245001487432104282819915513936098047315812910572471486273420586052142007246335568024503861248)
private def t68 := Certificate.leaf (weights 27 1149799674879112087631669171557042908762202676536982495352422948530597470580179334034499658441318498176068985910554830876368319935594764512070816354163232487134283325914470071790316630424174592)
private def t69 := Certificate.split 14 t67 t68
private def t70 := Certificate.split 32 t66 t69
private def t71 := Certificate.split 34 t65 t70
private def t72 := Certificate.split 31 t58 t71
private def t73 := Certificate.split 33 t57 t72
private def t74 := Certificate.split 35 t46 t73
private def t75 := Certificate.leaf (weights 32 3044199300194572020648963786064919635630506883975769640538185985721177302741905420887699168946369512272526929320962929684127784239998024368569229085426503907821218593653056878096362499505748908401482757395976879275750144130244608)
private def t76 := Certificate.leaf (weights 29 323581050105286070647758041323319714254338054005930676069102377615110934354072680544978979869521127380454340122500135504553819697098054940539747469864600448654652966280993217054244392751232732068418416558080)
private def t77 := Certificate.split 14 t75 t76
private def t78 := Certificate.leaf (weights 30 5429117849451717879687838754704332292638889887913496723268919574279841451038571931371646101415722961958627824728563749106599666916239638439438009358625449778878517759210301653473292377747871794350717689055210909696)
private def t79 := Certificate.leaf (weights 26 68525102146213303543421159686465501348492907552687422798308900093199021623986447202419597890678498006942341732936225019077124487249497511642448645148194849756476718831488261462194929664)
private def t80 := Certificate.split 33 t78 t79
private def t81 := Certificate.leaf (weights 35 28696151972080415758138268098938514676815198607710572756108845756672377845097846518447055031254134809914915640186759397083925897088987325278443001309859704395336094960241704027699516177815629352164269781319701075204938038615127739400761805131411988480)
private def t82 := Certificate.leaf (weights 27 579424963273784563047239564680427875250370862503363836882478533966079945107609170661107573069111451497508491068489891236119361371828397538560389643103815796477435773432931568382287097693741056)
private def t83 := Certificate.split 20 t81 t82
private def t84 := Certificate.leaf (weights 28 9719970066591976524179852588718268890199538683524566443790073357783041133872043175206877776567185188675602659878575154645834338715779796724718074265961450757550906344804592411110151821414383556239360)
private def t85 := Certificate.split 23 t83 t84
private def t86 := Certificate.split 24 t80 t85
private def t87 := Certificate.split 25 t77 t86
private def t88 := Certificate.leaf (weights 33 51074742481460414441889374283194457615479103336715854766134959538651281139955320753440547362069090490839257772539207920602625534369564618501522933231565303528544677364613887524512069239317642612597771341592223180473060690959989697724416)
private def t89 := Certificate.leaf (weights 36 721674739805291996122235632058182562268336900291970629483976008581415136279479726298794662313565905527485771210349964991565952719053881128860558955615738287215521667672780963249547795487494398547141828460332522548918154230101241342594758886115519105719173120)
private def t90 := Certificate.split 32 t88 t89
private def t91 := Certificate.leaf (weights 33 76509645629372515166164296793848388861829630758520318452601503295808621199013040136153380872179262820037064283023104593820023151015885949679598009192386887537884439981843286763867345192590292034179714755112705242492616601245901589102592)
private def t92 := Certificate.split 25 t90 t91
private def t93 := Certificate.leaf (weights 29 323581050084262345117128821603584944061615957742070710061524235195651954064207677370352259160054949273343988350923744917795127227689427935734994835416588768869186292529820895119007693295128967351291512668160)
private def t94 := Certificate.leaf (weights 32 3044199300172506724653305755778835173232575530225099470868152151918307865273214850850134261290808482557803838732549058488126864414954417215151316658031585294684630642308767814525742596890771346581837121213246221739444722588483584)
private def t95 := Certificate.split 31 t93 t94
private def t96 := Certificate.split 33 t92 t95
private def t97 := Certificate.split 35 t87 t96
private def t98 := Certificate.split 27 t74 t97
private def cx98 : List Row := (stage .c18).model.input
private def cx97 : List Row := ((splitRow 27).flip :: cx98)
private def cx96 : List Row := ((splitRow 35).flip :: cx97)
private def cx95 : List Row := ((splitRow 33).flip :: cx96)
private def cx94 : List Row := ((splitRow 31).flip :: cx95)
private def cx93 : List Row := (splitRow 31 :: cx95)
private def cx92 : List Row := (splitRow 33 :: cx96)
private def cx91 : List Row := ((splitRow 25).flip :: cx92)
private def cx90 : List Row := (splitRow 25 :: cx92)
private def cx89 : List Row := ((splitRow 32).flip :: cx90)
private def cx88 : List Row := (splitRow 32 :: cx90)
private def cx87 : List Row := (splitRow 35 :: cx97)
private def cx86 : List Row := ((splitRow 25).flip :: cx87)
private def cx85 : List Row := ((splitRow 24).flip :: cx86)
private def cx84 : List Row := ((splitRow 23).flip :: cx85)
private def cx83 : List Row := (splitRow 23 :: cx85)
private def cx82 : List Row := ((splitRow 20).flip :: cx83)
private def cx81 : List Row := (splitRow 20 :: cx83)
private def cx80 : List Row := (splitRow 24 :: cx86)
private def cx79 : List Row := ((splitRow 33).flip :: cx80)
private def cx78 : List Row := (splitRow 33 :: cx80)
private def cx77 : List Row := (splitRow 25 :: cx87)
private def cx76 : List Row := ((splitRow 14).flip :: cx77)
private def cx75 : List Row := (splitRow 14 :: cx77)
private def cx74 : List Row := (splitRow 27 :: cx98)
private def cx73 : List Row := ((splitRow 35).flip :: cx74)
private def cx72 : List Row := ((splitRow 33).flip :: cx73)
private def cx71 : List Row := ((splitRow 31).flip :: cx72)
private def cx70 : List Row := ((splitRow 34).flip :: cx71)
private def cx69 : List Row := ((splitRow 32).flip :: cx70)
private def cx68 : List Row := ((splitRow 14).flip :: cx69)
private def cx67 : List Row := (splitRow 14 :: cx69)
private def cx66 : List Row := (splitRow 32 :: cx70)
private def cx65 : List Row := (splitRow 34 :: cx71)
private def cx64 : List Row := ((splitRow 28).flip :: cx65)
private def cx63 : List Row := ((splitRow 25).flip :: cx64)
private def cx62 : List Row := (splitRow 25 :: cx64)
private def cx61 : List Row := (splitRow 28 :: cx65)
private def cx60 : List Row := ((splitRow 25).flip :: cx61)
private def cx59 : List Row := (splitRow 25 :: cx61)
private def cx58 : List Row := (splitRow 31 :: cx72)
private def cx57 : List Row := (splitRow 33 :: cx73)
private def cx56 : List Row := ((splitRow 34).flip :: cx57)
private def cx55 : List Row := ((splitRow 32).flip :: cx56)
private def cx54 : List Row := ((splitRow 13).flip :: cx55)
private def cx53 : List Row := (splitRow 13 :: cx55)
private def cx52 : List Row := (splitRow 32 :: cx56)
private def cx51 : List Row := (splitRow 34 :: cx57)
private def cx50 : List Row := ((splitRow 25).flip :: cx51)
private def cx49 : List Row := (splitRow 25 :: cx51)
private def cx48 : List Row := ((splitRow 14).flip :: cx49)
private def cx47 : List Row := (splitRow 14 :: cx49)
private def cx46 : List Row := (splitRow 35 :: cx74)
private def cx45 : List Row := ((splitRow 34).flip :: cx46)
private def cx44 : List Row := ((splitRow 14).flip :: cx45)
private def cx43 : List Row := ((splitRow 13).flip :: cx44)
private def cx42 : List Row := ((splitRow 12).flip :: cx43)
private def cx41 : List Row := (splitRow 12 :: cx43)
private def cx40 : List Row := (splitRow 13 :: cx44)
private def cx39 : List Row := ((splitRow 33).flip :: cx40)
private def cx38 : List Row := ((splitRow 32).flip :: cx39)
private def cx37 : List Row := (splitRow 32 :: cx39)
private def cx36 : List Row := (splitRow 33 :: cx40)
private def cx35 : List Row := ((splitRow 7).flip :: cx36)
private def cx34 : List Row := (splitRow 7 :: cx36)
private def cx33 : List Row := (splitRow 14 :: cx45)
private def cx32 : List Row := ((splitRow 33).flip :: cx33)
private def cx31 : List Row := ((splitRow 32).flip :: cx32)
private def cx30 : List Row := (splitRow 32 :: cx32)
private def cx29 : List Row := ((splitRow 30).flip :: cx30)
private def cx28 : List Row := (splitRow 30 :: cx30)
private def cx27 : List Row := (splitRow 33 :: cx33)
private def cx26 : List Row := ((splitRow 32).flip :: cx27)
private def cx25 : List Row := (splitRow 32 :: cx27)
private def cx24 : List Row := (splitRow 34 :: cx46)
private def cx23 : List Row := ((splitRow 25).flip :: cx24)
private def cx22 : List Row := ((splitRow 24).flip :: cx23)
private def cx21 : List Row := ((splitRow 23).flip :: cx22)
private def cx20 : List Row := (splitRow 23 :: cx22)
private def cx19 : List Row := ((splitRow 20).flip :: cx20)
private def cx18 : List Row := ((splitRow 14).flip :: cx19)
private def cx17 : List Row := (splitRow 14 :: cx19)
private def cx16 : List Row := (splitRow 20 :: cx20)
private def cx15 : List Row := ((splitRow 14).flip :: cx16)
private def cx14 : List Row := (splitRow 14 :: cx16)
private def cx13 : List Row := (splitRow 24 :: cx23)
private def cx12 : List Row := ((splitRow 32).flip :: cx13)
private def cx11 : List Row := ((splitRow 12).flip :: cx12)
private def cx10 : List Row := (splitRow 12 :: cx12)
private def cx9 : List Row := (splitRow 32 :: cx13)
private def cx8 : List Row := ((splitRow 33).flip :: cx9)
private def cx7 : List Row := (splitRow 33 :: cx9)
private def cx6 : List Row := (splitRow 25 :: cx24)
private def cx5 : List Row := ((splitRow 20).flip :: cx6)
private def cx4 : List Row := ((splitRow 14).flip :: cx5)
private def cx3 : List Row := (splitRow 14 :: cx5)
private def cx2 : List Row := (splitRow 20 :: cx6)
private def cx1 : List Row := ((splitRow 14).flip :: cx2)
private def cx0 : List Row := (splitRow 14 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v2,v5⟩
private theorem v7 : check cx7 t7 = true := by decide +kernel
private theorem v8 : check cx8 t8 = true := by decide +kernel
private theorem v9 : check cx9 t9 = true := Bool.and_eq_true_iff.mpr ⟨v7,v8⟩
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v10,v11⟩
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v9,v12⟩
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := by decide +kernel
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v17,v18⟩
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v16,v19⟩
private theorem v21 : check cx21 t21 = true := by decide +kernel
private theorem v22 : check cx22 t22 = true := Bool.and_eq_true_iff.mpr ⟨v20,v21⟩
private theorem v23 : check cx23 t23 = true := Bool.and_eq_true_iff.mpr ⟨v13,v22⟩
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v6,v23⟩
private theorem v25 : check cx25 t25 = true := by decide +kernel
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := Bool.and_eq_true_iff.mpr ⟨v25,v26⟩
private theorem v28 : check cx28 t28 = true := by decide +kernel
private theorem v29 : check cx29 t29 = true := by decide +kernel
private theorem v30 : check cx30 t30 = true := Bool.and_eq_true_iff.mpr ⟨v28,v29⟩
private theorem v31 : check cx31 t31 = true := by decide +kernel
private theorem v32 : check cx32 t32 = true := Bool.and_eq_true_iff.mpr ⟨v30,v31⟩
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v27,v32⟩
private theorem v34 : check cx34 t34 = true := by decide +kernel
private theorem v35 : check cx35 t35 = true := by decide +kernel
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v34,v35⟩
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := by decide +kernel
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v37,v38⟩
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v36,v39⟩
private theorem v41 : check cx41 t41 = true := by decide +kernel
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v41,v42⟩
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v40,v43⟩
private theorem v45 : check cx45 t45 = true := Bool.and_eq_true_iff.mpr ⟨v33,v44⟩
private theorem v46 : check cx46 t46 = true := Bool.and_eq_true_iff.mpr ⟨v24,v45⟩
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := Bool.and_eq_true_iff.mpr ⟨v47,v48⟩
private theorem v50 : check cx50 t50 = true := by decide +kernel
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v49,v50⟩
private theorem v52 : check cx52 t52 = true := by decide +kernel
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := Bool.and_eq_true_iff.mpr ⟨v53,v54⟩
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v52,v55⟩
private theorem v57 : check cx57 t57 = true := Bool.and_eq_true_iff.mpr ⟨v51,v56⟩
private theorem v58 : check cx58 t58 = true := by decide +kernel
private theorem v59 : check cx59 t59 = true := by decide +kernel
private theorem v60 : check cx60 t60 = true := by decide +kernel
private theorem v61 : check cx61 t61 = true := Bool.and_eq_true_iff.mpr ⟨v59,v60⟩
private theorem v62 : check cx62 t62 = true := by decide +kernel
private theorem v63 : check cx63 t63 = true := by decide +kernel
private theorem v64 : check cx64 t64 = true := Bool.and_eq_true_iff.mpr ⟨v62,v63⟩
private theorem v65 : check cx65 t65 = true := Bool.and_eq_true_iff.mpr ⟨v61,v64⟩
private theorem v66 : check cx66 t66 = true := by decide +kernel
private theorem v67 : check cx67 t67 = true := by decide +kernel
private theorem v68 : check cx68 t68 = true := by decide +kernel
private theorem v69 : check cx69 t69 = true := Bool.and_eq_true_iff.mpr ⟨v67,v68⟩
private theorem v70 : check cx70 t70 = true := Bool.and_eq_true_iff.mpr ⟨v66,v69⟩
private theorem v71 : check cx71 t71 = true := Bool.and_eq_true_iff.mpr ⟨v65,v70⟩
private theorem v72 : check cx72 t72 = true := Bool.and_eq_true_iff.mpr ⟨v58,v71⟩
private theorem v73 : check cx73 t73 = true := Bool.and_eq_true_iff.mpr ⟨v57,v72⟩
private theorem v74 : check cx74 t74 = true := Bool.and_eq_true_iff.mpr ⟨v46,v73⟩
private theorem v75 : check cx75 t75 = true := by decide +kernel
private theorem v76 : check cx76 t76 = true := by decide +kernel
private theorem v77 : check cx77 t77 = true := Bool.and_eq_true_iff.mpr ⟨v75,v76⟩
private theorem v78 : check cx78 t78 = true := by decide +kernel
private theorem v79 : check cx79 t79 = true := by decide +kernel
private theorem v80 : check cx80 t80 = true := Bool.and_eq_true_iff.mpr ⟨v78,v79⟩
private theorem v81 : check cx81 t81 = true := by decide +kernel
private theorem v82 : check cx82 t82 = true := by decide +kernel
private theorem v83 : check cx83 t83 = true := Bool.and_eq_true_iff.mpr ⟨v81,v82⟩
private theorem v84 : check cx84 t84 = true := by decide +kernel
private theorem v85 : check cx85 t85 = true := Bool.and_eq_true_iff.mpr ⟨v83,v84⟩
private theorem v86 : check cx86 t86 = true := Bool.and_eq_true_iff.mpr ⟨v80,v85⟩
private theorem v87 : check cx87 t87 = true := Bool.and_eq_true_iff.mpr ⟨v77,v86⟩
private theorem v88 : check cx88 t88 = true := by decide +kernel
private theorem v89 : check cx89 t89 = true := by decide +kernel
private theorem v90 : check cx90 t90 = true := Bool.and_eq_true_iff.mpr ⟨v88,v89⟩
private theorem v91 : check cx91 t91 = true := by decide +kernel
private theorem v92 : check cx92 t92 = true := Bool.and_eq_true_iff.mpr ⟨v90,v91⟩
private theorem v93 : check cx93 t93 = true := by decide +kernel
private theorem v94 : check cx94 t94 = true := by decide +kernel
private theorem v95 : check cx95 t95 = true := Bool.and_eq_true_iff.mpr ⟨v93,v94⟩
private theorem v96 : check cx96 t96 = true := Bool.and_eq_true_iff.mpr ⟨v92,v95⟩
private theorem v97 : check cx97 t97 = true := Bool.and_eq_true_iff.mpr ⟨v87,v96⟩
private theorem v98 : check cx98 t98 = true := Bool.and_eq_true_iff.mpr ⟨v74,v97⟩
theorem reject (x : List Int) (h : Holds (stage .c18).model.input x) : False := sound t98 v98 h
end Case18

end FleetHelpers.ElevenBroadCases
