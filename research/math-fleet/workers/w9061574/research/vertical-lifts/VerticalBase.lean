import SparseCover
import FifthCover

/-! A concrete seventh-power progression protecting a whole vertical exponent class. -/

namespace Erdos203Work.VerticalBase
open SparseCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000


def modulus : ℕ := 241756188192534689666516391806075842739680247151269894937809186984244352767805862472787532866042698265408768631051039883099391759657914454794276778970764566406922542224777286669812759109319488954132145409331034462752653819648883352158359049885967851169072525104569200187282608813362801628480989982722234309425985515219803254977360614608416699472910716852774733979235864301164239303994795161319187792033731518627750988846363446510971060325922801466836802291179439462419365225466563730859079889448578440723554703636728723540896781169801265136696006102913177173448397687310028579430018791982876067559572159987828247291512416696135151660524193617573710870568135472614766236251698601851056965270659719359059778719714209075320265934072395342042538580538360017971723499051393354682702744175652663199158589081876375793697981506690713726125002711438556977425416801359703310255529861672380641844000158609746659726431749402116754188965051700320197987144849890735720544362605060680811930002614898377942099904501090007054656649998383918567048597488876936107927206789206224543673340072839024374907467854376629042852453458938040705534649164166735710186128839220354399514155619315100987519525763209596493237260416237235483026469213274213593590086216755845969785300782397088778251473246425511037378329931884835625691078618115623549288319341721854093329393896806338968762014586920212914274437611502456082107800064399568405255854541968399759896155816093705645006926473216087951503205884570641749935397622982646203349275518939473114977518079254239643988861237499723677133451522398579281532203706650288906029681748671647233890906356504941088404850171786953473266100092386230244144712884700561667631399134743514710682926423034170529438377624989687996902151766105414620506930009598870160501440177473224410134281553488663372769865562140167670920049904608374747733635697310892116902346530294574040390244869409198899763160741651938818069016659923574041471408952788981730122577408033474487212843835275566526042295750066865334938256091611506979408188356397368237781735296979840330893537856546059957087932692268380428385802789459193752924903103175096365098077307457200639237115532943893136481205826446468261838668132816222437743383948341968355680821916559482972219644590943925568763943503751441410506976570425932996679936584972524286303579136065779643057217400794309595030626333900379710927076390453233012192988974751287652596784046239884036696625548705624617827328456824537378926633016934277827694349384947526167086484963979687286621882858771892649944710834352483528208104573675938529551124201413490

def seed : ℕ := 229075871954767796662052017113724168948686350016355845219678818784687343561534022276144507872243197896093931004898277003390470053511253101449964955103947462682377381220849170451172174030853856505973471033650929265346425323790862370598148766395043870592421471392200397367290749991135193915462432672701669834826015840233640247180275090399038742119081256483083743387278543108898796249214219492954365697112490708474728460201449483088174623315578412170081074984925001492130324021407374446223860116747539141237203171851447353313049186065220283622921762068014403034618577740152408113941222718623464430137607500245042057109675199969234711974340358939911899629286560302174433463810192273560081589521417114122869402121786126786459859277958191309905106448631102535141673185549881286502541769045154262561034847921459916082690644652303321074913002162308474258594316661478420059914435867333018014628710022489139202662089209962452476016778805625257340864522906398031676021166255338421310346253042717251203924336204813905309034417820510528936012068718574551833081271522646428735572850827493290963863005759559229335527791120537849701048051263548083398594838524124237651887653489322869555934950049142713873823422892067258155769618471103835666601817973320632007487639890083549557679609974273957387714905298082307977146403401261509002791989079031890963365372843921564728263599018446477781251265247121057249655581164822254498803162612361465750963155859680470232311104065232606777302418384770137812352613181007174240021222681769325960403610558760955263117596449731939141892687727241057065752840974414458143149855007173789143005493930094279365241755431897445435514107389660002094115105311025773933480886298010295573029173504964336538818448668315155282859658185450159159503972480519519385268291232276650179432631268055029020055017094979231039412624619526794634759425629257900472706766927526952173220359326960369208295206929942353486487298295403623066509583844574695515744346770294436795883520690637219934045496321540977493689456102353783895002372381837164895731082417538858303587417322674316857962825020354394014429889029078812993897399244352424544800387775578592337377550493972198386651723130687236946177908049296824398257868957991338303603926254010696760269431702539793181214964289613902586870558853548590299862330929931998754619666754854333179886328525869001776983159942925763055983800790096476042311566555578359499095206769173692427250410837472100964102080243162269750079829118728033654284655809282857987378553819385421609942000432919250018380113775678735450272101232994323529761220894863817

def period : ℕ := 427041240845825849716130451639343105234441193162377782905887479632336192444797621987554370614358108466214774304497080160731595846246553665946086853337819853775656923825037017563359639979709417659894534536139325094342862557695124589592970436280512734784666008490292577480789131463075192481942238973165196938386698367294728301630372433339341378291983002344601121659782348572690481964807059194677757254332851284481428659258091258241700088768094895176093735212210915223469351465032910364854125422648150375745163550113116266572888583793344048949456871739254961631345984954129196601300505724716615824779038236669052987201314572052419318924579146718465134450335385448706674561423681868824044139906236646077409070419816239237769590031525507680870265960356765397525498505701193785610493048952132014199404933496330073786482875052056310363576559554729825471051183593395787154356624584226883878912495015611904173148290786641927515063824530840982305341446983847121342693422690861408570753352055576763246340133529644576959588596483878988530638192397725868384877846085106919389393218546381151259445321681945234531061438075056592308101120000

def multiplier : ℕ := seed ^ 7

def inverseSeven : ℕ := 305029457747018464082950322599530789453172280830269844932776771165954423174855444276824550438827220333010553074640771543379711318747538332818633466669871324125469231303597869688114028556935298328496096097242375067387758969782231849709264597343223381989047148921637555343420808187910851772815884980832283527419070262353377358307408880956672413065702144531857944042701677551921772832005042281912683753094893774629591899470065184458357206262924925125781239437293510873906679617880650260610089587605821696960831107223654476123491845566674320678183479813753544022389989252949426143786075517654725589127884454763609276572367551466013799231842247656046524607382418177647624686731201334874317242790169032912435050299868742312692564308232505486335904257397689569661070361215138418293209320680094295856717809640235766990344910751468793116840399681949875336465131138139847967397588988733488484937496439722788695105921990458519653617017522029273075243890702747943816209587636329577550538108611126259461671523949746126399706140345627848950455851712661334560627032917933513849566584675986536613889515487103738950758170053611851648643657143

private def raw : Array Row := #[
  ⟨0,4,5⟩,
  ⟨4,5,31⟩,
  ⟨5,8,17⟩,
  ⟨2,9,73⟩,
  ⟨1,10,11⟩,
  ⟨4,11,23⟩,
  ⟨3,15,151⟩,
  ⟨9,16,257⟩,
  ⟨3,18,19⟩,
  ⟨18,20,41⟩,
  ⟨3,22,683⟩,
  ⟨23,24,241⟩,
  ⟨2,25,601⟩,
  ⟨12,25,1801⟩,
  ⟨14,32,65537⟩,
  ⟨13,33,599479⟩,
  ⟨14,36,37⟩,
  ⟨6,40,61681⟩,
  ⟨7,44,2113⟩,
  ⟨22,50,4051⟩,
  ⟨47,50,251⟩,
  ⟨5,55,201961⟩,
  ⟨38,55,3191⟩,
  ⟨27,64,6700417⟩,
  ⟨54,64,641⟩,
  ⟨53,66,67⟩,
  ⟨57,66,20857⟩,
  ⟨26,72,38737⟩,
  ⟨26,80,4278255361⟩,
  ⟨19,88,353⟩,
  ⟨41,88,2931542417⟩,
  ⟨34,96,193⟩,
  ⟨66,96,22253377⟩,
  ⟨6,99,153649⟩,
  ⟨72,99,33057806959⟩,
  ⟨7,100,101⟩,
  ⟨17,100,268501⟩,
  ⟨42,100,8101⟩,
  ⟨45,110,48912491⟩,
  ⟨90,120,4562284561⟩,
  ⟨76,121,727⟩,
  ⟨87,121,1786393878363164227858270210279⟩,
  ⟨32,125,269089806001⟩,
  ⟨107,125,4710883168879506001⟩,
  ⟨73,132,312709⟩,
  ⟨117,132,4327489⟩,
  ⟨67,150,1133836730401⟩,
  ⟨30,160,414721⟩,
  ⟨70,160,44479210368001⟩,
  ⟨23,165,2048568835297380486760231⟩,
  ⟨77,198,5347⟩,
  ⟨161,198,242099935645987⟩,
  ⟨25,200,340801⟩,
  ⟨57,200,2787601⟩,
  ⟨67,200,401⟩,
  ⟨105,200,3173389601⟩,
  ⟨53,220,415878438361⟩,
  ⟨163,220,3630105520141⟩,
  ⟨10,240,394783681⟩,
  ⟨130,240,46908728641⟩,
  ⟨131,242,117371⟩,
  ⟨82,250,5519485418336288303251⟩,
  ⟨127,264,1761345169⟩,
  ⟨55,300,13334701⟩,
  ⟨175,300,63901⟩,
  ⟨267,300,1201⟩,
  ⟨150,320,3602561⟩,
  ⟨133,330,2252127523412251⟩,
  ⟨32,363,75824014993⟩,
  ⟨153,363,7593961⟩,
  ⟨274,363,8713⟩,
  ⟨362,363,335694389427634954071771421573041823051433281⟩,
  ⟨99,396,8463901912489⟩,
  ⟨143,396,15975607282273⟩,
  ⟨231,396,235621⟩,
  ⟨293,396,42373⟩,
  ⟨33,440,3404676001⟩,
  ⟨63,440,11035465708081⟩,
  ⟨83,440,109121⟩,
  ⟨415,440,148721⟩,
  ⟨435,440,2546717317681681⟩,
  ⟨306,480,23041⟩,
  ⟨466,480,14768784307009061644318236958041601⟩,
  ⟨219,484,4036962584010807014809213⟩,
  ⟨351,484,1339272539833668386958920468400193⟩,
  ⟨461,484,91961⟩,
  ⟨182,500,3775501⟩,
  ⟨17,528,16875081675650881⟩,
  ⟨185,550,1657154808755021818820630633083400618861135574408955395309601⟩,
  ⟨43,605,5448351236315742026827470749290138552538510376598571254569437566703575251869691806410089694456327608528590739813981151⟩,
  ⟨285,605,3631⟩,
  ⟨538,605,143448045841⟩,
  ⟨132,625,18152902839291497575027462639977160832701118299213751⟩,
  ⟨257,625,573759820507018639639785001⟩,
  ⟨507,625,1277297679372570001⟩,
  ⟨55,660,13379250952981⟩,
  ⟨75,660,12127627350301⟩,
  ⟨583,660,391249826881⟩,
  ⟨123,704,441995541378330835457⟩,
  ⟨299,704,1258753⟩,
  ⟨651,704,1409⟩,
  ⟨65,726,39699266645852731908271396177298928124355765422009⟩,
  ⟨307,726,2179⟩,
  ⟨549,726,19488182484739⟩,
  ⟨35,880,127886114126296744221796660380215073025601⟩,
  ⟨145,880,89119361⟩,
  ⟨673,880,47521⟩,
  ⟨241,968,8469440919770574005769693908434732506225873994236085602665729⟩,
  ⟨263,968,33186913⟩,
  ⟨505,968,209089⟩,
  ⟨593,968,38608979869428210686559330362638245355335498797441⟩,
  ⟨747,968,1251287137⟩,
  ⟨193,1056,155251136815444024315833387060599471617⟩,
  ⟨721,1056,190507963147393⟩,
  ⟨165,1100,225117233926884384606401⟩,
  ⟨295,1100,12101⟩,
  ⟨385,1100,1905911178138824081520901⟩,
  ⟨515,1100,698617420601⟩,
  ⟨845,1100,35201⟩,
  ⟨1065,1100,18735216413769901⟩,
  ⟨175,1210,715726621375769988310557612811⟩,
  ⟨382,1250,23072017280360209143853190404178284560740949254655131346786858037350918591251⟩,
  ⟨632,1250,619324035675566251⟩,
  ⟨563,1320,14736481⟩,
  ⟨483,1452,11617⟩,
  ⟨967,1452,1453⟩,
  ⟨2145,2200,567601⟩]

private def powers : Array ℕ := #[
  4,
  30,
  16,
  72,
  10,
  22,
  150,
  256,
  18,
  40,
  682,
  240,
  600,
  1800,
  65536,
  599478,
  36,
  61680,
  2112,
  4050,
  250,
  201960,
  3190,
  6700416,
  640,
  66,
  20856,
  38736,
  4278255360,
  352,
  2931542416,
  192,
  22253376,
  153648,
  33057806958,
  100,
  268500,
  8100,
  48912490,
  4562284560,
  726,
  1786393878363164227858270210278,
  269089806000,
  4710883168879506000,
  312708,
  4327488,
  1133836730400,
  414720,
  44479210368000,
  2048568835297380486760230,
  5346,
  242099935645986,
  340800,
  2787600,
  400,
  3173389600,
  59411205480,
  3630105520140,
  394783680,
  46908728640,
  117370,
  5519485418336288303250,
  1761345168,
  13334700,
  63900,
  1200,
  3602560,
  2252127523412250,
  75824014992,
  7593960,
  8712,
  335694389427634954071771421573041823051433280,
  8463901912488,
  15975607282272,
  33660,
  42372,
  3404676000,
  11035465708080,
  109120,
  148720,
  2546717317681680,
  23040,
  14768784307009061644318236958041600,
  4036962584010807014809212,
  1339272539833668386958920468400192,
  91960,
  3775500,
  16875081675650880,
  1657154808755021818820630633083400618861135574408955395309600,
  5448351236315742026827470749290138552538510376598571254569437566703575251869691806410089694456327608528590739813981150,
  3630,
  143448045840,
  18152902839291497575027462639977160832701118299213750,
  573759820507018639639785000,
  1277297679372570000,
  13379250952980,
  1732518192900,
  391249826880,
  441995541378330835456,
  1258752,
  1408,
  39699266645852731908271396177298928124355765422008,
  2178,
  19488182484738,
  127886114126296744221796660380215073025600,
  89119360,
  47520,
  8469440919770574005769693908434732506225873994236085602665728,
  33186912,
  209088,
  38608979869428210686559330362638245355335498797440,
  1251287136,
  155251136815444024315833387060599471616,
  190507963147392,
  225117233926884384606400,
  12100,
  1905911178138824081520900,
  698617420600,
  35200,
  18735216413769900,
  715726621375769988310557612810,
  23072017280360209143853190404178284560740949254655131346786858037350918591250,
  619324035675566250,
  14736480,
  11616,
  1452,
  567600]

def rows (i : Fin 127) : Row := raw[i.val]'i.isLt

private def threePeriod (i : Fin 127) : ℕ := powers[i.val]'i.isLt

private theorem cell003 : Covers rows 4 0 := by
  exact leaf rows (⟨0,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell006 : Covers rows 100 2 := by
  exact leaf rows (⟨12,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell007 : Covers rows 100 22 := by
  exact leaf rows (⟨19,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell008 : Covers rows 100 42 := by
  exact leaf rows (⟨37,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell009 : Covers rows 100 62 := by
  exact leaf rows (⟨13,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell011 : Covers rows 500 82 := by
  exact leaf rows (⟨61,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell012 : Covers rows 500 182 := by
  exact leaf rows (⟨86,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell013 : Covers rows 500 282 := by
  exact leaf rows (⟨42,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell015 : Covers rows 2500 382 := by
  exact leaf rows (⟨121,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell016 : Covers rows 2500 882 := by
  exact leaf rows (⟨93,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell017 : Covers rows 2500 1382 := by
  exact leaf rows (⟨92,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell018 : Covers rows 2500 1882 := by
  exact leaf rows (⟨122,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell019 : Covers rows 2500 2382 := by
  exact leaf rows (⟨94,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell014 : Covers rows 500 382 := by
  apply SparseCover.split rows 5 (by decide)
  intro j
  fin_cases j
  · exact cell015
  · exact cell016
  · exact cell017
  · exact cell018
  · exact cell019

private theorem cell020 : Covers rows 500 482 := by
  exact leaf rows (⟨43,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell010 : Covers rows 100 82 := by
  apply SparseCover.split rows 5 (by decide)
  intro j
  fin_cases j
  · exact cell011
  · exact cell012
  · exact cell013
  · exact cell014
  · exact cell020

private theorem cell005 : Covers rows 20 2 := by
  apply SparseCover.split rows 5 (by decide)
  intro j
  fin_cases j
  · exact cell006
  · exact cell007
  · exact cell008
  · exact cell009
  · exact cell010

private theorem cell022 : Covers rows 40 6 := by
  exact leaf rows (⟨17,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell024 : Covers rows 80 26 := by
  exact leaf rows (⟨28,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell027 : Covers rows 480 66 := by
  exact leaf rows (⟨32,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell028 : Covers rows 480 306 := by
  exact leaf rows (⟨81,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell026 : Covers rows 240 66 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell027
  · exact cell028

private theorem cell030 : Covers rows 720 146 := by
  exact leaf rows (⟨3,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell031 : Covers rows 720 386 := by
  exact leaf rows (⟨27,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell032 : Covers rows 720 626 := by
  exact leaf rows (⟨16,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell029 : Covers rows 240 146 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell030
  · exact cell031
  · exact cell032

private theorem cell034 : Covers rows 480 226 := by
  exact leaf rows (⟨31,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell035 : Covers rows 480 466 := by
  exact leaf rows (⟨82,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell033 : Covers rows 240 226 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell034
  · exact cell035

private theorem cell025 : Covers rows 80 66 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell026
  · exact cell029
  · exact cell033

private theorem cell023 : Covers rows 40 26 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell024
  · exact cell025

private theorem cell021 : Covers rows 20 6 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell022
  · exact cell023

private theorem cell039 : Covers rows 240 10 := by
  exact leaf rows (⟨58,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell040 : Covers rows 240 130 := by
  exact leaf rows (⟨59,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell038 : Covers rows 120 10 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell039
  · exact cell040

private theorem cell042 : Covers rows 360 50 := by
  exact leaf rows (⟨16,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell043 : Covers rows 360 170 := by
  exact leaf rows (⟨27,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell044 : Covers rows 360 290 := by
  exact leaf rows (⟨3,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell041 : Covers rows 120 50 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell042
  · exact cell043
  · exact cell044

private theorem cell045 : Covers rows 120 90 := by
  exact leaf rows (⟨39,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell037 : Covers rows 40 10 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell038
  · exact cell041
  · exact cell045

private theorem cell048 : Covers rows 160 30 := by
  exact leaf rows (⟨47,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell049 : Covers rows 160 110 := by
  exact leaf rows (⟨14,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell047 : Covers rows 80 30 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell048
  · exact cell049

private theorem cell051 : Covers rows 160 70 := by
  exact leaf rows (⟨48,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell053 : Covers rows 320 150 := by
  exact leaf rows (⟨66,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell054 : Covers rows 320 310 := by
  exact leaf rows (⟨24,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell052 : Covers rows 160 150 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell053
  · exact cell054

private theorem cell050 : Covers rows 80 70 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell051
  · exact cell052

private theorem cell046 : Covers rows 40 30 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell047
  · exact cell050

private theorem cell036 : Covers rows 20 10 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell037
  · exact cell046

private theorem cell055 : Covers rows 20 14 := by
  exact leaf rows (⟨1,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell056 : Covers rows 20 18 := by
  exact leaf rows (⟨9,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell004 : Covers rows 4 2 := by
  apply SparseCover.split rows 5 (by decide)
  intro j
  fin_cases j
  · exact cell005
  · exact cell021
  · exact cell036
  · exact cell055
  · exact cell056

private theorem cell002 : Covers rows 2 0 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell003
  · exact cell004

private theorem cell058 : Covers rows 10 1 := by
  exact leaf rows (⟨4,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell060 : Covers rows 30 3 := by
  exact leaf rows (⟨6,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell062 : Covers rows 330 13 := by
  exact leaf rows (⟨15,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell064 : Covers rows 3630 43 := by
  exact leaf rows (⟨89,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell065 : Covers rows 3630 373 := by
  exact leaf rows (⟨60,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell067 : Covers rows 7260 703 := by
  exact leaf rows (⟨83,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell068 : Covers rows 7260 4333 := by
  exact leaf rows (⟨85,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell066 : Covers rows 3630 703 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell067
  · exact cell068

private theorem cell069 : Covers rows 3630 1033 := by
  exact leaf rows (⟨102,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell070 : Covers rows 3630 1363 := by
  exact leaf rows (⟨70,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell073 : Covers rows 14520 1693 := by
  exact leaf rows (⟨2,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell074 : Covers rows 14520 8953 := by
  exact leaf rows (⟨107,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell072 : Covers rows 7260 1693 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell073
  · exact cell074

private theorem cell075 : Covers rows 7260 5323 := by
  exact leaf rows (⟨125,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell071 : Covers rows 3630 1693 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell072
  · exact cell075

private theorem cell076 : Covers rows 3630 2023 := by
  exact leaf rows (⟨41,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell077 : Covers rows 3630 2353 := by
  exact leaf rows (⟨91,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell080 : Covers rows 14520 2683 := by
  exact leaf rows (⟨111,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell081 : Covers rows 14520 9943 := by
  exact leaf rows (⟨108,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell079 : Covers rows 7260 2683 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell080
  · exact cell081

private theorem cell083 : Covers rows 14520 6313 := by
  exact leaf rows (⟨109,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell084 : Covers rows 14520 13573 := by
  exact leaf rows (⟨2,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell082 : Covers rows 7260 6313 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell083
  · exact cell084

private theorem cell078 : Covers rows 3630 2683 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell079
  · exact cell082

private theorem cell087 : Covers rows 14520 3013 := by
  exact leaf rows (⟨2,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell088 : Covers rows 14520 10273 := by
  exact leaf rows (⟨110,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell086 : Covers rows 7260 3013 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell087
  · exact cell088

private theorem cell089 : Covers rows 7260 6643 := by
  exact leaf rows (⟨84,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell085 : Covers rows 3630 3013 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell086
  · exact cell089

private theorem cell090 : Covers rows 3630 3343 := by
  exact leaf rows (⟨40,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell063 : Covers rows 330 43 := by
  apply SparseCover.split rows 11 (by decide)
  intro j
  fin_cases j
  · exact cell064
  · exact cell065
  · exact cell066
  · exact cell069
  · exact cell070
  · exact cell071
  · exact cell076
  · exact cell077
  · exact cell078
  · exact cell085
  · exact cell090

private theorem cell092 : Covers rows 660 73 := by
  exact leaf rows (⟨44,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell093 : Covers rows 660 403 := by
  exact leaf rows (⟨18,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell091 : Covers rows 330 73 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell092
  · exact cell093

private theorem cell094 : Covers rows 330 103 := by
  exact leaf rows (⟨5,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell095 : Covers rows 330 133 := by
  exact leaf rows (⟨67,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell097 : Covers rows 660 163 := by
  exact leaf rows (⟨57,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell098 : Covers rows 660 493 := by
  exact leaf rows (⟨56,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell096 : Covers rows 330 163 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell097
  · exact cell098

private theorem cell103 : Covers rows 5280 193 := by
  exact leaf rows (⟨112,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell104 : Covers rows 5280 2833 := by
  exact leaf rows (⟨113,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell102 : Covers rows 2640 193 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell103
  · exact cell104

private theorem cell105 : Covers rows 2640 1513 := by
  exact leaf rows (⟨7,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell101 : Covers rows 1320 193 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell102
  · exact cell105

private theorem cell106 : Covers rows 1320 853 := by
  exact leaf rows (⟨2,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell100 : Covers rows 660 193 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell101
  · exact cell106

private theorem cell108 : Covers rows 1320 523 := by
  exact leaf rows (⟨78,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell109 : Covers rows 1320 1183 := by
  exact leaf rows (⟨62,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell107 : Covers rows 660 523 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell108
  · exact cell109

private theorem cell099 : Covers rows 330 193 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell100
  · exact cell107

private theorem cell110 : Covers rows 330 223 := by
  exact leaf rows (⟨10,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell113 : Covers rows 1320 253 := by
  exact leaf rows (⟨2,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell114 : Covers rows 1320 913 := by
  exact leaf rows (⟨76,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell112 : Covers rows 660 253 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell113
  · exact cell114

private theorem cell115 : Covers rows 660 583 := by
  exact leaf rows (⟨97,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell111 : Covers rows 330 253 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell112
  · exact cell115

private theorem cell118 : Covers rows 1320 283 := by
  exact leaf rows (⟨29,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell119 : Covers rows 1320 943 := by
  exact leaf rows (⟨77,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell117 : Covers rows 660 283 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell118
  · exact cell119

private theorem cell121 : Covers rows 1320 613 := by
  exact leaf rows (⟨2,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell122 : Covers rows 1320 1273 := by
  exact leaf rows (⟨30,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell120 : Covers rows 660 613 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell121
  · exact cell122

private theorem cell116 : Covers rows 330 283 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell117
  · exact cell120

private theorem cell123 : Covers rows 330 313 := by
  exact leaf rows (⟨22,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell061 : Covers rows 30 13 := by
  apply SparseCover.split rows 11 (by decide)
  intro j
  fin_cases j
  · exact cell062
  · exact cell063
  · exact cell091
  · exact cell094
  · exact cell095
  · exact cell096
  · exact cell099
  · exact cell110
  · exact cell111
  · exact cell116
  · exact cell123

private theorem cell126 : Covers rows 660 23 := by
  exact leaf rows (⟨49,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell128 : Covers rows 1320 83 := by
  exact leaf rows (⟨78,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell129 : Covers rows 1320 743 := by
  exact leaf rows (⟨11,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell127 : Covers rows 660 83 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell128
  · exact cell129

private theorem cell131 : Covers rows 1980 143 := by
  exact leaf rows (⟨73,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell132 : Covers rows 1980 803 := by
  exact leaf rows (⟨3,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell133 : Covers rows 1980 1463 := by
  exact leaf rows (⟨50,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell130 : Covers rows 660 143 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell131
  · exact cell132
  · exact cell133

private theorem cell134 : Covers rows 660 203 := by
  exact leaf rows (⟨22,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell137 : Covers rows 14520 263 := by
  exact leaf rows (⟨11,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell138 : Covers rows 14520 7523 := by
  exact leaf rows (⟨111,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell136 : Covers rows 7260 263 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell137
  · exact cell138

private theorem cell139 : Covers rows 7260 923 := by
  exact leaf rows (⟨40,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell140 : Covers rows 7260 1583 := by
  exact leaf rows (⟨60,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell141 : Covers rows 7260 2243 := by
  exact leaf rows (⟨101,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell142 : Covers rows 7260 2903 := by
  exact leaf rows (⟨71,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell143 : Covers rows 7260 3563 := by
  exact leaf rows (⟨91,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell144 : Covers rows 7260 4223 := by
  exact leaf rows (⟨84,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell145 : Covers rows 7260 4883 := by
  exact leaf rows (⟨89,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell146 : Covers rows 7260 5543 := by
  exact leaf rows (⟨83,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell147 : Covers rows 7260 6203 := by
  exact leaf rows (⟨68,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell148 : Covers rows 7260 6863 := by
  exact leaf rows (⟨41,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell135 : Covers rows 660 263 := by
  apply SparseCover.split rows 11 (by decide)
  intro j
  fin_cases j
  · exact cell136
  · exact cell139
  · exact cell140
  · exact cell141
  · exact cell142
  · exact cell143
  · exact cell144
  · exact cell145
  · exact cell146
  · exact cell147
  · exact cell148

private theorem cell149 : Covers rows 660 323 := by
  exact leaf rows (⟨5,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell150 : Covers rows 660 383 := by
  exact leaf rows (⟨25,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell151 : Covers rows 660 443 := by
  exact leaf rows (⟨10,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell153 : Covers rows 1320 503 := by
  exact leaf rows (⟨11,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell154 : Covers rows 1320 1163 := by
  exact leaf rows (⟨29,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell152 : Covers rows 660 503 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell153
  · exact cell154

private theorem cell156 : Covers rows 1320 563 := by
  exact leaf rows (⟨123,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell157 : Covers rows 1320 1223 := by
  exact leaf rows (⟨11,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell155 : Covers rows 660 563 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell156
  · exact cell157

private theorem cell158 : Covers rows 660 623 := by
  exact leaf rows (⟨18,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell125 : Covers rows 60 23 := by
  apply SparseCover.split rows 11 (by decide)
  intro j
  fin_cases j
  · exact cell126
  · exact cell127
  · exact cell130
  · exact cell134
  · exact cell135
  · exact cell149
  · exact cell150
  · exact cell151
  · exact cell152
  · exact cell155
  · exact cell158

private theorem cell160 : Covers rows 120 53 := by
  exact leaf rows (⟨2,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell162 : Covers rows 1320 113 := by
  exact leaf rows (⟨10,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell164 : Covers rows 2640 233 := by
  exact leaf rows (⟨7,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell165 : Covers rows 2640 1553 := by
  exact leaf rows (⟨106,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell163 : Covers rows 1320 233 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell164
  · exact cell165

private theorem cell166 : Covers rows 1320 353 := by
  exact leaf rows (⟨49,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell167 : Covers rows 1320 473 := by
  exact leaf rows (⟨76,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell169 : Covers rows 14520 593 := by
  exact leaf rows (⟨110,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell170 : Covers rows 14520 1913 := by
  exact leaf rows (⟨85,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell171 : Covers rows 14520 3233 := by
  exact leaf rows (⟨41,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell172 : Covers rows 14520 4553 := by
  exact leaf rows (⟨40,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell173 : Covers rows 14520 5873 := by
  exact leaf rows (⟨101,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell174 : Covers rows 14520 7193 := by
  exact leaf rows (⟨91,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell175 : Covers rows 14520 8513 := by
  exact leaf rows (⟨89,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell176 : Covers rows 14520 9833 := by
  exact leaf rows (⟨68,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell177 : Covers rows 14520 11153 := by
  exact leaf rows (⟨109,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell178 : Covers rows 14520 12473 := by
  exact leaf rows (⟨60,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell179 : Covers rows 14520 13793 := by
  exact leaf rows (⟨71,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell168 : Covers rows 1320 593 := by
  apply SparseCover.split rows 11 (by decide)
  intro j
  fin_cases j
  · exact cell169
  · exact cell170
  · exact cell171
  · exact cell172
  · exact cell173
  · exact cell174
  · exact cell175
  · exact cell176
  · exact cell177
  · exact cell178
  · exact cell179

private theorem cell180 : Covers rows 1320 713 := by
  exact leaf rows (⟨25,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell181 : Covers rows 1320 833 := by
  exact leaf rows (⟨30,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell183 : Covers rows 3960 953 := by
  exact leaf rows (⟨51,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell184 : Covers rows 3960 2273 := by
  exact leaf rows (⟨75,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell185 : Covers rows 3960 3593 := by
  exact leaf rows (⟨3,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell182 : Covers rows 1320 953 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell183
  · exact cell184
  · exact cell185

private theorem cell187 : Covers rows 2640 1073 := by
  exact leaf rows (⟨87,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell188 : Covers rows 2640 2393 := by
  exact leaf rows (⟨7,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell186 : Covers rows 1320 1073 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell187
  · exact cell188

private theorem cell189 : Covers rows 1320 1193 := by
  exact leaf rows (⟨22,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell190 : Covers rows 1320 1313 := by
  exact leaf rows (⟨5,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell161 : Covers rows 120 113 := by
  apply SparseCover.split rows 11 (by decide)
  intro j
  fin_cases j
  · exact cell162
  · exact cell163
  · exact cell166
  · exact cell167
  · exact cell168
  · exact cell180
  · exact cell181
  · exact cell182
  · exact cell186
  · exact cell189
  · exact cell190

private theorem cell159 : Covers rows 60 53 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell160
  · exact cell161

private theorem cell124 : Covers rows 30 23 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell125
  · exact cell159

private theorem cell059 : Covers rows 10 3 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell060
  · exact cell061
  · exact cell124

private theorem cell193 : Covers rows 40 5 := by
  exact leaf rows (⟨2,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell195 : Covers rows 440 25 := by
  exact leaf rows (⟨10,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell198 : Covers rows 14520 65 := by
  exact leaf rows (⟨101,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell199 : Covers rows 14520 4905 := by
  exact leaf rows (⟨103,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell200 : Covers rows 14520 9745 := by
  exact leaf rows (⟨102,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell197 : Covers rows 4840 65 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell198
  · exact cell199
  · exact cell200

private theorem cell201 : Covers rows 4840 505 := by
  exact leaf rows (⟨109,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell202 : Covers rows 4840 945 := by
  exact leaf rows (⟨85,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell203 : Covers rows 4840 1385 := by
  exact leaf rows (⟨120,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell204 : Covers rows 4840 1825 := by
  exact leaf rows (⟨60,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell205 : Covers rows 4840 2265 := by
  exact leaf rows (⟨41,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell206 : Covers rows 4840 2705 := by
  exact leaf rows (⟨90,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell207 : Covers rows 4840 3145 := by
  exact leaf rows (⟨107,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell208 : Covers rows 4840 3585 := by
  exact leaf rows (⟨40,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell210 : Covers rows 14520 4025 := by
  exact leaf rows (⟨68,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell211 : Covers rows 14520 8865 := by
  exact leaf rows (⟨69,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell212 : Covers rows 14520 13705 := by
  exact leaf rows (⟨70,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell209 : Covers rows 4840 4025 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell210
  · exact cell211
  · exact cell212

private theorem cell213 : Covers rows 4840 4465 := by
  exact leaf rows (⟨110,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell196 : Covers rows 440 65 := by
  apply SparseCover.split rows 11 (by decide)
  intro j
  fin_cases j
  · exact cell197
  · exact cell201
  · exact cell202
  · exact cell203
  · exact cell204
  · exact cell205
  · exact cell206
  · exact cell207
  · exact cell208
  · exact cell209
  · exact cell213

private theorem cell215 : Covers rows 880 105 := by
  exact leaf rows (⟨7,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell217 : Covers rows 2640 545 := by
  exact leaf rows (⟨87,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell219 : Covers rows 7920 1425 := by
  exact leaf rows (⟨8,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell220 : Covers rows 7920 4065 := by
  exact leaf rows (⟨33,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell221 : Covers rows 7920 6705 := by
  exact leaf rows (⟨34,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell218 : Covers rows 2640 1425 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell219
  · exact cell220
  · exact cell221

private theorem cell223 : Covers rows 5280 2305 := by
  exact leaf rows (⟨112,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell224 : Covers rows 5280 4945 := by
  exact leaf rows (⟨113,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell222 : Covers rows 2640 2305 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell223
  · exact cell224

private theorem cell216 : Covers rows 880 545 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell217
  · exact cell218
  · exact cell222

private theorem cell214 : Covers rows 440 105 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell215
  · exact cell216

private theorem cell226 : Covers rows 880 145 := by
  exact leaf rows (⟨105,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell227 : Covers rows 880 585 := by
  exact leaf rows (⟨7,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell225 : Covers rows 440 145 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell226
  · exact cell227

private theorem cell229 : Covers rows 2200 185 := by
  exact leaf rows (⟨88,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell230 : Covers rows 2200 625 := by
  exact leaf rows (⟨52,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell231 : Covers rows 2200 1065 := by
  exact leaf rows (⟨119,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell232 : Covers rows 2200 1505 := by
  exact leaf rows (⟨55,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell233 : Covers rows 2200 1945 := by
  exact leaf rows (⟨118,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell228 : Covers rows 440 185 := by
  apply SparseCover.split rows 5 (by decide)
  intro j
  fin_cases j
  · exact cell229
  · exact cell230
  · exact cell231
  · exact cell232
  · exact cell233

private theorem cell234 : Covers rows 440 225 := by
  exact leaf rows (⟨21,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell235 : Covers rows 440 265 := by
  exact leaf rows (⟨38,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell236 : Covers rows 440 305 := by
  exact leaf rows (⟨30,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell237 : Covers rows 440 345 := by
  exact leaf rows (⟨5,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell239 : Covers rows 2200 385 := by
  exact leaf rows (⟨116,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell240 : Covers rows 2200 825 := by
  exact leaf rows (⟨52,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell241 : Covers rows 2200 1265 := by
  exact leaf rows (⟨114,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell242 : Covers rows 2200 1705 := by
  exact leaf rows (⟨55,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell243 : Covers rows 2200 2145 := by
  exact leaf rows (⟨126,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell238 : Covers rows 440 385 := by
  apply SparseCover.split rows 5 (by decide)
  intro j
  fin_cases j
  · exact cell239
  · exact cell240
  · exact cell241
  · exact cell242
  · exact cell243

private theorem cell246 : Covers rows 3960 425 := by
  exact leaf rows (⟨3,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell247 : Covers rows 3960 1745 := by
  exact leaf rows (⟨51,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell248 : Covers rows 3960 3065 := by
  exact leaf rows (⟨75,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell245 : Covers rows 1320 425 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell246
  · exact cell247
  · exact cell248

private theorem cell249 : Covers rows 1320 865 := by
  exact leaf rows (⟨44,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell250 : Covers rows 1320 1305 := by
  exact leaf rows (⟨45,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell244 : Covers rows 440 425 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell245
  · exact cell249
  · exact cell250

private theorem cell194 : Covers rows 40 25 := by
  apply SparseCover.split rows 11 (by decide)
  intro j
  fin_cases j
  · exact cell195
  · exact cell196
  · exact cell214
  · exact cell225
  · exact cell228
  · exact cell234
  · exact cell235
  · exact cell236
  · exact cell237
  · exact cell238
  · exact cell244

private theorem cell192 : Covers rows 20 5 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell193
  · exact cell194

private theorem cell252 : Covers rows 220 15 := by
  exact leaf rows (⟨5,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell256 : Covers rows 2640 35 := by
  exact leaf rows (⟨104,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell259 : Covers rows 10560 1355 := by
  exact leaf rows (⟨100,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell260 : Covers rows 10560 6635 := by
  exact leaf rows (⟨99,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell258 : Covers rows 5280 1355 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell259
  · exact cell260

private theorem cell262 : Covers rows 10560 3995 := by
  exact leaf rows (⟨23,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell263 : Covers rows 10560 9275 := by
  exact leaf rows (⟨98,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell261 : Covers rows 5280 3995 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell262
  · exact cell263

private theorem cell257 : Covers rows 2640 1355 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell258
  · exact cell261

private theorem cell255 : Covers rows 1320 35 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell256
  · exact cell257

private theorem cell264 : Covers rows 1320 695 := by
  exact leaf rows (⟨11,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell254 : Covers rows 660 35 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell255
  · exact cell264

private theorem cell265 : Covers rows 660 255 := by
  exact leaf rows (⟨26,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell266 : Covers rows 660 475 := by
  exact leaf rows (⟨15,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell253 : Covers rows 220 35 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell254
  · exact cell265
  · exact cell266

private theorem cell268 : Covers rows 660 55 := by
  exact leaf rows (⟨95,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell270 : Covers rows 1980 275 := by
  exact leaf rows (⟨50,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell271 : Covers rows 1980 935 := by
  exact leaf rows (⟨73,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell272 : Covers rows 1980 1595 := by
  exact leaf rows (⟨3,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell269 : Covers rows 660 275 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell270
  · exact cell271
  · exact cell272

private theorem cell274 : Covers rows 1980 495 := by
  exact leaf rows (⟨72,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell275 : Covers rows 1980 1155 := by
  exact leaf rows (⟨8,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell276 : Covers rows 1980 1815 := by
  exact leaf rows (⟨74,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell273 : Covers rows 660 495 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell274
  · exact cell275
  · exact cell276

private theorem cell267 : Covers rows 220 55 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell268
  · exact cell269
  · exact cell273

private theorem cell278 : Covers rows 660 75 := by
  exact leaf rows (⟨96,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell280 : Covers rows 3300 295 := by
  exact leaf rows (⟨115,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell281 : Covers rows 3300 955 := by
  exact leaf rows (⟨63,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell282 : Covers rows 3300 1615 := by
  exact leaf rows (⟨117,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell283 : Covers rows 3300 2275 := by
  exact leaf rows (⟨64,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell284 : Covers rows 3300 2935 := by
  exact leaf rows (⟨88,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell279 : Covers rows 660 295 := by
  apply SparseCover.split rows 5 (by decide)
  intro j
  fin_cases j
  · exact cell280
  · exact cell281
  · exact cell282
  · exact cell283
  · exact cell284

private theorem cell285 : Covers rows 660 515 := by
  exact leaf rows (⟨25,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell277 : Covers rows 220 75 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell278
  · exact cell279
  · exact cell285

private theorem cell286 : Covers rows 220 95 := by
  exact leaf rows (⟨18,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell287 : Covers rows 220 115 := by
  exact leaf rows (⟨21,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell288 : Covers rows 220 135 := by
  exact leaf rows (⟨10,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell289 : Covers rows 220 155 := by
  exact leaf rows (⟨38,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell291 : Covers rows 2420 175 := by
  exact leaf rows (⟨120,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell293 : Covers rows 7260 395 := by
  exact leaf rows (⟨68,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell294 : Covers rows 7260 2815 := by
  exact leaf rows (⟨70,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell295 : Covers rows 7260 5235 := by
  exact leaf rows (⟨69,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell292 : Covers rows 2420 395 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell293
  · exact cell294
  · exact cell295

private theorem cell296 : Covers rows 2420 615 := by
  exact leaf rows (⟨60,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell297 : Covers rows 2420 835 := by
  exact leaf rows (⟨84,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell298 : Covers rows 2420 1055 := by
  exact leaf rows (⟨41,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell300 : Covers rows 7260 1275 := by
  exact leaf rows (⟨103,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell301 : Covers rows 7260 3695 := by
  exact leaf rows (⟨101,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell302 : Covers rows 7260 6115 := by
  exact leaf rows (⟨102,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell299 : Covers rows 2420 1275 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell300
  · exact cell301
  · exact cell302

private theorem cell303 : Covers rows 2420 1495 := by
  exact leaf rows (⟨90,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell305 : Covers rows 4840 1715 := by
  exact leaf rows (⟨111,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell306 : Covers rows 4840 4135 := by
  exact leaf rows (⟨108,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell304 : Covers rows 2420 1715 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell305
  · exact cell306

private theorem cell308 : Covers rows 7260 1935 := by
  exact leaf rows (⟨124,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell309 : Covers rows 7260 4355 := by
  exact leaf rows (⟨71,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell310 : Covers rows 7260 6775 := by
  exact leaf rows (⟨125,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell307 : Covers rows 2420 1935 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell308
  · exact cell309
  · exact cell310

private theorem cell311 : Covers rows 2420 2155 := by
  exact leaf rows (⟨83,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell312 : Covers rows 2420 2375 := by
  exact leaf rows (⟨40,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell290 : Covers rows 220 175 := by
  apply SparseCover.split rows 11 (by decide)
  intro j
  fin_cases j
  · exact cell291
  · exact cell292
  · exact cell296
  · exact cell297
  · exact cell298
  · exact cell299
  · exact cell303
  · exact cell304
  · exact cell307
  · exact cell311
  · exact cell312

private theorem cell314 : Covers rows 440 195 := by
  exact leaf rows (⟨29,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell315 : Covers rows 440 415 := by
  exact leaf rows (⟨79,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell313 : Covers rows 220 195 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell314
  · exact cell315

private theorem cell318 : Covers rows 1320 215 := by
  exact leaf rows (⟨11,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell319 : Covers rows 1320 875 := by
  exact leaf rows (⟨80,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell317 : Covers rows 660 215 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell318
  · exact cell319

private theorem cell321 : Covers rows 1980 435 := by
  exact leaf rows (⟨8,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell322 : Covers rows 1980 1095 := by
  exact leaf rows (⟨33,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell323 : Covers rows 1980 1755 := by
  exact leaf rows (⟨34,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell320 : Covers rows 660 435 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell321
  · exact cell322
  · exact cell323

private theorem cell325 : Covers rows 1320 655 := by
  exact leaf rows (⟨62,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell326 : Covers rows 1320 1315 := by
  exact leaf rows (⟨80,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell324 : Covers rows 660 655 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell325
  · exact cell326

private theorem cell316 : Covers rows 220 215 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell317
  · exact cell320
  · exact cell324

private theorem cell251 : Covers rows 20 15 := by
  apply SparseCover.split rows 11 (by decide)
  intro j
  fin_cases j
  · exact cell252
  · exact cell253
  · exact cell267
  · exact cell277
  · exact cell286
  · exact cell287
  · exact cell288
  · exact cell289
  · exact cell290
  · exact cell313
  · exact cell316

private theorem cell191 : Covers rows 10 5 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell192
  · exact cell251

private theorem cell329 : Covers rows 100 7 := by
  exact leaf rows (⟨35,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell331 : Covers rows 200 57 := by
  exact leaf rows (⟨53,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell332 : Covers rows 200 157 := by
  exact leaf rows (⟨2,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell330 : Covers rows 100 57 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell331
  · exact cell332

private theorem cell328 : Covers rows 50 7 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell329
  · exact cell330

private theorem cell334 : Covers rows 100 17 := by
  exact leaf rows (⟨36,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell336 : Covers rows 300 67 := by
  exact leaf rows (⟨46,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell338 : Covers rows 600 167 := by
  exact leaf rows (⟨11,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell339 : Covers rows 600 467 := by
  exact leaf rows (⟨54,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell337 : Covers rows 300 167 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell338
  · exact cell339

private theorem cell340 : Covers rows 300 267 := by
  exact leaf rows (⟨65,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell335 : Covers rows 100 67 := by
  apply SparseCover.split rows 3 (by decide)
  intro j
  fin_cases j
  · exact cell336
  · exact cell337
  · exact cell340

private theorem cell333 : Covers rows 50 17 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell334
  · exact cell335

private theorem cell341 : Covers rows 50 27 := by
  exact leaf rows (⟨12,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell342 : Covers rows 50 37 := by
  exact leaf rows (⟨13,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell343 : Covers rows 50 47 := by
  exact leaf rows (⟨20,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell327 : Covers rows 10 7 := by
  apply SparseCover.split rows 5 (by decide)
  intro j
  fin_cases j
  · exact cell328
  · exact cell333
  · exact cell341
  · exact cell342
  · exact cell343

private theorem cell344 : Covers rows 10 9 := by
  exact leaf rows (⟨1,by decide⟩ : Fin 127) (by decide) (by decide)

private theorem cell057 : Covers rows 2 1 := by
  apply SparseCover.split rows 5 (by decide)
  intro j
  fin_cases j
  · exact cell058
  · exact cell059
  · exact cell191
  · exact cell327
  · exact cell344

private theorem cell001 : Covers rows 1 0 := by
  apply SparseCover.split rows 2 (by decide)
  intro j
  fin_cases j
  · exact cell002
  · exact cell057

theorem coverage (k : ℕ) : ∃ i, k ≡ (rows i).a [MOD (rows i).e] := by
  simpa using cell001 k

private abbrev Valid (i : Fin 127) : Prop :=
  let r := rows i
  1 < r.d ∧ r.d ≤ multiplier ∧ r.d ∣ modulus ∧
  2 ^ r.e ≡ 1 [MOD r.d] ∧ threePeriod i ∣ period ∧ threePeriod i < 2^512 ∧
  powMod 3 (threePeriod i) r.d = 1 ∧ r.d ∣ 2^r.a * 3^49 * multiplier + 1

private theorem valid (i : Fin 127) : Valid i := by
  have all : ∀ j : Fin 127, Valid j := by decide
  exact all i

theorem vertical (k l : ℕ) (hl : l ≡ 49 [MOD period]) :
    Protected modulus multiplier (2^k * 3^l) := by
  obtain ⟨i,hi⟩ := coverage k
  obtain ⟨hd,hle,hmod,h2,hper,hsmall,h3,hit⟩ := valid i
  have two := power_mod_period h2 k
  rw [show k%(rows i).e = (rows i).a%(rows i).e from hi] at two
  have two' := two.trans (power_mod_period h2 (rows i).a).symm
  have h3' : 3^(threePeriod i) ≡ 1 [MOD (rows i).d] := h3 ▸ powMod_correct 3 (threePeriod i) (rows i).d hsmall
  have three := power_mod_period h3' l
  have hl' := Nat.ModEq.of_dvd hper hl
  rw [show l%(threePeriod i) = 49%(threePeriod i) from hl'] at three
  have three' := three.trans (power_mod_period h3' 49).symm
  have hc := (((two'.mul three').mul_right multiplier).add_right 1)
  exact ⟨(rows i).d, hd, hle, hmod, (Nat.ModEq.dvd_iff hc (dvd_refl _)).2 hit⟩

theorem band (k l : ℕ) (hk : k ≤ l+2) (hl : l ≤ k+2) :
    Protected modulus multiplier (2^k * 3^l) :=
  (FifthCover.band k l hk hl).transfer (by decide) (by decide) (by decide)

theorem strip (k l : ℕ) (h : l%4 = (k+1)%4) :
    Protected modulus multiplier (2^k * 3^l) :=
  (quarter_plane_protected k l h).transfer (by decide) (by decide) (by decide)

end Erdos203Work.VerticalBase
