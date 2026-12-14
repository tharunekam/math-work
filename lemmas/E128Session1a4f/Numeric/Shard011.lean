import E128Session1a4f.Numeric.Common

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

namespace E128Session1a4f.Numeric.Shard011
open E128Session1a4f.Compact



-- Source packet SHA256 ed9dc7db9b51b3606e264586256c94ea2a9a6d721ee5a0d4a523e2f5467c4a58; exact subtree path 001111101.


def rootSystem : LinearSystem 31 := (((((((((baseSystem).append (tab [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]) (20)).append (tab [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0]) (20)).append ((fun i => -(tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0]) i)) ((-(20)))).append ((fun i => -(tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0]) i)) ((-(20)))).append ((fun i => -(tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]) i)) ((-(20)))).append ((fun i => -(tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1]) i)) ((-(20)))).append ((fun i => -(tab [1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1]) i)) ((-(20)))).append (tab [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]) (20)).append ((fun i => -(tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]) i)) ((-(20)))


def normal0 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1]

def beta0 : ℤ := 20

def geSystem0 : LinearSystem 32 := rootSystem.append normal0 beta0

def leSystem0 : LinearSystem 32 := rootSystem.append (fun i => -normal0 i) (-beta0)

def normal1 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1]

def beta1 : ℤ := 20

def geSystem1 : LinearSystem 33 := geSystem0.append normal1 beta1

def leSystem1 : LinearSystem 33 := geSystem0.append (fun i => -normal1 i) (-beta1)

def normal2 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1]

def beta2 : ℤ := 20

def geSystem2 : LinearSystem 34 := geSystem1.append normal2 beta2

def leSystem2 : LinearSystem 34 := geSystem1.append (fun i => -normal2 i) (-beta2)

def normal3 : IVec := tab [1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta3 : ℤ := 20

def geSystem3 : LinearSystem 35 := geSystem2.append normal3 beta3

def leSystem3 : LinearSystem 35 := geSystem2.append (fun i => -normal3 i) (-beta3)

def normal4 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta4 : ℤ := 20

def geSystem4 : LinearSystem 36 := geSystem3.append normal4 beta4

def leSystem4 : LinearSystem 36 := geSystem3.append (fun i => -normal4 i) (-beta4)

def normal5 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1]

def beta5 : ℤ := 20

def geSystem5 : LinearSystem 37 := geSystem4.append normal5 beta5

def leSystem5 : LinearSystem 37 := geSystem4.append (fun i => -normal5 i) (-beta5)

def normal6 : IVec := tab [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1]

def beta6 : ℤ := 20

def geSystem6 : LinearSystem 38 := geSystem5.append normal6 beta6

def leSystem6 : LinearSystem 38 := geSystem5.append (fun i => -normal6 i) (-beta6)

def leaf7_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf7_high0 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf7_low1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf7_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf7_low2 : Dual 38 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 1, 3, 8, 27, 28, 30, 36], coeff := tab [1, 3, 1, 1, 1, 1, 2, 2] }

def leaf7_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf7_low3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf7_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf7_low4 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf7_high4 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf7_low5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf7_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf7_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf7_high6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf7_low7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf7_high7 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 35, 36], coeff := tab [1, 1, 1] }

def leaf7_low8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf7_high8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf7_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf7_high9 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf7_data : Leaf 38 := {
  den := 4767462883058480660737118605534248698444346899825748431575330842687235274392301395235664
  productCount := 70
  products := tab [⟨0, 50, 83953948224907110962706737639933079847290571409356286425444621913087657257260517319040⟩, ⟨2, 44, 14490531662787918631209695272198610177723839398705655168959720890339706365506320292800⟩, ⟨2, 51, 857482128746718112576029829619888571274787061974764171429244298070769660278281810901200⟩, ⟨5, 44, 261592229491381899500259235703374910050488258618738932787009698178237857019403571601600⟩, ⟨7, 25, 388042958365122983810185211765969758596488396921152602954816711749445857671640181794400⟩, ⟨10, 25, 388042958365122983810185211765969758596488396921152602954816711749445857671640181794400⟩, ⟨10, 33, 726157967498782650876581219369052206720770150529839024261709986603977205746929308977600⟩, ⟨10, 41, 634123314288060407151351199996678602761386029584063021953178042231580707889232513197900⟩, ⟨10, 50, 298652883435139399538365946874571355472670221296293120338443621041502579222256712670400⟩, ⟨11, 47, 902467926685729878867191474277587516171492121234614754432248625326753564343920375766400⟩, ⟨12, 22, 445229913230919022885659961775815055532506186122586833029028205804475029635564165893000⟩, ⟨12, 41, 53970395287440285618882902768528408473258224477443326987785828372699208236810332562240⟩, ⟨13, 27, 455743563499562884468798160327870574236231730863050793772620394618729261104608554772800⟩, ⟨13, 47, 46465739932331629918791323046328876690751882672262773397541405194169233862101163512000⟩, ⟨14, 20, 128977347455455993187410544191322900008738342062827990847564329327542697038870383928800⟩, ⟨14, 22, 536679296218430325562039781185098525778184244864635032741603229992654651107268438563600⟩, ⟨14, 44, 893582785871921648924597875118914294292970096253515402085849454904281892539556418056000⟩, ⟨15, 15, 673331684161690573674757314436915419113965580636969067454145875969362458775738530471520⟩, ⟨15, 22, 339792013526756873820828642700346243411550160586927209869105161352955058337585571099200⟩, ⟨15, 27, 326305928197652306903029460474068703201621167712616557406818030397197262483576778658400⟩, ⟨15, 51, 902954527695167799982212262778987127106146619216751941937702021477853720669972193036800⟩, ⟨16, 16, 1103607353062256518233882923139564223316573286759816102430114801239448877501408364489600⟩, ⟨16, 22, 3418945752561112254123211623374933759396276026887673533541943488974914259016187399449200⟩, ⟨16, 27, 521193206366384751796500486542809175074015651170165462122133240769581850175413822492800⟩, ⟨16, 51, 683591505797777174458911006202248401549865965525903840587070035968297544427135217835200⟩, ⟨17, 19, 1367183011595554348917822012404496803099731931051807681174140071936595088854270435670400⟩, ⟨17, 25, 887216509888152634025373827608278155781437714515332587741889530414179760060953523510400⟩, ⟨17, 36, 64491159127725211223396323287402139157257919987787811818564751558775155177180574289600⟩, ⟨17, 42, 737555065643382378580922180211167375884549054237706452893620233030497027361791428176800⟩, ⟨19, 20, 867974971312049158662378567622483598227083130069752056764617194526516704931673419060300⟩, ⟨19, 25, 53970395287440285618882902768528408473258224477443326987785828372699208236810332562240⟩, ⟨19, 44, 91952528073804047456504253233224711765763888884664817741306715501458344399511174914400⟩, ⟨19, 50, 185556897969293197561927744548483400389595392539712835801319539664619533309193209258400⟩, ⟨20, 20, 337291224332454160916320288157417068793628924884549901678330652149691813532054718283200⟩, ⟨20, 44, 194378354987311758291184131215694232233801974423409979530401749539728550409399159120800⟩, ⟨20, 47, 316319378382943854101193632340032220277706181376484586294921679719927429002474460988800⟩, ⟨21, 44, 122669553421355502985609092842308234463584970254773721769509309712606777395947071671680⟩, ⟨21, 51, 345791296005339761010401158641800128010392072405022346713261163553183789594942142635200⟩, ⟨22, 22, 1924091625021461816549008932850777220379693400419963490188192481555025422189771414957200⟩, ⟨22, 25, 584629142559971878777568419064512488664242751214222587028597880737339992606102264656000⟩, ⟨22, 41, 536679296218430325562039781185098525778184244864635032741603229992654651107268438563600⟩, ⟨23, 50, 156490946867060148218878913068573970641491217515681706232657618806341588556909991251200⟩, ⟨24, 50, 333716944194005766076759282118733992392980021352191238541142372104523437597610556343184⟩, ⟨25, 25, 53970395287440285618882902768528408473258224477443326987785828372699208236810332562240⟩, ⟨25, 26, 479974273323634666787840596453899892097207852300339693441526682567915092860170321825200⟩, ⟨25, 36, 53970395287440285618882902768528408473258224477443326987785828372699208236810332562240⟩, ⟨25, 43, 479974273323634666787840596453899892097207852300339693441526682567915092860170321825200⟩, ⟨26, 50, 274664151600004745742188709562744026660888906462708838305466972925533693495975766537600⟩, ⟨27, 39, 290820866400005024903493927772317204699764724489927005264612088979976851936915517510400⟩, ⟨27, 44, 547172383642709611219525074466439827052854038149415252448410657209579681391512162851200⟩, ⟨27, 46, 16496141581512890068055327835824715392633713363924430970891862190040703786337644900800⟩, ⟨27, 51, 100436479994183115793567199674578850038015656506478101487101436227284341171030464389000⟩, ⟨29, 50, 357942937189280240312395312703134548035374187366721521208438110915779841352947744251200⟩, ⟨30, 41, 455743563499562884468798160327870574236231730863050793772620394618729261104608554772800⟩, ⟨33, 46, 195803309093421750504221007365583720026493379875010165470568228530715282263904152956460⟩, ⟨36, 36, 64491159127725211223396323287402139157257919987787811818564751558775155177180574289600⟩, ⟨36, 42, 674582448664908321832640576314834137587257849769099803356661304299383627064109436566400⟩, ⟨38, 50, 18574226949573604790914245758000036682355103229249976171121096777617259977603556011680⟩, ⟨41, 41, 90699356329269445510924894069980361445348740302956681105117682243458043172443840691200⟩, ⟨41, 47, 637115956657417196591574666322796957168954616143090580493293534630097412135003695454400⟩, ⟨42, 42, 399501529362337309748714224403911403503168421411242504239196774267186876613260841592000⟩, ⟨42, 51, 212873885185317429777490715488882386484173578373301042238082213328801480740205517323200⟩, ⟨44, 45, 2570197870610701276016075928735617794727743848417580661249343334383330104296403457979200⟩, ⟨44, 47, 646863625109528525056715026398011227743710062710198175113670037031446864891666129760000⟩, ⟨45, 51, 1504091339495200379036835114502336675381642714487499928446301820442429253704790371796800⟩, ⟨47, 50, 1043707149920720212709800014697412607363032754430783736357487241246996223317789270242000⟩, ⟨48, 51, 77957237637413745893941970665652145572484102022973694537912863205009967453170480367680⟩, ⟨49, 50, 151423086504891375122651313607739370084636719290367804373176427623539616005941558059700⟩, ⟨50, 51, 196383753685595925653937077545521221172816976850924227225915762805015821638204264081825⟩, ⟨51, 51, 213620526338083316302062928444466724248433737321465117567319863486111802365371316316480⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨2360, 6⟩, 242856817480213023881204350220879032590999540930245166475123384224142985753679569558400, leaf7_low0, leaf7_high0⟩, ⟨⟨2416, 3⟩, 802259689432148071336380840790453561788727481285966484905202174377875438015701614176800, leaf7_low1, leaf7_high1⟩, ⟨⟨3384, 6⟩, 326050354771011707019807062011966139913922914973094159652027139368031877240865872318400, leaf7_low2, leaf7_high2⟩, ⟨⟨13959, 6⟩, 460968516153115925514971018557320672880161425350173284789655039620933865093028031299200, leaf7_low3, leaf7_high3⟩, ⟨⟨11576, 6⟩, 200872959988366231587134399349157700076031313012956202974202872454568682342060928778000, leaf7_low4, leaf7_high4⟩, ⟨⟨11326, 8⟩, 251169215488323922940968051384775909747213216244231356261968495432554910335442885075200, leaf7_low5, leaf7_high5⟩, ⟨⟨4803, 2⟩, 892722273155059080718063099110118798153243973150948139511880021977547371615380273331200, leaf7_low6, leaf7_high6⟩, ⟨⟨11326, 0⟩, 455743563499562884468798160327870574236231730863050793772620394618729261104608554772800, leaf7_low7, leaf7_high7⟩, ⟨⟨9246, 0⟩, 646863625109528525056715026398011227743710062710198175113670037031446864891666129760000, leaf7_low8, leaf7_high8⟩, ⟨⟨4801, 8⟩, 487955867981151288213076597383695081314105241304884668118981283581404017999867536165664, leaf7_low9, leaf7_high9⟩] }

def tree7 : ProofTree 38 := .leaf leaf7_data

theorem checked7 : CheckTree geSystem6 graph tree7 := by decide +kernel

def leaf8_low0 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf8_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf8_low1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf8_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf8_low2 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf8_high2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf8_low3 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf8_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 4, row := tab [27, 30, 32, 33], coeff := tab [1, 2, 1, 1] }

def leaf8_low4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf8_high4 : Dual 38 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 1, 3, 8, 27, 28, 30, 36], coeff := tab [1, 3, 1, 1, 1, 1, 2, 2] }

def leaf8_low5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf8_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf8_low6 : Dual 38 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 1, 3, 8, 27, 28, 30, 36], coeff := tab [1, 3, 1, 1, 1, 1, 2, 2] }

def leaf8_high6 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf8_low7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf8_high7 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf8_low8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf8_high8 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf8_low9 : Dual 38 := { den := 2, massCoeff := 2, terms := 7, row := tab [1, 3, 8, 27, 28, 30, 33], coeff := tab [1, 1, 3, 1, 1, 1, 1] }

def leaf8_high9 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf8_low10 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 33], coeff := tab [1, 1, 1] }

def leaf8_high10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf8_low11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf8_high11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf8_data : Leaf 38 := {
  den := 16185
  productCount := 67
  products := tab [⟨1, 25, 2324⟩, ⟨1, 42, 826⟩, ⟨1, 50, 3150⟩, ⟨1, 51, 3632⟩, ⟨4, 15, 1396⟩, ⟨4, 42, 2442⟩, ⟨5, 17, 122⟩, ⟨5, 20, 2030⟩, ⟨5, 27, 1310⟩, ⟨10, 17, 1682⟩, ⟨10, 22, 2402⟩, ⟨10, 28, 826⟩, ⟨10, 33, 1656⟩, ⟨10, 41, 326⟩, ⟨10, 50, 1454⟩, ⟨12, 15, 500⟩, ⟨12, 22, 7728⟩, ⟨12, 27, 2456⟩, ⟨12, 30, 108⟩, ⟨12, 41, 556⟩, ⟨12, 50, 344⟩, ⟨13, 19, 500⟩, ⟨13, 22, 904⟩, ⟨13, 47, 1126⟩, ⟨14, 23, 904⟩, ⟨14, 26, 1076⟩, ⟨14, 44, 8⟩, ⟨15, 15, 6974⟩, ⟨15, 22, 3810⟩, ⟨15, 25, 542⟩, ⟨15, 27, 6356⟩, ⟨15, 33, 8⟩, ⟨15, 49, 1972⟩, ⟨15, 50, 126⟩, ⟨17, 17, 3786⟩, ⟨17, 25, 888⟩, ⟨17, 27, 258⟩, ⟨17, 34, 4⟩, ⟨17, 44, 294⟩, ⟨19, 20, 404⟩, ⟨19, 27, 2316⟩, ⟨19, 48, 8⟩, ⟨20, 25, 904⟩, ⟨20, 44, 222⟩, ⟨21, 27, 2714⟩, ⟨21, 44, 1308⟩, ⟨22, 22, 4128⟩, ⟨22, 41, 522⟩, ⟨22, 46, 640⟩, ⟨22, 47, 514⟩, ⟨23, 48, 132⟩, ⟨25, 25, 1690⟩, ⟨25, 34, 328⟩, ⟨25, 41, 1736⟩, ⟨25, 42, 388⟩, ⟨25, 44, 340⟩, ⟨25, 50, 136⟩, ⟨27, 28, 390⟩, ⟨27, 38, 904⟩, ⟨27, 41, 2324⟩, ⟨27, 46, 1140⟩, ⟨28, 41, 2324⟩, ⟨28, 47, 2324⟩, ⟨36, 48, 1036⟩, ⟨42, 48, 140⟩, ⟨43, 48, 132⟩, ⟨44, 48, 1308⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨11576, 2⟩, 1467, leaf8_low0, leaf8_high0⟩, ⟨⟨13959, 6⟩, 973, leaf8_low1, leaf8_high1⟩, ⟨⟨4803, 2⟩, 2175, leaf8_low2, leaf8_high2⟩, ⟨⟨7136, 0⟩, 990, leaf8_low3, leaf8_high3⟩, ⟨⟨12935, 6⟩, 243, leaf8_low4, leaf8_high4⟩, ⟨⟨2544, 3⟩, 1893, leaf8_low5, leaf8_high5⟩, ⟨⟨3384, 6⟩, 518, leaf8_low6, leaf8_high6⟩, ⟨⟨2360, 6⟩, 1983, leaf8_low7, leaf8_high7⟩, ⟨⟨4801, 8⟩, 2637, leaf8_low8, leaf8_high8⟩, ⟨⟨4833, 8⟩, 328, leaf8_low9, leaf8_high9⟩, ⟨⟨9246, 0⟩, 2133, leaf8_low10, leaf8_high10⟩, ⟨⟨9751, 3⟩, 845, leaf8_low11, leaf8_high11⟩] }

def tree8 : ProofTree 38 := .leaf leaf8_data

theorem checked8 : CheckTree leSystem6 graph tree8 := by decide +kernel

def tree6 : ProofTree 37 := .split normal6 beta6 tree7 tree8

theorem checked6 : CheckTree geSystem5 graph tree6 := ⟨checked7, checked8⟩

def normal9 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0]

def beta9 : ℤ := 20

def geSystem9 : LinearSystem 38 := leSystem5.append normal9 beta9

def leSystem9 : LinearSystem 38 := leSystem5.append (fun i => -normal9 i) (-beta9)

def normal10 : IVec := tab [1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1]

def beta10 : ℤ := 20

def geSystem10 : LinearSystem 39 := geSystem9.append normal10 beta10

def leSystem10 : LinearSystem 39 := geSystem9.append (fun i => -normal10 i) (-beta10)

def leaf11_low0 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf11_high0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf11_low1 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf11_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf11_low2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf11_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf11_low3 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf11_high3 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf11_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf11_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf11_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf11_high5 : Dual 39 := { den := 4, massCoeff := 4, terms := 9, row := tab [0, 1, 3, 8, 27, 28, 36, 37, 38], coeff := tab [1, 1, 2, 7, 2, 2, 1, 5, 5] }

def leaf11_low6 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 36, 37], coeff := tab [1, 1, 1] }

def leaf11_high6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf11_low7 : Dual 39 := { den := 2, massCoeff := 3, terms := 7, row := tab [1, 3, 8, 20, 28, 30, 37], coeff := tab [3, 1, 2, 1, 1, 4, 2] }

def leaf11_high7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf11_low8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf11_high8 : Dual 39 := { den := 1, massCoeff := 3, terms := 8, row := tab [1, 2, 3, 8, 27, 30, 37, 38], coeff := tab [1, 1, 1, 2, 1, 2, 1, 1] }

def leaf11_low9 : Dual 39 := { den := 2, massCoeff := -1, terms := 4, row := tab [1, 22, 36, 37], coeff := tab [1, 1, 1, 1] }

def leaf11_high9 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf11_low10 : Dual 39 := { den := 1, massCoeff := 2, terms := 8, row := tab [1, 3, 8, 27, 28, 30, 37, 38], coeff := tab [2, 1, 2, 1, 1, 2, 2, 1] }

def leaf11_high10 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf11_low11 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf11_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 5, row := tab [8, 27, 30, 37, 38], coeff := tab [1, 1, 1, 1, 1] }

def leaf11_low12 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [8, 27, 35], coeff := tab [1, 1, 1] }

def leaf11_high12 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 37, 38], coeff := tab [1, 1, 1] }

def leaf11_low13 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf11_high13 : Dual 39 := { den := 3, massCoeff := 4, terms := 9, row := tab [3, 8, 22, 27, 28, 30, 36, 37, 38], coeff := tab [1, 5, 1, 1, 1, 2, 1, 3, 1] }

def leaf11_low14 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf11_high14 : Dual 39 := { den := 1, massCoeff := 3, terms := 8, row := tab [1, 2, 8, 12, 27, 30, 37, 38], coeff := tab [1, 1, 2, 1, 1, 2, 1, 1] }

def leaf11_low15 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf11_high15 : Dual 39 := { den := 1, massCoeff := 3, terms := 8, row := tab [1, 2, 8, 12, 27, 30, 37, 38], coeff := tab [1, 1, 2, 1, 1, 2, 1, 1] }

def leaf11_low16 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf11_high16 : Dual 39 := { den := 3, massCoeff := 5, terms := 9, row := tab [0, 3, 8, 27, 28, 30, 36, 37, 38], coeff := tab [1, 1, 4, 4, 1, 2, 1, 3, 3] }

def leaf11_low17 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf11_high17 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf11_low18 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf11_high18 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf11_low19 : Dual 39 := { den := 1, massCoeff := -1, terms := 5, row := tab [8, 30, 35, 37, 38], coeff := tab [1, 1, 1, 1, 1] }

def leaf11_high19 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf11_data : Leaf 39 := {
  den := 1886062160421
  productCount := 77
  products := tab [⟨0, 52, 313565293444⟩, ⟨1, 16, 73810118964⟩, ⟨1, 20, 195277054520⟩, ⟨1, 42, 195277054520⟩, ⟨1, 51, 97638527260⟩, ⟨4, 15, 392962681608⟩, ⟨4, 41, 214416507028⟩, ⟨4, 44, 224229182696⟩, ⟨6, 51, 15335284808⟩, ⟨7, 22, 600553050620⟩, ⟨7, 26, 69924745100⟩, ⟨9, 50, 143277551304⟩, ⟨10, 44, 407920196204⟩, ⟨10, 52, 141832039036⟩, ⟨11, 22, 18190524892⟩, ⟨11, 51, 199483975580⟩, ⟨12, 15, 17182303056⟩, ⟨12, 22, 370310372660⟩, ⟨12, 25, 58910786576⟩, ⟨12, 41, 503735171824⟩, ⟨12, 42, 198440839648⟩, ⟨12, 47, 18163138144⟩, ⟨13, 22, 671131613188⟩, ⟨13, 46, 273812331776⟩, ⟨14, 15, 101169304952⟩, ⟨14, 22, 244250690040⟩, ⟨14, 26, 360242268584⟩, ⟨15, 36, 370062262848⟩, ⟨15, 46, 106278046980⟩, ⟨15, 51, 51781147468⟩, ⟨15, 52, 313231088052⟩, ⟨16, 17, 129372755292⟩, ⟨16, 23, 43627264392⟩, ⟨16, 52, 177915515824⟩, ⟨17, 23, 83829541112⟩, ⟨17, 27, 87925585400⟩, ⟨17, 43, 285807572576⟩, ⟨17, 46, 42753245392⟩, ⟨17, 48, 255863676920⟩, ⟨18, 20, 88252511444⟩, ⟨18, 25, 129305109840⟩, ⟨20, 25, 524018984676⟩, ⟨20, 27, 214416507028⟩, ⟨20, 33, 54345155280⟩, ⟨22, 23, 96574724992⟩, ⟨22, 24, 188863999436⟩, ⟨22, 27, 250286839476⟩, ⟨22, 40, 200594879748⟩, ⟨22, 45, 23828408296⟩, ⟨22, 50, 204703565168⟩, ⟨23, 52, 521945208032⟩, ⟨24, 44, 124879570272⟩, ⟨25, 34, 186899911436⟩, ⟨25, 51, 495495009604⟩, ⟨26, 26, 299724249644⟩, ⟨26, 29, 80855463632⟩, ⟨26, 48, 43627264392⟩, ⟨27, 45, 23828408296⟩, ⟨27, 52, 392332022852⟩, ⟨28, 28, 73810118964⟩, ⟨28, 34, 23828408296⟩, ⟨31, 41, 111805189596⟩, ⟨33, 34, 127401041108⟩, ⟨33, 51, 15073215768⟩, ⟨34, 41, 6509648796⟩, ⟨34, 50, 251197586576⟩, ⟨35, 51, 539234478140⟩, ⟨36, 48, 253423705160⟩, ⟨38, 45, 97638527260⟩, ⟨40, 41, 153781661972⟩, ⟨42, 44, 225856099072⟩, ⟨44, 47, 200607400376⟩, ⟨45, 50, 121466935556⟩, ⟨48, 50, 44021677800⟩, ⟨48, 51, 258438184828⟩, ⟨50, 50, 1526178156⟩, ⟨52, 52, 27818618648⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 20
  halves := tab [⟨⟨11576, 2⟩, 265198017214, leaf11_low0, leaf11_high0⟩, ⟨⟨11576, 6⟩, 42589003527, leaf11_low1, leaf11_high1⟩, ⟨⟨2544, 3⟩, 4906337834, leaf11_low2, leaf11_high2⟩, ⟨⟨3384, 6⟩, 32262639781, leaf11_low3, leaf11_high3⟩, ⟨⟨2360, 6⟩, 115487892093, leaf11_low4, leaf11_high4⟩, ⟨⟨9863, 11⟩, 585746594, leaf11_low5, leaf11_high5⟩, ⟨⟨12935, 6⟩, 194691307926, leaf11_low6, leaf11_high6⟩, ⟨⟨10881, 6⟩, 8016813264, leaf11_low7, leaf11_high7⟩, ⟨⟨9735, 3⟩, 284275732144, leaf11_low8, leaf11_high8⟩, ⟨⟨10552, 6⟩, 12703328459, leaf11_low9, leaf11_high9⟩, ⟨⟨14648, 6⟩, 85394621318, leaf11_low10, leaf11_high10⟩, ⟨⟨7136, 0⟩, 200126855131, leaf11_low11, leaf11_high11⟩, ⟨⟨2784, 0⟩, 78582786315, leaf11_low12, leaf11_high12⟩, ⟨⟨1342, 11⟩, 126178146772, leaf11_low13, leaf11_high13⟩, ⟨⟨7136, 3⟩, 65147995418, leaf11_low14, leaf11_high14⟩, ⟨⟨3040, 3⟩, 84714129404, leaf11_low15, leaf11_high15⟩, ⟨⟨7104, 0⟩, 31026147960, leaf11_low16, leaf11_high16⟩, ⟨⟨11324, 8⟩, 36905059482, leaf11_low17, leaf11_high17⟩, ⟨⟨4801, 8⟩, 92129792074, leaf11_low18, leaf11_high18⟩, ⟨⟨5056, 0⟩, 125139807711, leaf11_low19, leaf11_high19⟩] }

def tree11 : ProofTree 39 := .leaf leaf11_data

theorem checked11 : CheckTree geSystem10 graph tree11 := by decide +kernel

def normal12 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1]

def beta12 : ℤ := 20

def geSystem12 : LinearSystem 40 := leSystem10.append normal12 beta12

def leSystem12 : LinearSystem 40 := leSystem10.append (fun i => -normal12 i) (-beta12)

def leaf13_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf13_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf13_low1 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf13_high1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf13_low2 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf13_high2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf13_low3 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf13_high3 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf13_low4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf13_high4 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 30, 32], coeff := tab [1, 1, 1] }

def leaf13_low5 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf13_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf13_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 28, 37], coeff := tab [1, 1, 1] }

def leaf13_high6 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf13_low7 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf13_high7 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf13_low8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf13_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf13_low9 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 32], coeff := tab [1, 1, 1] }

def leaf13_high9 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf13_data : Leaf 40 := {
  den := 7170197
  productCount := 87
  products := tab [⟨0, 51, 224826⟩, ⟨1, 16, 579546⟩, ⟨1, 25, 12096⟩, ⟨1, 42, 446392⟩, ⟨1, 49, 245262⟩, ⟨3, 22, 451476⟩, ⟨5, 53, 227656⟩, ⟨9, 27, 44958⟩, ⟨9, 45, 69604⟩, ⟨10, 27, 1612950⟩, ⟨10, 33, 440664⟩, ⟨10, 45, 12096⟩, ⟨10, 46, 514158⟩, ⟨11, 22, 151808⟩, ⟨12, 14, 355218⟩, ⟨12, 27, 44958⟩, ⟨12, 30, 95840⟩, ⟨12, 45, 824424⟩, ⟨13, 19, 1170494⟩, ⟨13, 22, 2246142⟩, ⟨13, 46, 326213⟩, ⟨13, 51, 932797⟩, ⟨14, 26, 147418⟩, ⟨14, 27, 787940⟩, ⟨15, 15, 665188⟩, ⟨15, 21, 975890⟩, ⟨15, 44, 463046⟩, ⟨15, 48, 1020848⟩, ⟨15, 49, 720318⟩, ⟨15, 51, 93120⟩, ⟨16, 26, 44958⟩, ⟨16, 28, 225570⟩, ⟨16, 53, 562370⟩, ⟨17, 17, 1748070⟩, ⟨17, 19, 59864⟩, ⟨17, 38, 411290⟩, ⟨17, 41, 622234⟩, ⟨17, 43, 617858⟩, ⟨17, 45, 473458⟩, ⟨17, 51, 1030502⟩, ⟨18, 50, 137554⟩, ⟨20, 20, 712754⟩, ⟨20, 43, 777032⟩, ⟨20, 52, 155574⟩, ⟨21, 38, 333470⟩, ⟨21, 44, 642420⟩, ⟨22, 22, 1670115⟩, ⟨22, 25, 1323116⟩, ⟨22, 39, 1086784⟩, ⟨22, 41, 1562568⟩, ⟨22, 47, 1887718⟩, ⟨22, 49, 90298⟩, ⟨23, 53, 552206⟩, ⟨25, 33, 148066⟩, ⟨25, 34, 669436⟩, ⟨25, 42, 147418⟩, ⟨25, 49, 510922⟩, ⟨25, 51, 1023606⟩, ⟨26, 42, 818162⟩, ⟨26, 44, 952180⟩, ⟨27, 38, 1657908⟩, ⟨27, 41, 225570⟩, ⟨27, 45, 975890⟩, ⟨28, 28, 380525⟩, ⟨28, 33, 237340⟩, ⟨28, 51, 1431966⟩, ⟨28, 53, 140900⟩, ⟨33, 41, 380518⟩, ⟨33, 50, 524916⟩, ⟨34, 51, 870300⟩, ⟨36, 48, 1537764⟩, ⟨37, 53, 380518⟩, ⟨40, 41, 373204⟩, ⟨41, 41, 248373⟩, ⟨41, 46, 273976⟩, ⟨41, 47, 189166⟩, ⟨41, 50, 665776⟩, ⟨41, 51, 7256⟩, ⟨41, 53, 975890⟩, ⟨42, 48, 44958⟩, ⟨42, 51, 75564⟩, ⟨44, 48, 1246418⟩, ⟨44, 49, 469578⟩, ⟨44, 52, 361136⟩, ⟨44, 53, 40754⟩, ⟨48, 51, 270528⟩, ⟨53, 53, 536165⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨13959, 6⟩, 1252099, leaf13_low0, leaf13_high0⟩, ⟨⟨4803, 2⟩, 86400, leaf13_low1, leaf13_high1⟩, ⟨⟨11576, 2⟩, 1349334, leaf13_low2, leaf13_high2⟩, ⟨⟨11576, 6⟩, 356377, leaf13_low3, leaf13_high3⟩, ⟨⟨2544, 3⟩, 1316899, leaf13_low4, leaf13_high4⟩, ⟨⟨4803, 8⟩, 528795, leaf13_low5, leaf13_high5⟩, ⟨⟨13831, 3⟩, 91187, leaf13_low6, leaf13_high6⟩, ⟨⟨7104, 0⟩, 540071, leaf13_low7, leaf13_high7⟩, ⟨⟨4801, 8⟩, 477347, leaf13_low8, leaf13_high8⟩, ⟨⟨9246, 0⟩, 1171688, leaf13_low9, leaf13_high9⟩] }

def tree13 : ProofTree 40 := .leaf leaf13_data

theorem checked13 : CheckTree geSystem12 graph tree13 := by decide +kernel

def leaf14_low0 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf14_high0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf14_low1 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf14_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 27, 37], coeff := tab [1, 1, 1] }

def leaf14_low2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf14_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf14_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf14_high3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf14_low4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf14_high4 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf14_low5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf14_high5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf14_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf14_high6 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf14_low7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf14_high7 : Dual 40 := { den := 4, massCoeff := 6, terms := 8, row := tab [0, 3, 8, 14, 27, 28, 33, 36], coeff := tab [1, 1, 1, 3, 2, 1, 1, 1] }

def leaf14_low8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf14_high8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf14_data : Leaf 40 := {
  den := 224374
  productCount := 79
  products := tab [⟨1, 16, 41022⟩, ⟨1, 20, 1538⟩, ⟨1, 25, 6190⟩, ⟨1, 42, 31078⟩, ⟨1, 51, 7412⟩, ⟨4, 44, 63168⟩, ⟨4, 53, 44026⟩, ⟨5, 22, 22944⟩, ⟨5, 45, 13444⟩, ⟨5, 47, 8578⟩, ⟨5, 53, 466⟩, ⟨7, 25, 26664⟩, ⟨9, 47, 53968⟩, ⟨10, 27, 54638⟩, ⟨10, 41, 31010⟩, ⟨12, 15, 36442⟩, ⟨12, 27, 10622⟩, ⟨12, 28, 22010⟩, ⟨12, 50, 3280⟩, ⟨12, 53, 54544⟩, ⟨13, 22, 53558⟩, ⟨13, 48, 32748⟩, ⟨14, 15, 20950⟩, ⟨14, 23, 37002⟩, ⟨14, 26, 576⟩, ⟨14, 44, 27336⟩, ⟨14, 48, 44026⟩, ⟨15, 15, 37578⟩, ⟨15, 22, 15556⟩, ⟨15, 25, 15236⟩, ⟨15, 33, 9284⟩, ⟨15, 43, 28294⟩, ⟨15, 44, 116442⟩, ⟨15, 46, 12000⟩, ⟨15, 48, 57818⟩, ⟨15, 53, 11666⟩, ⟨16, 17, 7344⟩, ⟨16, 44, 7344⟩, ⟨17, 17, 67534⟩, ⟨17, 20, 12192⟩, ⟨17, 25, 23960⟩, ⟨17, 38, 4566⟩, ⟨17, 44, 28800⟩, ⟨17, 46, 31010⟩, ⟨19, 27, 19010⟩, ⟨19, 38, 8578⟩, ⟨20, 20, 44362⟩, ⟨20, 23, 2704⟩, ⟨20, 28, 14294⟩, ⟨20, 32, 2704⟩, ⟨20, 44, 57902⟩, ⟨20, 50, 208⟩, ⟨20, 51, 52474⟩, ⟨22, 22, 52306⟩, ⟨22, 25, 60962⟩, ⟨22, 36, 17406⟩, ⟨22, 39, 47304⟩, ⟨22, 45, 11666⟩, ⟨22, 46, 8066⟩, ⟨25, 41, 37578⟩, ⟨25, 48, 8388⟩, ⟨25, 51, 13618⟩, ⟨26, 44, 53968⟩, ⟨27, 27, 4066⟩, ⟨27, 38, 49288⟩, ⟨27, 39, 4066⟩, ⟨27, 40, 11666⟩, ⟨27, 53, 19010⟩, ⟨28, 28, 26344⟩, ⟨28, 41, 7344⟩, ⟨28, 46, 14478⟩, ⟨28, 47, 7344⟩, ⟨28, 51, 16532⟩, ⟨36, 48, 19000⟩, ⟨42, 48, 7344⟩, ⟨44, 45, 5090⟩, ⟨44, 50, 7344⟩, ⟨45, 50, 22022⟩, ⟨51, 53, 8112⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨11576, 2⟩, 34294, leaf14_low0, leaf14_high0⟩, ⟨⟨7136, 0⟩, 13620, leaf14_low1, leaf14_high1⟩, ⟨⟨9278, 8⟩, 15038, leaf14_low2, leaf14_high2⟩, ⟨⟨9246, 0⟩, 36991, leaf14_low3, leaf14_high3⟩, ⟨⟨13959, 6⟩, 18789, leaf14_low4, leaf14_high4⟩, ⟨⟨2544, 3⟩, 52556, leaf14_low5, leaf14_high5⟩, ⟨⟨6849, 8⟩, 18981, leaf14_low6, leaf14_high6⟩, ⟨⟨6851, 8⟩, 13172, leaf14_low7, leaf14_high7⟩, ⟨⟨12935, 6⟩, 20933, leaf14_low8, leaf14_high8⟩] }

def tree14 : ProofTree 40 := .leaf leaf14_data

theorem checked14 : CheckTree leSystem12 graph tree14 := by decide +kernel

def tree12 : ProofTree 39 := .split normal12 beta12 tree13 tree14

theorem checked12 : CheckTree leSystem10 graph tree12 := ⟨checked13, checked14⟩

def tree10 : ProofTree 38 := .split normal10 beta10 tree11 tree12

theorem checked10 : CheckTree geSystem9 graph tree10 := ⟨checked11, checked12⟩

def normal15 : IVec := tab [1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1]

def beta15 : ℤ := 20

def geSystem15 : LinearSystem 39 := leSystem9.append normal15 beta15

def leSystem15 : LinearSystem 39 := leSystem9.append (fun i => -normal15 i) (-beta15)

def leaf16_low0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf16_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf16_low1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf16_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf16_low2 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf16_high2 : Dual 39 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 3, 8, 27, 28, 30, 36, 38], coeff := tab [1, 1, 4, 1, 1, 2, 1, 3] }

def leaf16_low3 : Dual 39 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 37, 38], coeff := tab [1, 1, 1] }

def leaf16_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf16_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf16_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf16_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf16_high5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf16_low6 : Dual 39 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 32, 37], coeff := tab [1, 1, 1] }

def leaf16_high6 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf16_low7 : Dual 39 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 3, 8, 27, 28, 30, 36, 38], coeff := tab [1, 1, 4, 1, 1, 2, 1, 3] }

def leaf16_high7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf16_low8 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf16_high8 : Dual 39 := { den := 3, massCoeff := 5, terms := 9, row := tab [0, 3, 8, 22, 27, 28, 30, 36, 38], coeff := tab [1, 1, 4, 3, 4, 1, 2, 1, 3] }

def leaf16_low9 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf16_high9 : Dual 39 := { den := 1, massCoeff := 0, terms := 5, row := tab [22, 27, 30, 31, 38], coeff := tab [1, 1, 1, 1, 1] }

def leaf16_low10 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf16_high10 : Dual 39 := { den := 1, massCoeff := -1, terms := 5, row := tab [22, 30, 31, 35, 38], coeff := tab [1, 1, 1, 1, 1] }

def leaf16_low11 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf16_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf16_data : Leaf 39 := {
  den := 967054929517237512230742689193667085246629025962014301607325340723900073636832459865162508369032924770145977783238800
  productCount := 88
  products := tab [⟨1, 36, 30388409620974496403948076022186898367419973254965763887112922065799712980200556826490838843437344510195319862432000⟩, ⟨2, 15, 111883945115926635919731894290469752747605257193614333071175905215039007164349487688491391800476647455426785728560000⟩, ⟨2, 17, 384689415520376530362881201565233690350257652982589026626851654308427175822155375204898002804540605577227201586432000⟩, ⟨2, 22, 197205706910554678854871343634639405968225764154255333257730270716280859413841306722685185315704584950591635148774400⟩, ⟨2, 45, 134823377341371206532085515780930654384804155918381567206355711030212536448857811146467049605980345629368139282336000⟩, ⟨4, 44, 268870492088295056286263879170718265639673105491443326906236252158020040301209991314733768527189503972822848542784000⟩, ⟨5, 50, 220248117590145768747247319700688442479112393161606653661032322585616737117200432422612305488768939646036821676176000⟩, ⟨7, 44, 184880350228645011426441884657474443095211653894614374929122128796513305700476225052517361233473048391179657951976000⟩, ⟨7, 52, 248702539226238418586578663881917858980853760141336550385423746398083945593925615478906551192695301855347919445486000⟩, ⟨9, 49, 25889967881806618196119541933863168530353079576277918524296206043460857830375592508868572935904887212623099284371200⟩, ⟨9, 52, 89698916855636910783486631218431301711300013127019148237629822131820056455794039178211321748949242653111914315161600⟩, ⟨10, 44, 27421543875704218649843059815417177832938183360841451567210203776711294432817471216165145915099972278464919457760000⟩, ⟨10, 49, 369012197015068787988809105814311337837811114858481323239098014156603480608642829760692546915393574319237131053944000⟩, ⟨12, 19, 56471033421888201131939576223282480091968073957703660843033373422404962549724349482633040152166950210444544596224000⟩, ⟨12, 22, 38238596770210330071324518530019243136254529671295830293425181269922492976511369938256141824976568485930800526174000⟩, ⟨12, 27, 38073482179127379700175796961563483132872175847467527241612067710971849750552341924806724905742481195033969535840000⟩, ⟨12, 36, 23651081592794888585489639090797315880909183148725751976718800757413491448305068923942438351773726090175993032318000⟩, ⟨12, 50, 68148977833377665543871711742610610413000062406171741713677439318900619654176574438563446525916239830305769632272000⟩, ⟨14, 19, 31984687947368098355128227875492435830300010760576805959004067777427324362428990745392108588131524085633595419408000⟩, ⟨14, 27, 18398410413314348525744879768346491730320157270405235518419910009202092435938729795768671821276747155364810011136000⟩, ⟨14, 35, 20169333149996567994846146667014859451069277787033840446544438943265658276198200014173134401219891794427435453344000⟩, ⟨14, 36, 25889967881806618196119541933863168530353079576277918524296206043460857830375592508868572935904887212623099284371200⟩, ⟨14, 42, 56828626085400664411650439801190803800757132176787397297206583740429310083600516842578791419594552478747764863424000⟩, ⟨14, 47, 108456050170075003108538158073687379989714385030916843955545404096301119663255643165243829451124376338750971163776000⟩, ⟨15, 15, 157340175957711322300647122840365917994337634633145566942122251246849540992957178097197314749365952049636412200888000⟩, ⟨15, 23, 17365951916495361515321485841952188041750002541426266072941800581076273556256421726421383840284786035535134926336000⟩, ⟨15, 45, 193661573538606327758634888164953973768540063643139062826910984721379791337084210067848737826077031434149680216704000⟩, ⟨15, 46, 9298715839902263888312165796381850688220704485823799922470639614025817150615668123943180890440952138017911790484000⟩, ⟨16, 16, 340160000375959560379419460411829096106306236190717146001077118903781636695777812999130780015432970072143610382124000⟩, ⟨16, 17, 38073482179127379700175796961563483132872175847467527241612067710971849750552341924806724905742481195033969535840000⟩, ⟨16, 22, 644387963414469509534738864206181155909162246733040082803676789284594703543666941334579549481859969804928636703280000⟩, ⟨16, 25, 65364976510647456379539245182192004144580896697575966179446991810205744129804419256002671909234838599307886000352000⟩, ⟨16, 26, 12881008007733463910858655898266662018928680804132968745061787662052156544705310761855717790856728781352681086818000⟩, ⟨16, 27, 414845663068494810882224893194419555316963074951239006386453851697466835467691973124441206532752463878942562579680000⟩, ⟨16, 36, 447335764472437848016948168188845768974335924404055340180889228180441992443472856697762677562933670675418111788915200⟩, ⟨17, 17, 60136905129317498222227250394079599072728186321764675801121044092052679656418640236862790027591233322845251377785600⟩, ⟨17, 25, 12512874549813027931037443067959311092467047810868255718222967909446940638906111634437404229650671268903955237472000⟩, ⟨17, 26, 25889967881806618196119541933863168530353079576277918524296206043460857830375592508868572935904887212623099284371200⟩, ⟨17, 44, 61158352401570620988740884921657705712250008950240328343838515089877311219859572166962264828829029081667214305792000⟩, ⟨18, 52, 28641340775169342429505068167252808391592692562607104987679600762365234707819688576884222672995824703860048859888000⟩, ⟨19, 42, 18066076488952969840149350690113309908543083001029096992228671250107301892624726640803894301428135582434800050083200⟩, ⟨19, 51, 345222805003602584265392626728830996717832287363856590256667407546807454122628374468773836994311229947832038647168000⟩, ⟨19, 52, 218874161293958137528123773202595432365693810899575447597738473316746254963221453855032100774536222149373110782016000⟩, ⟨21, 46, 59372445779022155274384442587512003978066849869942597631924916411719473502786409582222016590786349967614887353184000⟩, ⟨21, 49, 4484079354017784131612667277389702341151251622221059622582441359468400233372625123137979038357924369492408776864000⟩, ⟨22, 22, 368452316440287304310481257515834451670057194546282248127976624066158978775995233743124599602832287516821736786138016⟩, ⟨22, 25, 312704120699946790399767204266350140509266325702912936314940790852508916873398755593203017249798725791069416858432000⟩, ⟨22, 26, 38776661922897411500227646431570487924633606069680779263571367138926615383855374242251514964754979025124511865056000⟩, ⟨22, 27, 123507847681971321121898498444918578745204759454109219915318840339551083481996102795669324726163348959624882019200000⟩, ⟨22, 28, 67239793885264632124891243877313341581898591128574553222609778476881982504247448847163778381593469856914797732416000⟩, ⟨22, 41, 286872323001163872494645473151063960784361136898474543876818090778975582840635612122247088067782807004224233894484000⟩, ⟨22, 47, 337459685080152195759314011984106818071161250834483451686998600641193403670678599536246239170725158231989124312608000⟩, ⟨23, 23, 12946003311242777033259240198443272711846763942780123051364745915109571401124892702678591868887001637936584018880000⟩, ⟨25, 25, 43527452620442691234525832847251246274410812387652699441388982302837093198185280141824048316897764215535900201248000⟩, ⟨25, 27, 27291445753430938921279387220791885700888251693362612778588674793557981134076905708554710048999702471336006138451200⟩, ⟨25, 41, 42927733791114766951714856648154930920713091978944891380678267219374425908637560365034857279668218008309570583936000⟩, ⟨25, 44, 33915155969182605764986256010851639784692749828054741200193515225504984397035102175504186814834735252890980879120000⟩, ⟨26, 27, 77553323845794823000455292863140975849267212139361558527142734277853230767710748484503029929509958050249023730112000⟩, ⟨26, 36, 21406418756441669992885298343754052105174746785073539404854284944788599898813152660327531008202608567728734434343375⟩, ⟨26, 52, 60059916203831885493350999291156879813602360763173511920294573338592014774923936430016166256574402440924112364641920⟩, ⟨27, 41, 175966989642194007765135977310068987829346084266724723882772539383306598893765862724946539774316493958634448937184000⟩, ⟨27, 45, 263233516236418090392860262602669915843546231208589899406417757224998678231693615246647717550648671295738498546336000⟩, ⟨27, 46, 194849019084272252845226294948574092894211156564027875363753805697932287270589185714864532762580290824214143138880000⟩, ⟨27, 47, 157569284331876173152195207475007877831242385466248072318084569777969816990034654876370517974337726279049788847704000⟩, ⟨31, 52, 125606307311541456873589466596955262939513465451592448371958206908783794076743005957213484636241456968875530753824000⟩, ⟨32, 44, 86073976989252369395475964020958701658503693879248577292817229516218035195227755199641590650783263769715539505632000⟩, ⟨33, 41, 38776661922897411500227646431570487924633606069680779263571367138926615383855374242251514964754979025124511865056000⟩, ⟨33, 50, 154191709097574381999380681131334960638111743733969883544126147903164943215781790934488163619819627403170079101648000⟩, ⟨34, 44, 22681729042320234303260378829554023853570332477148032220269534580907323710670201138147119272205648711924288034784000⟩, ⟨36, 36, 91492553004613119356821228466536378287355700698766828942152620902195018800360877003843790002385441585869016111456000⟩, ⟨36, 40, 251744281532338115681035396544585468790940215413032907107395601994959265588731484955515703598985523279418259521420800⟩, ⟨36, 41, 109115904457614176246919750849578177102483665028339457497310337417683482670056424180076618236501792345236734815768000⟩, ⟨36, 42, 49542338491282553503302522685641007765110310785126802865622260238662140556558887545598914580218187620587234949300000⟩, ⟨36, 44, 232038298097352468771831451705838610914407564695430262148805349772352134679446716940841461742985547837514031326176000⟩, ⟨39, 52, 40335426593431590254082477065892381825608427189778924587400617817096728718438666205995649355890355967963759791072000⟩, ⟨40, 52, 73700223587938025627652346003042968997473266449948469828356377414565075994992978251150072227429008912652779752384000⟩, ⟨41, 41, 69683171074416965236841959500478403048458846972851815236229889831645139420430947065894065583198980521104351273504000⟩, ⟨41, 47, 228732237981874122497890909606999819363815033473898828005956046436141143962274799904438870459820568765435381503662080⟩, ⟨41, 50, 260883041610653282671158065505931736517894369574368191313222782101412693267505628481977986656464294402437413582323200⟩, ⟨41, 52, 59565686974446386067159091043489536292660164967161153126551053759411756240175729141780955848911606449332130599912000⟩, ⟨42, 42, 85429898175780516288380321804214882647964069481066713068634851577622348380214618806545124788503447204404843304800000⟩, ⟨43, 46, 188483715375530146581679882409419222345942915514749287783812665039923610009481009049043186864710154281862319951040000⟩, ⟨44, 45, 529149565531042035606594189469578522182521598664992086154178284450978575967110472864389312557922861287962678492448000⟩, ⟨45, 45, 19505586517671840173359702349947491464887592424615529349046692014134835126981486425596311506912230811808273564752000⟩, ⟨48, 49, 64667057269593859502912569428941259497413288339102900372683353911523008026166105372589659201607594199954353120448000⟩, ⟨48, 52, 21447038146871350581107092078751687877670334539883925627633894593640191169968395834256046247307357350589699774826000⟩, ⟨49, 49, 12946003311242777033259240198443272711846763942780123051364745915109571401124892702678591868887001637936584018880000⟩, ⟨51, 52, 21168505183924969404729077895910756866272018506898420100002285572943565310618156927317656036303365696685937440088000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13959, 3⟩, 151289536241845422281005298723955018559271830039292744750872001572984460634556759906118501358585307178058294897936000, leaf16_low0, leaf16_high0⟩, ⟨⟨13959, 6⟩, 123253566819096674284294589771649628730141102596409583286081419197675537133650816701678240822315365594119771967984000, leaf16_low1, leaf16_high1⟩, ⟨⟨11576, 1⟩, 214223580109140762996558756321708458893185850179738175429070431614265660938234379564260623045601682166994929856720000, leaf16_low2, leaf16_high2⟩, ⟨⟨3388, 13⟩, 2531587558507422629278704824145844166426579231742605214494624397535824564565522211754164430905390110873986456048000, leaf16_low3, leaf16_high3⟩, ⟨⟨2416, 3⟩, 21148570419181292024312361175071246893289236444895481334605192283191918131817742214296220554004869276128212899232000, leaf16_low4, leaf16_high4⟩, ⟨⟨2544, 3⟩, 79251295996511410898726923426424569765997207526481680667031924345265678121844739944312421365002969674227347791096000, leaf16_low5, leaf16_high5⟩, ⟨⟨3384, 6⟩, 28235516710944100565969788111641240045984036978851830421516686711202481274862174741316520076083475105222272298112000, leaf16_low6, leaf16_high6⟩, ⟨⟨4805, 1⟩, 7657765985801864378610018891137994684417050753031364642034644388021261182859961984423796027421960584250045003928000, leaf16_low7, leaf16_high7⟩, ⟨⟨4803, 8⟩, 77164887508743346339485827665726280115307151836763719978388478786651547919305979623354396446270616291448121884140800, leaf16_low8, leaf16_high8⟩, ⟨⟨7136, 0⟩, 19386945288852833201103666424531971717894110295915658328924635421695335757415685428221160158372173797188287789594000, leaf16_low9, leaf16_high9⟩, ⟨⟨9278, 0⟩, 141058780539106432280483008770920192207286310965876886341433994481491217813547077739929094685847599333522768479488000, leaf16_low10, leaf16_high10⟩, ⟨⟨4801, 8⟩, 101852896339505950350913745086754639467428559113014571212871307523919150164171619805497369398621515658111938458960000, leaf16_low11, leaf16_high11⟩] }

def tree16 : ProofTree 39 := .leaf leaf16_data

theorem checked16 : CheckTree geSystem15 graph tree16 := by decide +kernel

def normal17 : IVec := tab [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1]

def beta17 : ℤ := 20

def geSystem17 : LinearSystem 40 := leSystem15.append normal17 beta17

def leSystem17 : LinearSystem 40 := leSystem15.append (fun i => -normal17 i) (-beta17)

def leaf18_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf18_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf18_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf18_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf18_low2 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf18_high2 : Dual 40 := { den := 6, massCoeff := 7, terms := 9, row := tab [3, 8, 26, 28, 30, 36, 37, 38, 39], coeff := tab [1, 6, 1, 1, 2, 1, 1, 1, 5] }

def leaf18_low3 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf18_high3 : Dual 40 := { den := 2, massCoeff := 2, terms := 5, row := tab [14, 27, 30, 33, 39], coeff := tab [1, 1, 2, 1, 1] }

def leaf18_low4 : Dual 40 := { den := 2, massCoeff := 0, terms := 5, row := tab [14, 27, 30, 33, 39], coeff := tab [1, 1, 2, 1, 1] }

def leaf18_high4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf18_low5 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf18_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf18_low6 : Dual 40 := { den := 6, massCoeff := 1, terms := 10, row := tab [3, 8, 27, 28, 30, 33, 36, 37, 38, 39], coeff := tab [1, 6, 1, 1, 3, 1, 1, 1, 1, 5] }

def leaf18_high6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf18_low7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf18_high7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf18_low8 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf18_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf18_low9 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf18_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf18_low10 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf18_high10 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf18_data : Leaf 40 := {
  den := 6197413
  productCount := 77
  products := tab [⟨0, 53, 345252⟩, ⟨1, 16, 1072300⟩, ⟨1, 25, 411420⟩, ⟨1, 43, 825776⟩, ⟨1, 45, 80394⟩, ⟨1, 51, 26088⟩, ⟨4, 16, 140838⟩, ⟨4, 32, 330842⟩, ⟨4, 44, 1715802⟩, ⟨4, 53, 423394⟩, ⟨5, 51, 304754⟩, ⟨7, 25, 137320⟩, ⟨7, 48, 113158⟩, ⟨9, 27, 330842⟩, ⟨10, 17, 135394⟩, ⟨10, 22, 928376⟩, ⟨10, 27, 336046⟩, ⟨10, 53, 411420⟩, ⟨11, 26, 115084⟩, ⟨12, 17, 1158794⟩, ⟨12, 22, 3145788⟩, ⟨12, 27, 650006⟩, ⟨12, 28, 865346⟩, ⟨12, 36, 1087870⟩, ⟨12, 50, 420874⟩, ⟨12, 52, 544492⟩, ⟨12, 53, 948032⟩, ⟨13, 22, 496350⟩, ⟨14, 23, 475744⟩, ⟨14, 51, 339474⟩, ⟨15, 15, 1396814⟩, ⟨15, 18, 115084⟩, ⟨15, 20, 384954⟩, ⟨15, 27, 1504852⟩, ⟨15, 36, 392658⟩, ⟨15, 44, 1222276⟩, ⟨15, 48, 905334⟩, ⟨15, 49, 360660⟩, ⟨15, 51, 7704⟩, ⟨16, 17, 218480⟩, ⟨16, 25, 319164⟩, ⟨17, 17, 1002564⟩, ⟨17, 19, 206256⟩, ⟨17, 22, 236678⟩, ⟨17, 41, 321340⟩, ⟨17, 48, 257264⟩, ⟨18, 28, 330842⟩, ⟨18, 50, 1156618⟩, ⟨18, 53, 811366⟩, ⟨19, 51, 815218⟩, ⟨19, 53, 696282⟩, ⟨20, 25, 815218⟩, ⟨21, 28, 334880⟩, ⟨22, 22, 1575134⟩, ⟨22, 28, 415180⟩, ⟨22, 38, 318868⟩, ⟨22, 41, 115084⟩, ⟨23, 25, 5778⟩, ⟨25, 32, 5778⟩, ⟨25, 34, 352956⟩, ⟨25, 44, 212834⟩, ⟨27, 27, 140838⟩, ⟨27, 38, 841306⟩, ⟨27, 41, 228788⟩, ⟨27, 47, 228788⟩, ⟨27, 50, 14984⟩, ⟨28, 28, 716634⟩, ⟨28, 30, 26088⟩, ⟨28, 41, 378678⟩, ⟨28, 47, 620524⟩, ⟨28, 53, 301360⟩, ⟨38, 46, 510464⟩, ⟨41, 46, 464188⟩, ⟨41, 50, 577346⟩, ⟨44, 50, 484080⟩, ⟨46, 46, 423690⟩, ⟨48, 52, 510464⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨13959, 6⟩, 443175, leaf18_low0, leaf18_high0⟩, ⟨⟨13831, 3⟩, 373006, leaf18_low1, leaf18_high1⟩, ⟨⟨11576, 2⟩, 815218, leaf18_low2, leaf18_high2⟩, ⟨⟨7136, 0⟩, 238835, leaf18_low3, leaf18_high3⟩, ⟨⟨9246, 0⟩, 1003079, leaf18_low4, leaf18_high4⟩, ⟨⟨7104, 0⟩, 56579, leaf18_low5, leaf18_high5⟩, ⟨⟨4803, 2⟩, 809543, leaf18_low6, leaf18_high6⟩, ⟨⟨2544, 3⟩, 710562, leaf18_low7, leaf18_high7⟩, ⟨⟨3384, 6⟩, 404720, leaf18_low8, leaf18_high8⟩, ⟨⟨4801, 8⟩, 1087464, leaf18_low9, leaf18_high9⟩, ⟨⟨2392, 5⟩, 255232, leaf18_low10, leaf18_high10⟩] }

def tree18 : ProofTree 40 := .leaf leaf18_data

theorem checked18 : CheckTree geSystem17 graph tree18 := by decide +kernel

def normal19 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1]

def beta19 : ℤ := 20

def geSystem19 : LinearSystem 41 := leSystem17.append normal19 beta19

def leSystem19 : LinearSystem 41 := leSystem17.append (fun i => -normal19 i) (-beta19)

def normal20 : IVec := tab [1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0]

def beta20 : ℤ := 20

def geSystem20 : LinearSystem 42 := geSystem19.append normal20 beta20

def leSystem20 : LinearSystem 42 := geSystem19.append (fun i => -normal20 i) (-beta20)

def leaf21_low0 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf21_high0 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf21_low1 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf21_high1 : Dual 42 := { den := 1, massCoeff := 1, terms := 5, row := tab [8, 27, 30, 40, 41], coeff := tab [1, 1, 1, 1, 1] }

def leaf21_low2 : Dual 42 := { den := 1, massCoeff := 2, terms := 7, row := tab [1, 3, 8, 12, 27, 30, 40], coeff := tab [1, 1, 2, 1, 1, 1, 1] }

def leaf21_high2 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [41], coeff := tab [1] }

def leaf21_low3 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf21_high3 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf21_low4 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf21_high4 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf21_low5 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf21_high5 : Dual 42 := { den := 1, massCoeff := 2, terms := 8, row := tab [1, 2, 8, 12, 20, 30, 32, 41], coeff := tab [1, 1, 2, 1, 1, 2, 1, 2] }

def leaf21_low6 : Dual 42 := { den := 1, massCoeff := 2, terms := 8, row := tab [1, 2, 3, 8, 27, 30, 40, 41], coeff := tab [1, 1, 1, 2, 1, 2, 1, 1] }

def leaf21_high6 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf21_low7 : Dual 42 := { den := 2, massCoeff := 3, terms := 6, row := tab [1, 3, 8, 20, 28, 30], coeff := tab [3, 1, 2, 1, 1, 2] }

def leaf21_high7 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 32, 41], coeff := tab [1, 1, 1] }

def leaf21_low8 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 30, 32], coeff := tab [1, 1, 1] }

def leaf21_high8 : Dual 42 := { den := 1, massCoeff := 2, terms := 8, row := tab [1, 2, 3, 8, 20, 30, 32, 41], coeff := tab [1, 1, 1, 2, 1, 2, 1, 2] }

def leaf21_low9 : Dual 42 := { den := 1, massCoeff := -1, terms := 9, row := tab [3, 8, 11, 20, 22, 29, 30, 32, 41], coeff := tab [1, 3, 1, 2, 1, 1, 1, 1, 3] }

def leaf21_high9 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [37, 40, 41], coeff := tab [1, 1, 1] }

def leaf21_low10 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf21_high10 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf21_low11 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf21_high11 : Dual 42 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 39, 40], coeff := tab [1, 1, 1] }

def leaf21_low12 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 37, 40], coeff := tab [1, 1, 1] }

def leaf21_high12 : Dual 42 := { den := 1, massCoeff := 2, terms := 9, row := tab [2, 3, 8, 11, 22, 27, 30, 40, 41], coeff := tab [1, 1, 2, 1, 1, 1, 1, 1, 1] }

def leaf21_low13 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf21_high13 : Dual 42 := { den := 2, massCoeff := 4, terms := 6, row := tab [1, 3, 8, 27, 28, 41], coeff := tab [1, 1, 4, 1, 1, 1] }

def leaf21_low14 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf21_high14 : Dual 42 := { den := 1, massCoeff := 2, terms := 7, row := tab [1, 3, 8, 12, 30, 40, 41], coeff := tab [1, 1, 2, 1, 1, 1, 1] }

def leaf21_low15 : Dual 42 := { den := 1, massCoeff := -1, terms := 5, row := tab [8, 30, 35, 40, 41], coeff := tab [1, 1, 1, 1, 1] }

def leaf21_high15 : Dual 42 := { den := 1, massCoeff := 0, terms := 2, row := tab [20, 41], coeff := tab [1, 1] }

def leaf21_data : Leaf 42 := {
  den := 3623742863
  productCount := 77
  products := tab [⟨0, 41, 258606918⟩, ⟨1, 16, 562670658⟩, ⟨1, 54, 33238176⟩, ⟨1, 55, 33238176⟩, ⟨2, 50, 33238176⟩, ⟨5, 18, 120575430⟩, ⟨5, 20, 1638784802⟩, ⟨5, 50, 120889444⟩, ⟨5, 55, 14715596⟩, ⟨6, 34, 102478052⟩, ⟨6, 44, 542997292⟩, ⟨7, 50, 11606084⟩, ⟨8, 54, 31855931⟩, ⟨10, 14, 220879070⟩, ⟨10, 54, 404812777⟩, ⟨12, 14, 19114034⟩, ⟨12, 30, 151613110⟩, ⟨12, 50, 157319382⟩, ⟨12, 54, 586908197⟩, ⟨13, 27, 96564580⟩, ⟨13, 52, 1565344⟩, ⟨13, 54, 79818662⟩, ⟨14, 15, 254117246⟩, ⟨14, 26, 324527228⟩, ⟨15, 15, 1248568658⟩, ⟨15, 26, 2944423322⟩, ⟨15, 30, 97393470⟩, ⟨15, 42, 104964890⟩, ⟨16, 51, 18407070⟩, ⟨16, 53, 59750440⟩, ⟨17, 18, 396530664⟩, ⟨17, 45, 555944746⟩, ⟨18, 22, 469769172⟩, ⟨18, 41, 183405824⟩, ⟨19, 22, 225368742⟩, ⟨20, 28, 750285938⟩, ⟨20, 32, 43359542⟩, ⟨20, 45, 717047762⟩, ⟨21, 22, 620663196⟩, ⟨21, 38, 31672832⟩, ⟨22, 23, 2272570932⟩, ⟨22, 28, 652143470⟩, ⟨22, 29, 244746456⟩, ⟨22, 37, 971325476⟩, ⟨22, 47, 322109866⟩, ⟨22, 53, 1757902⟩, ⟨23, 23, 373140096⟩, ⟨23, 49, 225803520⟩, ⟨23, 55, 2244814502⟩, ⟨24, 54, 337843865⟩, ⟨25, 25, 325924468⟩, ⟨25, 33, 353171122⟩, ⟨25, 34, 899357786⟩, ⟨25, 35, 88012722⟩, ⟨25, 42, 101659112⟩, ⟨25, 51, 41593236⟩, ⟨26, 26, 1771115952⟩, ⟨26, 29, 397227362⟩, ⟨28, 53, 33238176⟩, ⟨29, 41, 479390618⟩, ⟨31, 44, 50151714⟩, ⟨32, 50, 28447680⟩, ⟨32, 54, 158489162⟩, ⟨33, 34, 125941764⟩, ⟨34, 46, 147397386⟩, ⟨36, 48, 78157510⟩, ⟨36, 51, 226581532⟩, ⟨41, 44, 35563012⟩, ⟨41, 46, 335102168⟩, ⟨41, 53, 33238176⟩, ⟨42, 44, 128349560⟩, ⟨42, 54, 101659112⟩, ⟨44, 46, 196208974⟩, ⟨44, 48, 78157510⟩, ⟨48, 50, 78157510⟩, ⟨49, 51, 79889768⟩, ⟨50, 51, 166759986⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨13959, 4⟩, 15836416, leaf21_low0, leaf21_high0⟩, ⟨⟨7136, 0⟩, 34510266, leaf21_low1, leaf21_high1⟩, ⟨⟨6337, 9⟩, 273986238, leaf21_low2, leaf21_high2⟩, ⟨⟨4803, 2⟩, 110822449, leaf21_low3, leaf21_high3⟩, ⟨⟨11576, 2⟩, 887136945, leaf21_low4, leaf21_high4⟩, ⟨⟨7136, 3⟩, 959226264, leaf21_low5, leaf21_high5⟩, ⟨⟨2544, 3⟩, 39078755, leaf21_low6, leaf21_high6⟩, ⟨⟨6817, 6⟩, 200141166, leaf21_low7, leaf21_high7⟩, ⟨⟨13831, 3⟩, 372978367, leaf21_low8, leaf21_high8⟩, ⟨⟨10944, 0⟩, 163755066, leaf21_low9, leaf21_high9⟩, ⟨⟨5767, 6⟩, 50816839, leaf21_low10, leaf21_high10⟩, ⟨⟨4803, 8⟩, 16619088, leaf21_low11, leaf21_high11⟩, ⟨⟨5767, 3⟩, 133734845, leaf21_low12, leaf21_high12⟩, ⟨⟨11294, 8⟩, 96944234, leaf21_low13, leaf21_high13⟩, ⟨⟨11326, 9⟩, 214266315, leaf21_low14, leaf21_high14⟩, ⟨⟨5056, 0⟩, 53889610, leaf21_low15, leaf21_high15⟩] }

def tree21 : ProofTree 42 := .leaf leaf21_data

theorem checked21 : CheckTree geSystem20 graph tree21 := by decide +kernel

def leaf22_low0 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf22_high0 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf22_low1 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 32], coeff := tab [1, 1, 1] }

def leaf22_high1 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf22_low2 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf22_high2 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf22_low3 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf22_high3 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf22_low4 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf22_high4 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [41], coeff := tab [1] }

def leaf22_low5 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf22_high5 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf22_low6 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf22_high6 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf22_low7 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [41], coeff := tab [1] }

def leaf22_high7 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf22_low8 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf22_high8 : Dual 42 := { den := 6, massCoeff := 7, terms := 10, row := tab [2, 3, 26, 28, 30, 36, 37, 38, 39, 40], coeff := tab [6, 1, 1, 1, 2, 1, 1, 1, 1, 6] }

def leaf22_low9 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf22_high9 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf22_low10 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf22_high10 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 37, 40], coeff := tab [1, 1, 1] }

def leaf22_low11 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf22_high11 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf22_low12 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf22_high12 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf22_data : Leaf 42 := {
  den := 14149307
  productCount := 73
  products := tab [⟨4, 14, 845722⟩, ⟨4, 15, 3490666⟩, ⟨4, 44, 5040698⟩, ⟨4, 51, 1103414⟩, ⟨5, 18, 61708⟩, ⟨7, 25, 770284⟩, ⟨10, 46, 72892⟩, ⟨11, 51, 668128⟩, ⟨12, 22, 3067070⟩, ⟨12, 27, 423222⟩, ⟨12, 33, 527622⟩, ⟨13, 17, 59928⟩, ⟨13, 19, 1218034⟩, ⟨13, 22, 189190⟩, ⟨13, 44, 1409300⟩, ⟨14, 15, 1080688⟩, ⟨14, 23, 1486886⟩, ⟨14, 26, 1162728⟩, ⟨15, 21, 2405804⟩, ⟨15, 33, 1926410⟩, ⟨15, 43, 642126⟩, ⟨15, 49, 81078⟩, ⟨15, 52, 147216⟩, ⟨15, 54, 138028⟩, ⟨16, 17, 590586⟩, ⟨16, 22, 3447520⟩, ⟨16, 25, 182480⟩, ⟨16, 28, 620096⟩, ⟨16, 53, 2361382⟩, ⟨17, 17, 3460862⟩, ⟨17, 22, 133702⟩, ⟨17, 41, 845722⟩, ⟨17, 45, 1852498⟩, ⟨17, 46, 458518⟩, ⟨17, 54, 528932⟩, ⟨19, 38, 61708⟩, ⟨20, 54, 4588930⟩, ⟨21, 22, 1759490⟩, ⟨21, 44, 1128980⟩, ⟨22, 22, 4661130⟩, ⟨22, 38, 1150480⟩, ⟨22, 41, 845722⟩, ⟨22, 45, 793530⟩, ⟨23, 44, 61708⟩, ⟨25, 25, 568076⟩, ⟨25, 34, 876782⟩, ⟨25, 37, 2153562⟩, ⟨25, 51, 1339670⟩, ⟨25, 55, 1741772⟩, ⟨27, 38, 1339670⟩, ⟨27, 39, 408106⟩, ⟨27, 41, 845722⟩, ⟨27, 45, 3265040⟩, ⟨27, 46, 2440222⟩, ⟨27, 50, 3471286⟩, ⟨28, 28, 1841000⟩, ⟨28, 41, 712020⟩, ⟨28, 47, 712020⟩, ⟨28, 54, 595566⟩, ⟨31, 54, 527622⟩, ⟨33, 50, 589330⟩, ⟨35, 54, 79872⟩, ⟨36, 48, 2443084⟩, ⟨38, 50, 147216⟩, ⟨39, 46, 1040062⟩, ⟨41, 50, 351122⟩, ⟨41, 54, 1498640⟩, ⟨42, 44, 454946⟩, ⟨42, 53, 1128980⟩, ⟨47, 54, 1895518⟩, ⟨48, 54, 240742⟩, ⟨50, 50, 842308⟩, ⟨53, 54, 1245434⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨11576, 2⟩, 2217894, leaf22_low0, leaf22_high0⟩, ⟨⟨9246, 0⟩, 2744236, leaf22_low1, leaf22_high1⟩, ⟨⟨9278, 0⟩, 43897, leaf22_low2, leaf22_high2⟩, ⟨⟨2544, 3⟩, 3476392, leaf22_low3, leaf22_high3⟩, ⟨⟨9278, 8⟩, 335126, leaf22_low4, leaf22_high4⟩, ⟨⟨13959, 6⟩, 1295498, leaf22_low5, leaf22_high5⟩, ⟨⟨2360, 6⟩, 4584, leaf22_low6, leaf22_high6⟩, ⟨⟨6849, 8⟩, 1324807, leaf22_low7, leaf22_high7⟩, ⟨⟨9863, 3⟩, 323974, leaf22_low8, leaf22_high8⟩, ⟨⟨4803, 2⟩, 86575, leaf22_low9, leaf22_high9⟩, ⟨⟨12935, 6⟩, 705192, leaf22_low10, leaf22_high10⟩, ⟨⟨4801, 8⟩, 670632, leaf22_low11, leaf22_high11⟩, ⟨⟨4803, 8⟩, 920500, leaf22_low12, leaf22_high12⟩] }

def tree22 : ProofTree 42 := .leaf leaf22_data

theorem checked22 : CheckTree leSystem20 graph tree22 := by decide +kernel

def tree20 : ProofTree 41 := .split normal20 beta20 tree21 tree22

theorem checked20 : CheckTree geSystem19 graph tree20 := ⟨checked21, checked22⟩

def normal23 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1]

def beta23 : ℤ := 20

def geSystem23 : LinearSystem 42 := leSystem19.append normal23 beta23

def leSystem23 : LinearSystem 42 := leSystem19.append (fun i => -normal23 i) (-beta23)

def leaf24_low0 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf24_high0 : Dual 42 := { den := 1, massCoeff := 1, terms := 4, row := tab [27, 30, 33, 41], coeff := tab [1, 2, 1, 1] }

def leaf24_low1 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf24_high1 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf24_low2 : Dual 42 := { den := 5, massCoeff := 4, terms := 8, row := tab [0, 1, 3, 8, 27, 28, 33, 36], coeff := tab [1, 1, 2, 7, 2, 2, 1, 1] }

def leaf24_high2 : Dual 42 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 30, 41], coeff := tab [1, 1, 1] }

def leaf24_low3 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf24_high3 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf24_low4 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf24_high4 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf24_low5 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf24_high5 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf24_low6 : Dual 42 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 32, 37], coeff := tab [1, 1, 1] }

def leaf24_high6 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf24_low7 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf24_high7 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf24_low8 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf24_high8 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf24_low9 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 41], coeff := tab [1, 1, 1] }

def leaf24_high9 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf24_low10 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 30, 41], coeff := tab [1, 1, 1] }

def leaf24_high10 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf24_data : Leaf 42 := {
  den := 2193609158
  productCount := 78
  products := tab [⟨1, 16, 55860978⟩, ⟨1, 26, 452749982⟩, ⟨2, 46, 54820612⟩, ⟨4, 15, 299100210⟩, ⟨9, 14, 170980450⟩, ⟨9, 41, 376024616⟩, ⟨9, 51, 116495406⟩, ⟨9, 54, 85695252⟩, ⟨10, 54, 309138706⟩, ⟨12, 36, 99391596⟩, ⟨12, 47, 16941696⟩, ⟨14, 51, 48809524⟩, ⟨15, 15, 821939850⟩, ⟨15, 21, 55136762⟩, ⟨15, 22, 326045504⟩, ⟨15, 27, 884948934⟩, ⟨15, 36, 48809524⟩, ⟨15, 44, 497956352⟩, ⟨15, 55, 345144220⟩, ⟨16, 17, 306848354⟩, ⟨16, 46, 185374608⟩, ⟨16, 48, 315948824⟩, ⟨16, 55, 466327004⟩, ⟨17, 17, 219918810⟩, ⟨17, 25, 35831606⟩, ⟨17, 27, 547156660⟩, ⟨17, 36, 133201654⟩, ⟨17, 50, 84630258⟩, ⟨17, 52, 110997740⟩, ⟨18, 55, 100706900⟩, ⟨19, 23, 244199394⟩, ⟨19, 54, 99504244⟩, ⟨19, 55, 23086568⟩, ⟨20, 55, 83108592⟩, ⟨21, 22, 55136762⟩, ⟨21, 27, 563023506⟩, ⟨21, 48, 12123534⟩, ⟨22, 22, 576305546⟩, ⟨22, 46, 1495702304⟩, ⟨22, 50, 50523244⟩, ⟨22, 54, 607843766⟩, ⟨23, 44, 48809524⟩, ⟨23, 48, 24404762⟩, ⟨23, 55, 131687252⟩, ⟨25, 35, 86009580⟩, ⟨25, 44, 195389870⟩, ⟨26, 26, 104437222⟩, ⟨26, 41, 158189814⟩, ⟨26, 42, 256670380⟩, ⟨27, 27, 267938562⟩, ⟨27, 41, 39269916⟩, ⟨27, 46, 261075200⟩, ⟨27, 47, 39269916⟩, ⟨27, 54, 18889910⟩, ⟨27, 55, 342150556⟩, ⟨28, 40, 417223378⟩, ⟨28, 41, 90663366⟩, ⟨28, 47, 90663366⟩, ⟨28, 55, 452749982⟩, ⟨30, 54, 35944254⟩, ⟨30, 55, 41414254⟩, ⟨32, 55, 56886184⟩, ⟨33, 50, 83261808⟩, ⟨34, 50, 48809524⟩, ⟨36, 48, 24404762⟩, ⟨37, 48, 211737836⟩, ⟨38, 50, 48809524⟩, ⟨41, 50, 50523244⟩, ⟨42, 46, 89590840⟩, ⟨42, 48, 23055618⟩, ⟨42, 53, 342792608⟩, ⟨43, 44, 54069062⟩, ⟨45, 54, 452749982⟩, ⟨48, 49, 18889910⟩, ⟨48, 55, 129691300⟩, ⟨49, 50, 123737530⟩, ⟨50, 50, 24404762⟩, ⟨50, 55, 606341066⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨6624, 0⟩, 81848854, leaf24_low0, leaf24_high0⟩, ⟨⟨4801, 8⟩, 376585485, leaf24_low1, leaf24_high1⟩, ⟨⟨4321, 8⟩, 65171527, leaf24_low2, leaf24_high2⟩, ⟨⟨13959, 4⟩, 39269916, leaf24_low3, leaf24_high3⟩, ⟨⟨11576, 2⟩, 146504459, leaf24_low4, leaf24_high4⟩, ⟨⟨4803, 2⟩, 414000249, leaf24_low5, leaf24_high5⟩, ⟨⟨3384, 6⟩, 12202381, leaf24_low6, leaf24_high6⟩, ⟨⟨2360, 6⟩, 355248777, leaf24_low7, leaf24_high7⟩, ⟨⟨2416, 3⟩, 236775795, leaf24_low8, leaf24_high8⟩, ⟨⟨9758, 0⟩, 315504009, leaf24_low9, leaf24_high9⟩, ⟨⟨13831, 3⟩, 150497706, leaf24_low10, leaf24_high10⟩] }

def tree24 : ProofTree 42 := .leaf leaf24_data

theorem checked24 : CheckTree geSystem23 graph tree24 := by decide +kernel

def normal25 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 113789]

def beta25 : ℤ := 247304

def geSystem25 : LinearSystem 43 := leSystem23.append normal25 beta25

def leSystem25 : LinearSystem 43 := leSystem23.append (fun i => -normal25 i) (-beta25)

def normal26 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 504511, 0, 0, 0, 0]

def beta26 : ℤ := 1428400

def geSystem26 : LinearSystem 44 := geSystem25.append normal26 beta26

def leSystem26 : LinearSystem 44 := geSystem25.append (fun i => -normal26 i) (-beta26)

def normal27 : IVec := tab [0, 165565, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta27 : ℤ := 345512

def geSystem27 : LinearSystem 45 := geSystem26.append normal27 beta27

def leSystem27 : LinearSystem 45 := geSystem26.append (fun i => -normal27 i) (-beta27)

def leaf28_low0 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf28_high0 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf28_low1 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf28_high1 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf28_low2 : Dual 45 := { den := 113789, massCoeff := -113789, terms := 2, row := tab [22, 42], coeff := tab [113789, 1] }

def leaf28_high2 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf28_low3 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf28_high3 : Dual 45 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 30, 32], coeff := tab [1, 1, 1] }

def leaf28_low4 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 32, 36], coeff := tab [1, 1, 1] }

def leaf28_high4 : Dual 45 := { den := 113789, massCoeff := 0, terms := 2, row := tab [22, 42], coeff := tab [113789, 1] }

def leaf28_low5 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf28_high5 : Dual 45 := { den := 1, massCoeff := 1, terms := 4, row := tab [27, 30, 32, 33], coeff := tab [1, 2, 1, 1] }

def leaf28_low6 : Dual 45 := { den := 1, massCoeff := -1, terms := 3, row := tab [30, 32, 35], coeff := tab [1, 1, 1] }

def leaf28_high6 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf28_low7 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf28_high7 : Dual 45 := { den := 165565, massCoeff := 165565, terms := 2, row := tab [27, 44], coeff := tab [165565, 1] }

def leaf28_low8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf28_high8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf28_low9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf28_high9 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf28_data : Leaf 45 := {
  den := 2323824538801598487676587396431692203897683729385823325479877856473221391650045807907177875914521248598875476783405
  productCount := 77
  products := tab [⟨0, 46, 187526416939768187529472564414233568414943149931924219339768428336104136595029396202627791423976509741289814096000⟩, ⟨5, 27, 149002637138878896691359795982615916911537827125032298391001059932483171400559934127374639257069495839752400312000⟩, ⟨5, 45, 354867091888349771461877019611464362224177135076208879188629817088965004059838945936100401198867011211266512136000⟩, ⟨7, 44, 88694926930971440047723510195921282358419057400234428066106689077887091632784173879621252700529430283042479640000⟩, ⟨7, 58, 393909514055447865092159588845604283528489698952944829053942362469145817946433563288570475311441274340958400⟩, ⟨10, 27, 237036788329911287500947056756749918900314100214251280252443960318899710097670200211621679348300145922185657792000⟩, ⟨10, 54, 295252021338226303417459278335301488508519044589420136477159337184535953761151502585824409213870016801697462120000⟩, ⟨12, 30, 94463702666319175985786827932241365763844687149843171354959156660188691088575014457157594339588255016898901080000⟩, ⟨12, 46, 43727552685860650819227128413795599958424879374201597062698835421732507003904885724522950928164240628790297758000⟩, ⟨14, 14, 222221989059291832032137865709453048969044468950860575236666212798968478216565812698395324389031386802049054180000⟩, ⟨14, 22, 63376556879766865343191526376358298121561253742349327690872597832017503657607600608529367838741938365883080906400⟩, ⟨14, 27, 66114637840852683550853120245094536501944827402450826568981951373759039642815094417749287840204972584008693464000⟩, ⟨14, 42, 281758122022492946763848682689612121700898571059424181931010228857028597693485571332837645733662639153645869896000⟩, ⟨14, 44, 142162315824418223436492365048144888335423675061269864467369121411427498400594304110112934916707406844255381484160⟩, ⟨14, 48, 82887386492433947030585945324494079921192637590843282075536136442723529199758560456165797428163554211006322374400⟩, ⟨14, 57, 447811224882998975045816966272840961746843729406709172824003143001740866278122597082525283153089975406053000⟩, ⟨15, 15, 462670252136880715497539939462953155015672144868219501365312890809666590256325453261367376010613250837549150824000⟩, ⟨15, 27, 13709776316173756514751362637953614146257105037676354072755134240947739237633895903516677408577410462629575024000⟩, ⟨15, 43, 270644198723502410233977200991409599742677910894369953592882981370998442661001667926651517276555265578536851528000⟩, ⟨15, 44, 4217435727026228183757451845976656257333174780192635236537196467950348095787559629121736516794684343767174168000⟩, ⟨16, 16, 125480756438998431901369169564821552528670948911816598958737023052661862555041701447140181390655551212478789472000⟩, ⟨16, 19, 149002637138878896691359795982615916911537827125032298391001059932483171400559934127374639257069495839752400312000⟩, ⟨16, 22, 77875572573440071355574931874434906092177590612806367806032012528171642117256881891624558336255733023314777700000⟩, ⟨16, 25, 256774263601265384447553145539573215225478376120015692301877928601175889588833740955367604503190173858089830560000⟩, ⟨16, 27, 125480756438998431901369169564821552528670948911816598958737023052661862555041701447140181390655551212478789472000⟩, ⟨16, 57, 29014540554848977460786341121839864338153204514990380601420226138245527443891857808721548154800880296275200⟩, ⟨16, 58, 5594954233641242854298693584956229986265030392145535054307144440120629295527097231357933906159903446652947200⟩, ⟨17, 17, 177791274867449431871525079381953415348201649327495779190271188602031861913044310615163205036125911866934936019750⟩, ⟨17, 25, 115101555778960795156978809617036266557230835667720554976283566789964854924793812796392024588879825590871994328000⟩, ⟨17, 36, 851075843449098563260480688599715999190817260977408699882737115260107665890378076112416670021322208416582774380000⟩, ⟨17, 45, 85379493560069312736035442881888442091347162922334291298140400700215273830536330958242439101180566595146003564000⟩, ⟨17, 49, 128782412378836610611165047439644325000709444180882254544260820717769557924941552960681597209266254068604782630000⟩, ⟨17, 52, 131216793539772319866595692133200847962673876904317672996888620890819482375496003688576286782094723635495631992000⟩, ⟨17, 57, 522279229710173541807701055959777292624959221200173648401318847464377422534953254705244031773240212570768000⟩, ⟨19, 19, 147723677812659523130829474683280140690843672129681399507657399999649601027512418696327621857214298065546545552000⟩, ⟨19, 42, 13685554096533873552711165884176310941051703792026749206902209975504368673609807748210110840717733058985353160000⟩, ⟨19, 56, 8632585596307853985707748850824868556270871197172113503449637710981566037486284552647450416548407668330168000⟩, ⟨19, 57, 236391795228172753767798514077820512132970606769682513803561756892276449295005396726967356758885088105928000⟩, ⟨21, 46, 460526688944091800557587629021829091133896126282675069097684708619899400154369580731682650126621374458239243944000⟩, ⟨22, 22, 338441647337421687747231330597851834755140780668545811463736744661919113549343836412044008766204812743621785900160⟩, ⟨22, 39, 47606803289965720445589878968156468072534275111623908124599134521703289132475192945374173024407089852306539648000⟩, ⟨22, 46, 966761037148986081506311419300380818803476752001938896979412509301961920200793907587736119574029568293131742640000⟩, ⟨22, 47, 395022820425829150197856942996399046004274760996385106488754702121913926260429325933540865647562553927959601872000⟩, ⟨22, 54, 185426048013732313016115920157341738819840304814595630567031796316756488607843773552196606031840420272553673008000⟩, ⟨25, 25, 270774043016743071060476260518122120090380544974559156569119446969257392438590154483977646940016281598004815234880⟩, ⟨25, 26, 24987172963348943325272644807883199976242788213829484035827905955275718287945648985441686244665280359308741576000⟩, ⟨25, 27, 201861215294397047835604861674440080883566351113170557691714168896188119198998355609379992702507931920289440736000⟩, ⟨25, 46, 131320793534652063323730189788850527639271066312976084404510788300576809380628361621277068494690502920298275752000⟩, ⟨25, 48, 54912734568219052678311311790471565146501336933936760834912884623516777247193123334278936688061400231090961616000⟩, ⟨25, 49, 779179037561683223840222754119973758786501480032724132171880240209491416213915207875420145215847464793747183768000⟩, ⟨25, 57, 1110225210922221704780636713195500984273905113998648353341694758631521464716848055145976171550859381257124000⟩, ⟨25, 58, 2143370228540753006141859811019625900547682995054563942793644895291667949505263467134360530298474986931214400⟩, ⟨27, 44, 250745141454396767137956342958134907968284392972516843599652983317151318929035137159379109838183656857926475116000⟩, ⟨28, 28, 354867091888349771461877019611464362224177135076208879188629817088965004059838945936100401198867011211266512136000⟩, ⟨28, 47, 30749810206314106058133254763576489951860217631763693964695589370292046513142944214598370028879201349546296344000⟩, ⟨30, 46, 2323807085591451729250355967133137597790579303886142015331995253840641800778945355646076820753871073415712966568⟩, ⟨33, 33, 22368196545800070121126421074008811101727501320829174479131505117182648349743859038304482766614801776194028555200⟩, ⟨33, 46, 208341324915095672277618121191246819112258834141516180684937505516747195931905445678613783929657406582098403899200⟩, ⟨33, 50, 366581364668061658249370282881084806235825267416881113529738620290361875294346661041562187087373351773397793080000⟩, ⟨36, 48, 208243404818785898344227418643295426278585518067189915834231753908326352819294492155656578641894760143159614112000⟩, ⟨37, 42, 198432086526842071530637392255195905984174981710442167975880253157174145539765909998584749097295575199078370602000⟩, ⟨41, 46, 568468510194272489138930054769759280120670639628345484742372392675066093413692417579536147886897386554587634796800⟩, ⟨41, 47, 392298615524578410206780523483766239627011774957122899362498123497828777120746689071434474041244901641147242743200⟩, ⟨41, 50, 291478679320446764658560184600128881656125597380425177987557517455270375471697403642603421705606383201740751848000⟩, ⟨42, 57, 267017873222160879530425023367656722532279490826360749013070197069361013432917821862872218526066072291808000⟩, ⟨42, 58, 1013588077041599824478266472799070533851604976182276319455106602081111344858235896310981800899626284932094400⟩, ⟨44, 47, 44997647577151209141777293969383024023607344750215751334229506989998596418956064977932331245579799485228190224000⟩, ⟨45, 47, 30749810206314106058133254763576489951860217631763693964695589370292046513142944214598370028879201349546296344000⟩, ⟨45, 50, 354867091888349771461877019611464362224177135076208879188629817088965004059838945936100401198867011211266512136000⟩, ⟨45, 54, 627127235667933368707120094642214582767882769625465312825270438189895938842377120007998550517680548463390190608000⟩, ⟨46, 47, 467531976981886711548134210973134986142664986623888482965453590564063551572515086456364188974325774830285023080000⟩, ⟨48, 49, 149002637138878896691359795982615916911537827125032298391001059932483171400559934127374639257069495839752400312000⟩, ⟨48, 56, 1830083793853412002427540611511617346831288771912837935426374727858811948600431431471026009912159876114208000⟩, ⟨48, 57, 324370303738188392387312088245921018569142339208079078906722598552568836740692424446094772505256320213640000⟩, ⟨49, 49, 335702468223484198447081921415702060676006641010839135441219218050815027399847643672787983736514280268722579440000⟩, ⟨49, 57, 709738545097583281204691040885257373334620250380444726739929509663136467308722606696832524242633168568084000⟩, ⟨52, 54, 2323807085591451729250355967133137597790579303886142015331995253840641800778945355646076820753871073415712966568⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨11576, 2⟩, 491151655314281595772157254883029082182866919117891214596983223997864355369682456871568287036307135390702740568000, leaf28_low0, leaf28_high0⟩, ⟨⟨13959, 6⟩, 393296555249740024351969430969901512938756455972473984019037380422977559677757521492215272036774877234444712608000, leaf28_low1, leaf28_high1⟩, ⟨⟨3384, 6⟩, 60098459110123751618543688805167351666997740617745052120655049668292460364972724714984745364324251898682231894000, leaf28_low2, leaf28_high2⟩, ⟨⟨2544, 3⟩, 188117716452641330463124054482206376963999276981259115526875806263290050539247957361825266441980039276510097293600, leaf28_low3, leaf28_high3⟩, ⟨⟨12935, 6⟩, 186388693323481024116955634863803744822786048332534307479753785985134811104144575400779078331300075680218644193475, leaf28_low4, leaf28_high4⟩, ⟨⟨7136, 0⟩, 176125650152293287171689875337013822456978295656528863152990590506021493950440428538786365373879368686485032534000, leaf28_low5, leaf28_high5⟩, ⟨⟨7104, 0⟩, 18827140739745557991611680289273105537655156397225687624217554139912607182236825798058492760737381381840267090250, leaf28_low6, leaf28_high6⟩, ⟨⟨4803, 8⟩, 177433545944174885730938509805732181112088567538104439594314908544482502029919472968050200599433505605633256068000, leaf28_low7, leaf28_high7⟩, ⟨⟨9246, 0⟩, 463164298846406186585981601696639108837984878437787755633181184614285994656971926554888163586682207072547601584000, leaf28_low8, leaf28_high8⟩, ⟨⟨4801, 8⟩, 169220823668710843873615665298925917377570390334272905731868372330959556774671918206022004383102406371810892950080, leaf28_low9, leaf28_high9⟩] }

def tree28 : ProofTree 45 := .leaf leaf28_data

theorem checked28 : CheckTree geSystem27 graph tree28 := by decide +kernel

def leaf29_low0 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf29_high0 : Dual 45 := { den := 165565, massCoeff := 165565, terms := 2, row := tab [8, 44], coeff := tab [165565, 1] }

def leaf29_low1 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf29_high1 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf29_low2 : Dual 45 := { den := 165565, massCoeff := 0, terms := 2, row := tab [8, 44], coeff := tab [165565, 1] }

def leaf29_high2 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf29_low3 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 30, 32], coeff := tab [1, 1, 1] }

def leaf29_high3 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf29_low4 : Dual 45 := { den := 113789, massCoeff := -113789, terms := 2, row := tab [22, 42], coeff := tab [113789, 1] }

def leaf29_high4 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf29_low5 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf29_high5 : Dual 45 := { den := 165565, massCoeff := 165565, terms := 2, row := tab [14, 44], coeff := tab [165565, 1] }

def leaf29_low6 : Dual 45 := { den := 165565, massCoeff := 0, terms := 2, row := tab [14, 44], coeff := tab [165565, 1] }

def leaf29_high6 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf29_low7 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf29_high7 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf29_low8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf29_high8 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf29_low9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf29_high9 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf29_low10 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [25, 30, 32], coeff := tab [1, 1, 1] }

def leaf29_high10 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf29_data : Leaf 45 := {
  den := 54993359277463384867324088284738439681366173188085810301113473315764189068268526123778554791991758
  productCount := 85
  products := tab [⟨1, 25, 8300618985059966818666078920770529736209169235568573378032964318150895206981973112738012870433020⟩, ⟨1, 42, 1002043307744795482920284186763063490629210464367458434394515639871071360891395319147482832158096⟩, ⟨4, 57, 13737624382809759899578767928231104780501076525645014768353498055066345974032388084471517102⟩, ⟨5, 27, 4269445001743600049441510018186657228110579484695698867522249542243542828911437518364272388860486⟩, ⟨7, 53, 5748756465777207879894059955124953503233832642276856864322076705926516525016722092996355540783634⟩, ⟨10, 33, 2545025639449208549737040258936503841788439168905475018631544369405121157244872738332464170905144⟩, ⟨11, 28, 5370715374373469235534916523598553842169714536224711856771864606387133683266077403108518538808280⟩, ⟨11, 41, 2709680522493863563296045069062929887899555413380505880704462196329936689613556247410373737785880⟩, ⟨11, 56, 6906353166565175876197130600635478212906672538293510093470429087669797365573036413555835104⟩, ⟨12, 27, 8577060520717854689409291550479735757728279265248386279260462722092778619701632840523900517336160⟩, ⟨12, 36, 873390551732247361145237526082040696564216693524434671678519250953005484847352019045406509227560⟩, ⟨12, 49, 1615815559654186967125015213090722601154240734003566643879598778732841277228790281978997456641962⟩, ⟨12, 54, 6434331691565098496447737468228052117761082221322473132124760749583669178940704271369620164603214⟩, ⟨14, 14, 3206141971172333926775869507247626061336500359819246405888810668646529651196528235529055223153000⟩, ⟨14, 18, 496461448678470363479824438184696173436944946438740525184348472316592961582971988118681485367120⟩, ⟨14, 27, 6930782614995734776696383786239802903915378619029692045796791657259577273705054144884809564647122⟩, ⟨14, 42, 7345258198786580495351019713822583551054197266300410246227639677110751921371822833857465765857134⟩, ⟨14, 43, 2389823129881950266642559782355650765592051634875760207791149291729995876816171696010348891780080⟩, ⟨14, 56, 35205109317210228524247762630874416370358022827583661301994222362658894106103921636874108012⟩, ⟨15, 15, 16208672721468035678373350521504830623300494473778996885853651153818703167533839541020058859365992⟩, ⟨15, 27, 20231442855652131120635378754103885523942665373588657416329797017361808334052516620314490961927412⟩, ⟨15, 34, 112624863340407478941756383002361492379418729235147378454047676994695922373311264215442788062400⟩, ⟨16, 25, 4475450955428517701531788772708875194912791673971197524894129355525144132653626345196633164895724⟩, ⟨16, 46, 2615792479078191040368059832356963644678306593828885461548419775810794199280422715887302975386042⟩, ⟨16, 53, 7115818022796484788050452107094350346477355262317166640266020328139938073326971221173953176120310⟩, ⟨17, 17, 7461250126515099374754561361911643583467467158975087343379569280592296575527465644926560941184198⟩, ⟨17, 36, 1424262574092888388467006584113690578949325053992998732880258757779534031779814961224511223651618⟩, ⟨17, 47, 2611631457647155859947910083159354604466989486842148403175997169190844694849389696323804496071170⟩, ⟨17, 49, 4404051073367899893899264447727494256750671388779709899326631515640338120863767415021458592074452⟩, ⟨17, 58, 27973226388327461617116659946462980964193140503167671406816981160265715751880152823328994742⟩, ⟨18, 50, 2297653125825135749612244110195731275513541747517433404558778008732539516627166980269917732879178⟩, ⟨19, 22, 2368511424675670693791111363473239764563817523545866053576015502890723950024136844668142338831780⟩, ⟨19, 26, 1710423225585285305894987733793278738702907054038017559884816329343390245279552304948136726522962⟩, ⟨19, 49, 192656730777806042118107506606131420981232246572808393533682577749640962814928574055708511595710⟩, ⟨19, 56, 47721807540174560651843633796924654784873705837303394605567140287761795368790253015342248374⟩, ⟨19, 58, 15005772933971845531437998991684274473111575241809628386412386931661551927441993893513050232⟩, ⟨20, 25, 3785239316151535198087067594559456362993172844260588823341935498211327145830983460923527720109636⟩, ⟨20, 44, 4889089370455613250872399440212057790774144072099040224409500164396705480620820760733299635443978⟩, ⟨21, 44, 2929903610686497583131162397171975894039454699343861521261099711763761523715895709629494331624740⟩, ⟨22, 27, 6930782614995734776696383786239802903915378619029692045796791657259577273705054144884809564647122⟩, ⟨22, 28, 8058659297539961353434873350115023887116982467802405446072929198210628279972287976183591023357742⟩, ⟨22, 33, 2886284578560420630122384220540346939028996581314500732975497764046588838399143684129030377147200⟩, ⟨22, 45, 9929884111872416350481654829467886215354480857094974740868065992951899108528903807371522089873582⟩, ⟨22, 47, 5711884472191662105039850229188243965505452426059351683900311299826346422855496805850749937762380⟩, ⟨22, 50, 1585679233393985564546354448672653333398606061168551050029716555234921822674121144071317574073524⟩, ⟨22, 54, 21578264618951441681367398921342516354673733346945336347573255149971627366251597408313596595830130⟩, ⟨22, 56, 35205109317210228524247762630874416370358022827583661301994222362658894106103921636874108012⟩, ⟨22, 58, 6130883726801954719147179302313197902887072702696411911819291331533343459321280783626366144⟩, ⟨23, 25, 220714867944499495458561067445112601373496215267328412550685070213265755608475678214740156467832⟩, ⟨25, 34, 1585679233393985564546354448672653333398606061168551050029716555234921822674121144071317574073524⟩, ⟨25, 35, 193750190598512139964896739964722658482673883271868176367845384997224025239670896154423959418968⟩, ⟨25, 42, 2649092375413563298360669873668595754767909377061884308782825251372342033109720810446092444493578⟩, ⟨25, 43, 3106999446504920125580945287985459540402492796581829145526182834259854594007619362343770533615032⟩, ⟨25, 48, 2829173049706397788818881008468942341099891027752503291430458290691942786657047649557542212206686⟩, ⟨27, 38, 713112830263903300069185071074509686109499845754493309692637805801038112468445954360595826799944⟩, ⟨27, 41, 6930782614995734776696383786239802903915378619029692045796791657259577273705054144884809564647122⟩, ⟨27, 50, 8516461848389720341242738234912456237313984680198243095826508212494499096379175288956127138720646⟩, ⟨27, 56, 28938134211849400148313488921864673019862809355679581736371554039701155550809069284181002116⟩, ⟨27, 58, 70351538294844211827636268224425605914131215837725457994848777786932279203746900468472521670⟩, ⟨28, 28, 8761467859225461301120214528036678504144138168858514719941640130246853967969211891933622673146350⟩, ⟨28, 33, 2886284578560420630122384220540346939028996581314500732975497764046588838399143684129030377147200⟩, ⟨28, 46, 5677049402836446117224651757937247008840251839558135000131723421951554887799322615376415773603624⟩, ⟨28, 58, 52918599095373184556640682076747371148154127797895175429237097999256207338321576975409190790⟩, ⟨30, 46, 2843936025832781536172355846991909650752024897032812267984833443617149120774134028699231851735804⟩, ⟨30, 54, 7635757230399101027494579802912189045487131318020609723903360667498600594644783408299604648962328⟩, ⟨32, 44, 4515247980316432537218113445274043158676839989405031453881704175439195835015200910863933822988690⟩, ⟨32, 48, 6930782614995734776696383786239802903915378619029692045796791657259577273705054144884809564647122⟩, ⟨33, 50, 3089809333752086639718991721092800970562851043356917667711278978362240518847397790576864868429028⟩, ⟨34, 46, 6865096987759126128169268120906321662281435137540224789060166219959679137761909913825894269943544⟩, ⟨37, 48, 1393269208649946456831743706228345161217257173232957283050329182755013739417767960944295501814930⟩, ⟨40, 46, 3095277117786816040664459430661321032370393355419402518770009357578838516944617429959405014996152⟩, ⟨42, 48, 253008697072173455881164058011587692595643472985736950413341882078187606578810734694795450874108⟩, ⟨43, 50, 2000922257197805838038547822882884233135841105758217037560537319731238918552512879390275609628156⟩, ⟨44, 54, 455679936088320592463209794866889906148902956534784129845276734544275220232629368753955080468920⟩, ⟨44, 56, 3620961870928684531213995192660940849037545621860385885262289557860152798825636841810184712⟩, ⟨44, 57, 18449824636382983051921996587965404871220850462724406108348078599159629213960225933701906676⟩, ⟨45, 46, 18389959486651163641514141192174896051600383265013322588827638654335685102472729837575928305164368⟩, ⟨46, 46, 4079665824425341875831059697437446562489712134373129221760906695026064580540993052998337228912300⟩, ⟨46, 47, 3550910311374710375685076454603831683751371063218301049931748228943126766178605677204633141352358⟩, ⟨47, 57, 26246088998283479776978834928760565061900961376242386406629426743033857369846771449881541920⟩, ⟨48, 56, 25703964626630870146945268209011714133604386711384886148082601032041624166356985347850334286⟩, ⟨50, 58, 50135106967414410163175060675689485919180800504747823380744507100841936441771951274351540908⟩, ⟨53, 57, 5720954703783308253184537543364459722442120352805985861508466146519280726087525711290795200⟩, ⟨54, 57, 11932082022041316960431545914396746270953283719846101558154788090593028493120185084171516674⟩, ⟨54, 58, 65140879901386255694613059667373760392292375746557451767156894032503488369213945167864591140⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨11576, 2⟩, 5111018981377621286667429601019269469025550267254356712345703275042789203544961739981575948727805, leaf29_low0, leaf29_high0⟩, ⟨⟨13959, 3⟩, 383688836539684399767028057108901920698279771352468939879677056010783845802426605151707020420208, leaf29_low1, leaf29_high1⟩, ⟨⟨4803, 2⟩, 10699929554149543084998409527767546617576504030912558718628111440033426737306104267876195189327322, leaf29_low2, leaf29_high2⟩, ⟨⟨13831, 3⟩, 4583016341572433988786383899445058239802056761416552624351392282104786209833548589133054170500545, leaf29_low3, leaf29_high3⟩, ⟨⟨3384, 6⟩, 3495690643661934562431468550903541212164836602039917614615373083428928398513755848226291471631318, leaf29_low4, leaf29_high4⟩, ⟨⟨7136, 0⟩, 5936461261430027649708932497695360909318697075520065520885327351550957429792122278857292216690586, leaf29_low5, leaf29_high5⟩, ⟨⟨9246, 0⟩, 9381785230291183359646525427835687894825245006245091046591579111216690439847663398618303113206930, leaf29_low6, leaf29_high6⟩, ⟨⟨2360, 6⟩, 7720647524194333439419647203643513390951967465537029503047148520898567737964493165358322409262788, leaf29_low7, leaf29_high7⟩, ⟨⟨2544, 3⟩, 1737806097043700993936083731034938169257482175503991790647856741376385620206380373629137668533118, leaf29_low8, leaf29_high8⟩, ⟨⟨4801, 8⟩, 5316346336778958149083498003694770416190818279075542007368388462494062398262913861560776869831095, leaf29_low9, leaf29_high9⟩, ⟨⟨2512, 3⟩, 626968470423963952878681784589851441554735753228235822752915991606811047194155995385898713860043, leaf29_low10, leaf29_high10⟩] }

def tree29 : ProofTree 45 := .leaf leaf29_data

theorem checked29 : CheckTree leSystem27 graph tree29 := by decide +kernel

def tree27 : ProofTree 44 := .split normal27 beta27 tree28 tree29

theorem checked27 : CheckTree geSystem26 graph tree27 := ⟨checked28, checked29⟩

def normal30 : IVec := tab [0, 0, 733307, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta30 : ℤ := 2489400

def geSystem30 : LinearSystem 45 := leSystem26.append normal30 beta30

def leSystem30 : LinearSystem 45 := leSystem26.append (fun i => -normal30 i) (-beta30)

def leaf31_low0 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf31_high0 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf31_low1 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf31_high1 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf31_low2 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf31_high2 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf31_low3 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf31_high3 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf31_low4 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf31_high4 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf31_low5 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf31_high5 : Dual 45 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 30, 33], coeff := tab [1, 1, 1] }

def leaf31_low6 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf31_high6 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf31_low7 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 33], coeff := tab [1, 1, 1] }

def leaf31_high7 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 32, 35], coeff := tab [1, 1, 1] }

def leaf31_low8 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf31_high8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf31_low9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [40], coeff := tab [1] }

def leaf31_high9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf31_low10 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf31_high10 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf31_low11 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf31_high11 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf31_low12 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 32, 36], coeff := tab [1, 1, 1] }

def leaf31_high12 : Dual 45 := { den := 113789, massCoeff := 0, terms := 2, row := tab [22, 42], coeff := tab [113789, 1] }

def leaf31_data : Leaf 45 := {
  den := 96582881349233276188531029004401559216733859084993314724882674232668517960124
  productCount := 73
  products := tab [⟨1, 36, 1602296513229088706331276531488653272896863486117875682571790245486872414010⟩, ⟨1, 42, 5206219042396552793366838025394090027668094738376449180978456085735931688084⟩, ⟨4, 56, 20948796590168927620389083693519821779010952585167010007299900361601616⟩, ⟨5, 27, 4307342388611321412259916032083013941956215488758547699597608149160126096024⟩, ⟨5, 42, 1677409696963604006662884874165317012749764727830492668479305129902834130294⟩, ⟨8, 46, 3859312045952390831167055428269421029464804206449178620108665078785762475076⟩, ⟨10, 22, 3682149083198177221856691624963992958229209702748905916139172618260402667942⟩, ⟨10, 27, 13920284928784911953782633743657513139418660818381734353105947693572795455434⟩, ⟨11, 49, 305724296139707742897509635265604812508717930788113318244012478085384842216⟩, ⟨11, 56, 23421212149362270693437025362793512804577048916968455777364445005360158⟩, ⟨12, 50, 4162359485696082891345821955508172012976223725509036814229500357815259501648⟩, ⟨12, 58, 22667062577355497090027172861809980832046016365713688209775937449726558⟩, ⟨14, 23, 11555072522846095304817645182956221842534047636934678278651271002795253239028⟩, ⟨14, 48, 2672717186092707771587267919758722510493236898838481373767864725047559295680⟩, ⟨14, 58, 11845531107707406567194320846805519681552986044593159632624284004264040⟩, ⟨15, 15, 30934576926066096461869414292486996034826443062668991007938652447795908396072⟩, ⟨15, 22, 29095931542431833996737240429853288671305573821233807031876383401848545088578⟩, ⟨15, 27, 24624756015982379681475586419355132864879671062641466414803610362897079661770⟩, ⟨15, 48, 4939808587595719785477205787252870715889392223440096005476578723788751962604⟩, ⟨15, 49, 11555072522846095304817645182956221842534047636934678278651271002795253239028⟩, ⟨15, 56, 80231963635050779316376472492164463940663971780266472337389931393382478⟩, ⟨15, 58, 13110013180287985089602094970641529972848790002161957916155498521186400⟩, ⟨16, 22, 8993746653057715354484640897062093972875917899909138149223716681167433796670⟩, ⟨16, 54, 1761083252013636095059341884623630587453383373741352281128983274716832542392⟩, ⟨17, 17, 16532332727985796594594421914747771362737212621825127372491143297191671748048⟩, ⟨17, 19, 4835237582319748934556793132018633242211628314713092113275718426538519116804⟩, ⟨17, 27, 2672717186092707771587267919758722510493236898838481373767864725047559295680⟩, ⟨17, 36, 19357032697964668444273504556818137657553723082733614905000715042125784059752⟩, ⟨17, 44, 8014172244249880529819025550649773163194322361433330814821014123179664492512⟩, ⟨17, 54, 18151393357179480334433780199598485672199059325389122673055972704050604898224⟩, ⟨18, 25, 2405034865247576969982440536033900022073846043175750786479743010600010336488⟩, ⟨18, 46, 19722093321886082766626583139095090677753977821635621802178210173038346238432⟩, ⟨18, 50, 4000902681778774396767155535481338225692700767783840455918212884926250120524⟩, ⟨19, 19, 2004537889569530828690450939819041882869927674128861030325898543785669471760⟩, ⟨19, 27, 12115429329588031318505513251254935832878096953936960206928709917516598264990⟩, ⟨19, 56, 195143393414841885896857707546902817019669794737730634785075052296202118⟩, ⟨19, 58, 632241036290289261203887061918005145647901978784399141765607258461180⟩, ⟨20, 44, 23251990608978479111842226785328411796463343283147306843060128558259478312012⟩, ⟨20, 48, 2531587333779452036564679557149623390767069607313483362223392414448136087124⟩, ⟨22, 22, 25436637384158541279103314036461628332924200894365121626426901923100116852758⟩, ⟨22, 25, 17609960261438442485192416829457912733538366718956979663078415842433258206446⟩, ⟨22, 54, 26504143942912068374435823688509491534390621434082230087105232863302556064706⟩, ⟨22, 56, 167698906921458135022871552433701594679462837670790183733741782251623440⟩, ⟨22, 58, 22770516034850271391571514743969429404087973660963251819185233113694010⟩, ⟨23, 25, 4409572754817107798672891475852941904943773717304611816805641554385679808248⟩, ⟨25, 36, 2025060637099256035894493158330461515985916582983046901698163632659313585158⟩, ⟨25, 37, 11311617885290200571186536127760810547117503336547169529454355733726416309660⟩, ⟨25, 43, 1451600324308798178465871784208667178393659751545172709505744869129864322944⟩, ⟨25, 48, 2401276233682446796286480070884541425522840351767684533100517083098426959256⟩, ⟨25, 49, 552937565260732650224579155610374704476267922583688320820153674655805148816⟩, ⟨27, 41, 14788146515680739090092781171013658343371333852775441580696574642564157560670⟩, ⟨27, 50, 7601461858584351429530896616142796871031917874060158855258298857659792151206⟩, ⟨27, 54, 11475236347919220617278375064994024994808639975910627954957176109135003848126⟩, ⟨27, 56, 153617611600916705655083132362441162889950112485421864453567158645766350⟩, ⟨27, 58, 32431018889412557693540934517297328835327157319764545722214967706201620⟩, ⟨28, 28, 11659133195569765648655891629180922858453812848164064174234789580925599417540⟩, ⟨28, 46, 12149532372263927121951434978308211713459545215903599446043265491679817859336⟩, ⟨28, 47, 9150037657598518334835204646922321820460201593758927492171527992195242902540⟩, ⟨28, 54, 20432729059498993737733868249582940572962763010536440227930425393081577391140⟩, ⟨28, 56, 76337878705319452561930993656754301567994933933881799740931160571890520⟩, ⟨36, 44, 5542420377483081375989173466575817306371251396150709350757297264073574933336⟩, ⟨41, 47, 2672717186092707771587267919758722510493236898838481373767864725047559295680⟩, ⟨41, 50, 11719307563167934042650687180657775628218321731081786867919687081325976800700⟩, ⟨41, 54, 4529513286180041191659283496753028429702910383924978795031705948453134274588⟩, ⟨42, 48, 9855282948218840257241621542979493527081423893694273685372665145017594514290⟩, ⟨42, 53, 1980530868024312472643932532319752930240095202598806879253435623422852521486⟩, ⟨46, 47, 1995323243665370080922878394593008168358230695874953616533336974594967869856⟩, ⟨47, 47, 668179296523176942896816979939680627623309224709620343441966181261889823920⟩, ⟨48, 51, 1386568813303559283230034518134384440983771512053858931669297131894061787042⟩, ⟨50, 51, 484149525128648354469681028225326232455614965210637252822977250754036635658⟩, ⟨50, 57, 31161244532046493277370419284443257831962587641997461594018757347435628⟩, ⟨53, 58, 9660502854562286301969419773327899431239183658801293903029734592507610⟩, ⟨54, 58, 12067877448987052554824314145348014499421554329469032472648888102272252⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13831, 3⟩, 7990771158685890847024118899849340657782662979465478292395663588635125701145, leaf31_low0, leaf31_high0⟩, ⟨⟨2544, 3⟩, 9351091883896747617489982157323787859685472994141646730377894411986012621991, leaf31_low1, leaf31_high1⟩, ⟨⟨7136, 0⟩, 2162853484927009194255397445532149488580394766182647419835344014152585462545, leaf31_low2, leaf31_high2⟩, ⟨⟨13959, 6⟩, 6818806880823288059432584077672032839384265720257343861850754612360076975852, leaf31_low3, leaf31_high3⟩, ⟨⟨9246, 0⟩, 8591113401075085912116745108185224416896829481462553043113886177463204926853, leaf31_low4, leaf31_high4⟩, ⟨⟨7104, 0⟩, 3461820628426184586704670328313159026432270086890635060368285248202348735861, leaf31_low5, leaf31_high5⟩, ⟨⟨2360, 6⟩, 11264422337467513679022368354390622172383636048272944241257990834464399736371, leaf31_low6, leaf31_high6⟩, ⟨⟨9278, 0⟩, 3299833183294141310171965925852651741226796394879736821846259484402590751817, leaf31_low7, leaf31_high7⟩, ⟨⟨11576, 2⟩, 13637641383896401872117743949547667848222535067900152801244585484523740080126, leaf31_low8, leaf31_high8⟩, ⟨⟨9895, 12⟩, 829004882856910129265411183504282762977084029562327886168322386921597061733, leaf31_low9, leaf31_high9⟩, ⟨⟨4801, 8⟩, 20112391949919640184598047603737643338147767373570281603561738282832137206714, leaf31_low10, leaf31_high10⟩, ⟨⟨4803, 8⟩, 2287509414399629583708801161730580455115050398439731873042881998048810725635, leaf31_low11, leaf31_high11⟩, ⟨⟨12935, 6⟩, 6775620759564833212623192808762416609899093743967835089819067708675887973481, leaf31_low12, leaf31_high12⟩] }

def tree31 : ProofTree 45 := .leaf leaf31_data

theorem checked31 : CheckTree geSystem30 graph tree31 := by decide +kernel

def leaf32_low0 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf32_high0 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf32_low1 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf32_high1 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf32_low2 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf32_high2 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf32_low3 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf32_high3 : Dual 45 := { den := 113789, massCoeff := 113789, terms := 4, row := tab [30, 32, 36, 42], coeff := tab [113789, 113789, 113789, 1] }

def leaf32_low4 : Dual 45 := { den := 113789, massCoeff := -113789, terms := 2, row := tab [22, 42], coeff := tab [113789, 1] }

def leaf32_high4 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf32_low5 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf32_high5 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf32_low6 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf32_high6 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf32_low7 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf32_high7 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf32_low8 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 32], coeff := tab [1, 1, 1] }

def leaf32_high8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf32_low9 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf32_high9 : Dual 45 := { den := 733307, massCoeff := 733307, terms := 4, row := tab [8, 22, 27, 44], coeff := tab [733307, 733307, 733307, 1] }

def leaf32_low10 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf32_high10 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf32_low11 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf32_high11 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf32_data : Leaf 45 := {
  den := 4678320896068894552164949015847552077898100149642146438849308758366276188610898292058820195486491068366882181573961608754956972705967
  productCount := 76
  products := tab [⟨5, 25, 144742994538278665773098402705219559238235334685280919462514157707777306722481789340114818923321745127541212311533489313180988117184⟩, ⟨5, 45, 393093702379539033583912952367594835134811840882651074436855376806780359709970641952323532942134726088263506538861975181636497255860⟩, ⟨7, 58, 2185209601662321232644607770688865506117450249668415654325145042078548060218189579368167826015881882998882502780784011162374320⟩, ⟨10, 41, 1326295561407546325198205898542369383179653628377071801181588358556314128360408992023327054586109077327509415770292627910052654919680⟩, ⟨10, 57, 4349889190787057219511543919544925987735986328953409526907457874091314183472547809029726477882315711360755017313236149267227000⟩, ⟨12, 45, 786214365918363357910870068860866460038837317694032097507074049592765574039948826472682204672537088303144863798337041033724409909337⟩, ⟨12, 47, 436156748247976223722488527574551724008666963008365922686710253248185779968410719265717795090808588258906094812223555477565352650560⟩, ⟨14, 14, 28630969150450732760240875688106246964198937290212281892283465799427011405806526349187775643820200065663751779580741350854343907600⟩, ⟨14, 19, 482982425745680438024678772184746150711448226749504109152135696139564892407182402182836861437674605723081597327850506018642893764360⟩, ⟨14, 22, 373410518977030195338238467640318418217226276767899749468572727267783530740724114460672494656802107583879125262080410001222332514400⟩, ⟨14, 23, 61905675830407463385942369777043337008791577452825724061235970097135379292932901395464986354256228421750849310934691790372776108720⟩, ⟨14, 42, 222776207580173796810636147020788607330957445391461279104719919601255888748037447878918216200010509082355097180166339844266656881040⟩, ⟨14, 48, 234697342433962361188462830473406057890473562870603019792597908610018745671009351444345277936465920939604868266730424919545140192400⟩, ⟨15, 15, 2023704615953923172894959273299840077175512810469944420248996199116387777766145156717517447368767663935875089218585724083239745132020⟩, ⟨15, 22, 935660071836729946604671817487312150790021270644137372239823662325274732741757281091456508040044138145891408156698627345919958900368⟩, ⟨15, 27, 1835369605018459147030397700632341327131083180029956018347075738029355896379180106488802452576021868557158070600601958595636724233280⟩, ⟨15, 44, 2880126279758012376356400219952801245917166451982768132790336680447506913488471109548620195758442053901848145628925742156007691077680⟩, ⟨15, 57, 122704313345809037634347655010581210337914490373501715643932382241686265102114525541494608351961064122984135749140636755933520⟩, ⟨16, 19, 73819335056152264031926770610438828464695958236223855798013701169646921715326018232067574598820050346815890189877603735378300504960⟩, ⟨16, 22, 142889264364206496370622958552926629362729492688867132638434609065511412805585105144057272155436604807347669797685876348076011823020⟩, ⟨16, 25, 80056476734693471367244647485545424666525884119284481047257639557242757881647681804616599618399498450985361125706834425319354772224⟩, ⟨16, 27, 533448981420537255127789684036661317049810310710330590631180998197558248233191588109659865835141208932824062168047148789550733379120⟩, ⟨16, 28, 73819335056152264031926770610438828464695958236223855798013701169646921715326018232067574598820050346815890189877603735378300504960⟩, ⟨16, 36, 1716409535753471491453603267840963349462489350784278490797557314331795370658720310346579157133061101102065695757652448839866414671536⟩, ⟨16, 46, 96407491132851784086164666660840189072724534393918709721023045467354771811786270828295410264429710546485557239573068978158781014680⟩, ⟨16, 58, 1328766445528773330972177418081999798682587038779424260296646877484655906770317874184105767201924211177309017657420011000945840⟩, ⟨17, 17, 915213805958924193349002610237329262999604572742444464001492448060102235980490992951060476126578033149987433576791581378943560214720⟩, ⟨17, 19, 117074583563154397723307284470384403252004663494011182712690648439098440032752412548981044549555072340577003022609938356596591454000⟩, ⟨17, 25, 117074583563154397723307284470384403252004663494011182712690648439098440032752412548981044549555072340577003022609938356596591454000⟩, ⟨17, 27, 185763232653060281980028887484419340282240377661845455303622252708257261463880755911574437332924123560835284796000772409325801662560⟩, ⟨17, 36, 432894676093292264257031603869941498336292308658407712805762571043349511089936404401079715570474966512303654747823228561018162802930⟩, ⟨17, 46, 1817644728861444094447146033971440814442153446231766212043464480918721449524404626892138457600607256632826855480418454687641119636960⟩, ⟨17, 50, 1579993934693869534580911334803625487895928413410231972392805677253126196769803116650380411649770273846763889027285207435047395100520⟩, ⟨17, 52, 262022932540835779344485488603880693958509011636596514629278520508605449596724289511354928422619285122321932019442079959397137166600⟩, ⟨19, 27, 186116831649259121386101084852810735238521410073879043302677401185859350093297108354539269230388526575132106504949094047108852584160⟩, ⟨19, 44, 394206226052649543798746490639016271708311316008682412096084318699620085665672212603587624205223056963572588318807352289483006228160⟩, ⟨19, 56, 13171853565533472649315895769093268369255991333799353050101047480815443079579797381248333831227257687878727149156848720757654040⟩, ⟨20, 46, 81283210873847196133610486075152599972106094940127763997668078773431202651310960712578268072976807367886319241412042916151347780920⟩, ⟨22, 22, 1166280512078177468655119096445452469646716654253607851313019635433617096445711540515407055796393045435371684815039838311463610742008⟩, ⟨22, 25, 1892077107724445369840505296454718257143643695756489396082237269377901976619423853401665464210669460243824775880013435844565104602280⟩, ⟨22, 46, 122493262173992842959322594434391318834544577224308014492625454282261546078981315752154427034446866021113678812055208011046923118880⟩, ⟨22, 54, 831384702385046187495115018550473146033302032650664231357674639716735078791621680487890571903051267328427606645259322491103577938580⟩, ⟨25, 26, 268427069789225804353799291902097748177465118627416459249129739191677177425913974083614571978701187173001633487577475058255725914040⟩, ⟨25, 27, 192353025047198520594205659982707343774747397782935729975881516483903762971873743543030706498687488018244929723844064358926276425920⟩, ⟨25, 36, 331207105074948653665370554862765363111511954210314114067194216752309639908586648173966905500900579874651825896176505255192905805440⟩, ⟨25, 43, 268427069789225804353799291902097748177465118627416459249129739191677177425913974083614571978701187173001633487577475058255725914040⟩, ⟨25, 44, 691861320724342566151341836874420956570086150828411437219587919325027091111862778271851643269046721868440829975023632896630955524920⟩, ⟨25, 58, 536056116168997477978408705177497058032736413102085585487190735676572512890195568775865405542473651674214901178990484451445980⟩, ⟨26, 36, 819556267302245208704822029915893854706587974286835654516633864810459619919787399496166284414637201295671306414626534901535730423680⟩, ⟨26, 44, 315264524806599741334907471596206260193990319831959644075993532432102196351013283640923973828173716824127068933665000790442344755840⟩, ⟨26, 47, 315264524806599741334907471596206260193990319831959644075993532432102196351013283640923973828173716824127068933665000790442344755840⟩, ⟨27, 27, 533448981420537255127789684036661317049810310710330590631180998197558248233191588109659865835141208932824062168047148789550733379120⟩, ⟨27, 41, 371883971318255145709329021258868104447544225216270815675605589159489162456978251626175082686821994493597539012996274779777408148000⟩, ⟨27, 44, 1863473937620321696592113682626722312894172341953732712008034547607989509653395004270196399660465264651146410374976301841978953784800⟩, ⟨27, 46, 122493262173992842959322594434391318834544577224308014492625454282261546078981315752154427034446866021113678812055208011046923118880⟩, ⟨27, 47, 24884576378636434750124250465088089116755884857556845006378288891629647147387161731155758192554365376220516174380282642178722311180⟩, ⟨28, 28, 393093702379539033583912952367594835134811840882651074436855376806780359709970641952323532942134726088263506538861975181636497255860⟩, ⟨30, 46, 971797256239609913227190457619911889390470943936238711251173845525728976073119514286011717640755654963634604505130620260115197396520⟩, ⟨34, 36, 83405679012998617606575283568561050718721507107662164462220909931750583955910292479789478026260012314463577712509602113493675428720⟩, ⟨36, 36, 72661773798551310070852650103554707050599023407250811464263486321556580200972787659432106359143212639764565746935974644545755470160⟩, ⟨36, 42, 40858518420817901598457284606432845012664684307604252062874395734728154268199007907923864979914591185410105159681162766197378117920⟩, ⟨36, 48, 814669545306118315578205634191539027843035761509119608588122326679765069025150736122733683724521189247715795032987597947740653870148⟩, ⟨36, 57, 1624456686379970325136264679889821737695685474225211451319463529656359563854479683289692958953595067888849413421365510170314880⟩, ⟨37, 48, 185763232653060281980028887484419340282240377661845455303622252708257261463880755911574437332924123560835284796000772409325801662560⟩, ⟨41, 47, 534290570268884788451135717506682425938591533376178722309648609405797549337215160511834496234565594205871138362460218957976578202160⟩, ⟨41, 54, 645615085613397594464603622777033100957069259867736394851371631058634470583910791278347950964809034559986862476815736685650229107360⟩, ⟨42, 42, 200908604382119927185052230748809357531599659340765693425729007247758378196082851768104158168107637025191406659413815687774224303760⟩, ⟨44, 48, 70591637792894577590201577451031780923801330432685261280096435429204540879007750973978200195065058433503467007707029497977500328560⟩, ⟨45, 46, 844774037461555680309323870085057670389496165899127764475556855773130985352146984796146909500662515760611794412959532784298842095600⟩, ⟨45, 50, 393093702379539033583912952367594835134811840882651074436855376806780359709970641952323532942134726088263506538861975181636497255860⟩, ⟨46, 47, 600363000088942943947307582649243873993597183343090565722889274857621801880304308690644006369519846510075600875363526020989804137040⟩, ⟨46, 48, 233512410355121931596690901094079624551726478904302786531453409702521232784087445367058853125312220363432451261138211643990351188560⟩, ⟨46, 50, 19438921160042865926689857704030030833587699528617812442655616253295181428152852100238016095014767413003284102978503338211633495160⟩, ⟨46, 58, 1152005964025375020706639743088580458647600753707693727832349692247763877001238205548490481477283751226446487505177957914350800⟩, ⟨47, 47, 172904448333081035539406090876747229554650182009212291596588321971407685564738673908136102330525579910803586512589503469414987125200⟩, ⟨50, 54, 144742994538278665773098402705219559238235334685280919462514157707777306722481789340114818923321745127541212311533489313180988117184⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13959, 6⟩, 549299118690428530658415512904820457917624624586597797686967717328162606952614762646039770551213247328392713231834946133158814921720, leaf32_low0, leaf32_high0⟩, ⟨⟨13959, 3⟩, 578951341855062442010874777287558416656500187424516138511667335969730872554779954367967100783260843962527617821510128697076222074080, leaf32_low1, leaf32_high1⟩, ⟨⟨11576, 2⟩, 752332959794782859099874751584067995552050374732347055312982057507383565143557148382224733821477264498082740384776160620102000224880, leaf32_low2, leaf32_high2⟩, ⟨⟨11576, 6⟩, 36322207757637032088690676144693794673525670444259991158378247761074329687180018675910578728262583002557896279374946713739128839300, leaf32_low3, leaf32_high3⟩, ⟨⟨3384, 6⟩, 61198696559088441275014871783327102885975228457828752544755908146275236879911450071388870438665677640356269428853834637451160102495, leaf32_low4, leaf32_high4⟩, ⟨⟨2544, 3⟩, 558071362643734866629690043425173490953439082744599701716646093011267924351048124508863653272615158538793098773665424939825356196920, leaf32_low5, leaf32_high5⟩, ⟨⟨4803, 2⟩, 197079854649662275613822549320296440988871080075495334172881613930097987839286889698300768995395455376767498207529299641567895054240, leaf32_low6, leaf32_high6⟩, ⟨⟨4801, 8⟩, 1035804171865425072054489787459721216247085457008987332332648440454527642227233926077110824745274465628452713122053569622188412004080, leaf32_low7, leaf32_high7⟩, ⟨⟨11294, 0⟩, 75110326867627403970558517458843865315712716680148642266958321516937191848535561555506829773856754208959172673129476965842198535580, leaf32_low8, leaf32_high8⟩, ⟨⟨4803, 8⟩, 196567241982506291303502482665401712350844804757171716857105811412872843012974218716692543705891625660901556335440888097882344306800, leaf32_low9, leaf32_high9⟩, ⟨⟨7136, 0⟩, 188582650137635493114119901198993146670857000284864896730507094732225915126245653553316815573962384432505245054838483030960611871392, leaf32_low10, leaf32_high10⟩, ⟨⟨9246, 0⟩, 449000963265303844345895144614654437685613922445329079557810116595720072987530583805497705096615608088585660260954449655162828574480, leaf32_low11, leaf32_high11⟩] }

def tree32 : ProofTree 45 := .leaf leaf32_data

theorem checked32 : CheckTree leSystem30 graph tree32 := by decide +kernel

def tree30 : ProofTree 44 := .split normal30 beta30 tree31 tree32

theorem checked30 : CheckTree leSystem26 graph tree30 := ⟨checked31, checked32⟩

def tree26 : ProofTree 43 := .split normal26 beta26 tree27 tree30

theorem checked26 : CheckTree geSystem25 graph tree26 := ⟨checked27, checked30⟩

def normal33 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 876443, 0, 0, 0, 0]

def beta33 : ℤ := 1918240

def geSystem33 : LinearSystem 44 := leSystem25.append normal33 beta33

def leSystem33 : LinearSystem 44 := leSystem25.append (fun i => -normal33 i) (-beta33)

def normal34 : IVec := tab [0, 191159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta34 : ℤ := 337000

def geSystem34 : LinearSystem 45 := geSystem33.append normal34 beta34

def leSystem34 : LinearSystem 45 := geSystem33.append (fun i => -normal34 i) (-beta34)

def leaf35_low0 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf35_high0 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf35_low1 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf35_high1 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf35_low2 : Dual 45 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 32, 37], coeff := tab [1, 1, 1] }

def leaf35_high2 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf35_low3 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf35_high3 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 32, 37], coeff := tab [1, 1, 1] }

def leaf35_low4 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf35_high4 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf35_low5 : Dual 45 := { den := 1, massCoeff := 0, terms := 4, row := tab [27, 30, 32, 33], coeff := tab [1, 2, 1, 1] }

def leaf35_high5 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf35_low6 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf35_high6 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf35_low7 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf35_high7 : Dual 45 := { den := 191159, massCoeff := 191159, terms := 2, row := tab [27, 44], coeff := tab [191159, 1] }

def leaf35_low8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf35_high8 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf35_data : Leaf 45 := {
  den := 83313499331017543784115052741590323185172043617917212310875115066094233786123112588052479309646775553140103571356092051659715200
  productCount := 77
  products := tab [⟨4, 44, 13550174752880838142583180229377676477886184383189010769657746954557031538333009423727934814832705551350472679495624602447392000⟩, ⟨5, 48, 10300983715293384689457572346404997248195035590809220130275087954005763146560706730847628663379937357570579014084390361452117000⟩, ⟨7, 25, 2195669271961236953420332380499306606987399345277630175307456843831646906273812089042675084588956448008865714906601507707072000⟩, ⟨7, 42, 1564082303660330453886198389529647906312467410121632675985599733351079304323126467267571008316914115550746019275353389407520000⟩, ⟨10, 27, 12601006494795322110961573065405916176778965291314733659871453867410061038461119811719950197891050510766494875017499548514016000⟩, ⟨10, 33, 20735378915125498458488182325239886532964025724199564383116533012596373304046257779637946395006161187982535228900642921463072250⟩, ⟨10, 41, 972874689799762516575074143352871581640500783266739532147023075472231847536868968210522405668602842291260209724775721125456000⟩, ⟨10, 46, 24582473439967733975680554109902598811637666471906344129315639992469980638902834754218106014916989551387199050967745985597728000⟩, ⟨10, 54, 1056511150286500993790520240656922794686670317006073859515393636308283399647251972394628580859480754622623488624040037072012000⟩, ⟨12, 15, 10324734382256442314778104199317223426708368714061810660070504121202351638410796137589015361976822266734531943517525003828012800⟩, ⟨12, 22, 20480394804190010399916065053798159704979654805215593370817327168750003740315089717855098054328891164276809092808871581236384000⟩, ⟨12, 41, 11069619324879942480394581702307498771901896388371331307290158299301974321179199486987876679374859295186888260428503405405856000⟩, ⟨12, 54, 782285922143727093993785610788224524033590898708722696784033919841948271771003472517551947195752349499246365822226828254528000⟩, ⟨12, 56, 304413974000817455674990604947543260336396859356092530313508259663731403103495030141526998873628875011517652824263736880000⟩, ⟨13, 19, 1056511150286500993790520240656922794686670317006073859515393636308283399647251972394628580859480754622623488624040037072012000⟩, ⟨13, 47, 15482273694254163580463252901806170469746935276138288567307422849931535791369351579039620236261725015525895863215765354053808000⟩, ⟨14, 14, 3382142789241147584993430347047871927317081084403746977300390221779465126262998774957481016631162052300530634373497586296640000⟩, ⟨14, 17, 3001354124895529353788579948968237816742540982188683290704954983145164270018315807292495886849790225376922237070742309396409600⟩, ⟨14, 22, 189996466837644094664397189393263196829138952594022730233750541535159614466617719094912844643894242238699516442570483943232000⟩, ⟨14, 23, 2219226211985978304381926771559047595371651872474467494983341508452852145001870006387195091045885688479549068858614620442368000⟩, ⟨14, 27, 9623093682229000875803888239264304069576581487081337523446885518638492710448405359382143958142129448080479618696622736952032000⟩, ⟨14, 44, 1745799898427851966456445885775350887744346627269640756385323660462182580890586329238820818130683648416828036415842642332864000⟩, ⟨14, 46, 3382142789241147584993430347047871927317081084403746977300390221779465126262998774957481016631162052300530634373497586296640000⟩, ⟨14, 49, 380861488952260276618688765938038453986639683257046707234283942688765672885082833477116719434732001013347373531735575813061632⟩, ⟨14, 57, 10968300809457212783376166840409637215809650359351856644611266456904278598083196663601443875065414130007893526631617872000⟩, ⟨15, 15, 8331345070830693551033816754894591180957743071247896720749961246316749094361186982311928237634762522166973796006715720910723200⟩, ⟨15, 21, 13453339316711042115482622386308386537344215465244658128837486059227435308015146294394747932367418080542000487715124607696304000⟩, ⟨15, 22, 540119615613010927133472723169827629235510085656265589675848379015672550687921360279541538906629661080516939773531002976384000⟩, ⟨15, 33, 1636270717675422628680946007507939348142273598281092645646473567198052195291886150372228131777694767037703527857292776610944000⟩, ⟨15, 43, 167128286275440191595462723267694908344187423696046072632897918682382128272039859223910295639614092721503987883785671432512000⟩, ⟨15, 48, 20255525419731389161479356466795430703978671273330970025145670356831700218413886942694567002390346726060519350027328650399008000⟩, ⟨15, 49, 9646820608330276743302314137246368735845807766708090939815744600998341056628742821624337959366567130930180184849881361054521600⟩, ⟨16, 19, 652342455210456989454549410338502665175662209158112718626954460002430018574142157451716976101155902183096382237662304769296000⟩, ⟨16, 27, 3300669495274455095354927402895398145461400943527172198111323444579039941755115061298441514909946900858500547598289015114904000⟩, ⟨16, 46, 1260733175913850222098433809063494251847325559331333677793184551775548412765879492909749544156584492635607636217914106569088000⟩, ⟨16, 47, 1093613314786845215529498619377571634731923314841609354752381547845873986133330033477699410668047586441965534082027123269904000⟩, ⟨16, 58, 97040999949107633486907404926370132593031062137149676668610086825638011578913785855250878674865692581894666705052877302875⟩, ⟨17, 17, 25154415715375346283769781083673639026599872697384733766803327775100215097463360898976237232169799712317712170314096097582528000⟩, ⟨17, 45, 5096822866861130172397158485347279310703560467116360346811740997746717093020961448002591392435384131208031028145284911615971840⟩, ⟨19, 20, 1163005022577888693672233303348229733382426063245264770663065656211728934492043868089228561091147052586760301473018692005304000⟩, ⟨20, 20, 843985752471995005169851190799741508924807547014982301667868722492290067446140504720455827256777679524874335340767149730464000⟩, ⟨20, 25, 508008845782359362867915655786255559814496528734627848826217149165655432582999206238532209611875763546766694878458275665288000⟩, ⟨20, 44, 20915999546685752393198502091530600580525049225152503688839313647835877810528085130909328955632854017782444733312792623324256000⟩, ⟨21, 22, 4982861884468118152532187054362793768515396573712856890400694525309060463134681209516703491408350790769721169860475909635600000⟩, ⟨21, 27, 8520693822440482040830039862960377344161328141048985282585187638278493391960304868273562970308279852216223200461413805476876000⟩, ⟨21, 44, 7840154658491468987934317354379263809744814908317181721340666478960206063854631740724376912966953393875950397602691664802608000⟩, ⟨22, 22, 8899953191391838808226035702558020252655155803113480176468801331376942652730051375763484170767105364926144114428539049044096000⟩, ⟨22, 39, 9257050078700770612259796394327323534397492301386551911944401384796387882623541091457698041816402802407748662229684134345248000⟩, ⟨22, 41, 7877393576586713453701845970172770507636327583391440809683456947639233919347917178788521891353381230895055351993529287399562000⟩, ⟨22, 45, 8470411528765652016984305350196321837999526339508483767682054681384251734782997387176012017018650819198592478489377136586016000⟩, ⟨22, 46, 19485331641068507321543571426748005603551442811443168286781330127997642690637093051527351288020100325068113577545761358195571200⟩, ⟨22, 47, 12817453955124143924667410392145524893781143186535225724230709609718075529786441511249120365591942341795344301548793416785728000⟩, ⟨22, 51, 2219226211985978304381926771559047595371651872474467494983341508452852145001870006387195091045885688479549068858614620442368000⟩, ⟨23, 48, 893441830652085099306575523313092888038363868230337449946376541159973093229081713920850213151180967524608449973910533073536000⟩, ⟨25, 46, 401510605823165954266689964091305599082300870903513094975901746810445739487286119629490517476374097453830062458154974501721600⟩, ⟨25, 49, 782285922143727093993785610788224524033590898708722696784033919841948271771003472517551947195752349499246365822226828254528000⟩, ⟨25, 57, 865743233290490383630177103371738213755467241478895788584981566118734801305898947339518945815727891257453648125142880000⟩, ⟨27, 38, 2677932344195580069975155385501832879593560272901109660241058972030383637473238672885976933525459382125098720145015767435589600⟩, ⟨27, 39, 382757047664503532206760340959935276307400141098678256696016596308579590858860045129185064516145291983168780827261059153632000⟩, ⟨27, 41, 7877393576586713453701845970172770507636327583391440809683456947639233919347917178788521891353381230895055351993529287399562000⟩, ⟨27, 44, 1105486076949790459123908133942587490838783760961723328446918862599327382846478369184936195584829767718175051339853714475488000⟩, ⟨27, 45, 4933033265623436971006865183819165830830242607975728321496687580055969858503334397421536456494267282862023958161871150539244000⟩, ⟨27, 54, 510603375127519523045994898154928979425397941036643312814093641245153162065036995851599279119597294514829854709298205571648000⟩, ⟨28, 28, 13453339316711042115482622386308386537344215465244658128837486059227435308015146294394747932367418080542000487715124607696304000⟩, ⟨28, 46, 10300983715293384689457572346404997248195035590809220130275087954005763146560706730847628663379937357570579014084390361452117000⟩, ⟨36, 48, 3570576458927440093300207180669110506124747030534812880321411962707178183297651563847969244700612509500131626860021023247452800⟩, ⟨38, 46, 7267545004896559481938474792512348817776033778964663384724997800200451169543892563584362179479122806947170567945175534043488000⟩, ⟨41, 47, 3382142789241147584993430347047871927317081084403746977300390221779465126262998774957481016631162052300530634373497586296640000⟩, ⟨41, 56, 4030320599424620001740135353481592647275160134832479681691533160232793222073200017791788408773697199008678849259166739200⟩, ⟨42, 58, 92994295077380976913409806323091839274597409250244505604417841683624058412075799876260481173787591902991070886028062400000⟩, ⟨44, 45, 5613317600914297073391578664645291930432521927436526159370541265248873503292998321415838174292925103587677380288212719762544000⟩, ⟨44, 48, 11764974733913636290685829099485039847586771073414916917377037324819677068397073667490693641011432431930350025741701070323720000⟩, ⟨45, 46, 5977646687591529005226056864498361385440533145289970741345263674487353610303990659954746717585479836532357880542935046393344000⟩, ⟨45, 54, 13453339316711042115482622386308386537344215465244658128837486059227435308015146294394747932367418080542000487715124607696304000⟩, ⟨48, 49, 1163005022577888693672233303348229733382426063245264770663065656211728934492043868089228561091147052586760301473018692005304000⟩, ⟨48, 57, 307633032411960660590917300809763287606311660564345493807867236115977609007727198763363042882093600194396150693011936000⟩, ⟨51, 56, 7417111956972949979082786480237470308420036620543130721492136520158275997206588551797237230811217951865947809900492576000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨13959, 6⟩, 16093025521433647372082415270138270144414102000872005631534113176646028165176309897457228903465438718031932289722373956630969600, leaf35_low0, leaf35_high0⟩, ⟨⟨11576, 2⟩, 13358274797112504427817934037383732695206507877950214151413439972997319223026375752230095908443923031322574018913721409055168000, leaf35_low1, leaf35_high1⟩, ⟨⟨3384, 6⟩, 296489148428138560535011272416177622098140322820209847713521752537962601222818042075157588527927491892063124413050381527072000, leaf35_low2, leaf35_high2⟩, ⟨⟨12935, 6⟩, 2070511792750823249369350909500430944380030822440305693914191552339073739427040551817165597518698378290017156404035859634617600, leaf35_low3, leaf35_high3⟩, ⟨⟨2544, 3⟩, 18591565011616610434664026231285001240630946881445794634867417007122452651294141104182824519129177176383763003641206629647360000, leaf35_low4, leaf35_high4⟩, ⟨⟨9246, 0⟩, 16001748361511979262945952848649319178457460596133747355093871287288954419232342429492638786271360167836358856630852741623936000, leaf35_low5, leaf35_high5⟩, ⟨⟨7136, 0⟩, 5725331920713035852606177390804339911084704954175094902885044458369329946361953139503457793635263344617114693938264357971824000, leaf35_low6, leaf35_high6⟩, ⟨⟨4803, 8⟩, 6726576181754885219981166930134041322572572260523100005219115193104641714017105983412168127271434562303208370478317191046720000, leaf35_low7, leaf35_high7⟩, ⟨⟨4801, 8⟩, 4449976595695919404113017851279010126327577901556740088234400665688471326365025687881742085383552682463072057214269524522048000, leaf35_low8, leaf35_high8⟩] }

def tree35 : ProofTree 45 := .leaf leaf35_data

theorem checked35 : CheckTree geSystem34 graph tree35 := by decide +kernel

def leaf36_low0 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf36_high0 : Dual 45 := { den := 191159, massCoeff := 191159, terms := 2, row := tab [8, 44], coeff := tab [191159, 1] }

def leaf36_low1 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf36_high1 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf36_low2 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf36_high2 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf36_low3 : Dual 45 := { den := 191159, massCoeff := 0, terms := 2, row := tab [8, 44], coeff := tab [191159, 1] }

def leaf36_high3 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf36_low4 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf36_high4 : Dual 45 := { den := 21751791451, massCoeff := 21751791451, terms := 3, row := tab [8, 42, 44], coeff := tab [21751791451, 191159, 113789] }

def leaf36_low5 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf36_high5 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf36_low6 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 32, 36], coeff := tab [1, 1, 1] }

def leaf36_high6 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 32, 37], coeff := tab [1, 1, 1] }

def leaf36_low7 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf36_high7 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf36_low8 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [25, 30, 32], coeff := tab [1, 1, 1] }

def leaf36_high8 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf36_low9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf36_high9 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf36_low10 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf36_high10 : Dual 45 := { den := 191159, massCoeff := 191159, terms := 2, row := tab [14, 44], coeff := tab [191159, 1] }

def leaf36_low11 : Dual 45 := { den := 191159, massCoeff := 0, terms := 2, row := tab [14, 44], coeff := tab [191159, 1] }

def leaf36_high11 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf36_low12 : Dual 45 := { den := 382318, massCoeff := 0, terms := 5, row := tab [14, 27, 33, 39, 44], coeff := tab [191159, 191159, 191159, 191159, 2] }

def leaf36_high12 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf36_low13 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf36_high13 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf36_low14 : Dual 45 := { den := 5, massCoeff := 4, terms := 8, row := tab [0, 1, 3, 8, 27, 28, 33, 36], coeff := tab [1, 1, 2, 7, 2, 2, 1, 1] }

def leaf36_high14 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf36_data : Leaf 45 := {
  den := 1080881219611776602320773122982157302769337978008503215
  productCount := 71
  products := tab [⟨1, 25, 147485349476112311928452474737556365752712420325616602⟩, ⟨1, 42, 233770003654569437490081852347392217418431356846913052⟩, ⟨1, 48, 22802498735431915334328467891023174472231998716319650⟩, ⟨4, 14, 52407894856756012664912312125468515106931113589767906⟩, ⟨4, 15, 1677953125889377588893466433463213838234034844649964⟩, ⟨7, 19, 8917741988697535535939319044510206378962800213489844⟩, ⟨7, 25, 108304133747376381832074196273064382699413618646558094⟩, ⟨10, 41, 241826058121655424110926410887501430099569033117205186⟩, ⟨12, 27, 21070284459474886965262362401686453449704845501333262⟩, ⟨12, 30, 318875700650305070928414557744304816166531492425201776⟩, ⟨12, 56, 567915799057810100250274246198061377043823585592⟩, ⟨13, 14, 74464810436571776570567979277732462536218861036674916⟩, ⟨13, 22, 59726987965491058601113808167594890235064637529011178⟩, ⟨14, 14, 107037487715521306121615493083523289312283882043761260⟩, ⟨14, 26, 53895876120682697634890428523571433736527209973531232⟩, ⟨14, 32, 14737822471080717969454171110137572301154223507663738⟩, ⟨14, 44, 13679473791128069850262046816262687549003843222264418⟩, ⟨14, 57, 526458341733884360076066910150621256163647950864⟩, ⟨15, 15, 191123936168155299710974271812701419289332914430008358⟩, ⟨15, 18, 21876536921912191232641447739185170066628088418861118⟩, ⟨15, 27, 127257982943675246020781706975791048954430660674181106⟩, ⟨15, 33, 99898773264689832858428216454475691546810017132563880⟩, ⟨15, 49, 378793471867270765772514904152913945437770981913539248⟩, ⟨15, 54, 41096285288756006322113698962378380816745790043341118⟩, ⟨16, 19, 40393120531270383516833821495442626554211739384519194⟩, ⟨16, 25, 21070284459474886965262362401686453449704845501333262⟩, ⟨16, 47, 12014774325485629148078490630025888552719374205248712⟩, ⟨17, 17, 277525469524645407717700145028246348942000463104213226⟩, ⟨17, 22, 59453956880584025741303688764777979734001059783045492⟩, ⟨17, 54, 59715956603065880068405280589198799658718633267705126⟩, ⟨19, 20, 19835217577806483113864798319677688330866092582681562⟩, ⟨19, 23, 39891770387684575487249009847917201904198544946329616⟩, ⟨19, 43, 32908340583244760381135413243578461635735847073329594⟩, ⟨19, 49, 6983429804439815106113596604338740268462697873000022⟩, ⟨20, 44, 69095947386205959372969701650004531100089642902323462⟩, ⟨22, 22, 302191768139557773055280735646263181707652566639662670⟩, ⟨22, 28, 406619852338106499239991627425058141215796097883949510⟩, ⟨22, 40, 19679932931414824956791118294968830833854925544484204⟩, ⟨22, 46, 345650351853524441025948393973884850328323230168378540⟩, ⟨22, 47, 107037487715521306121615493083523289312283882043761260⟩, ⟨22, 50, 191838863557945159726534279798032970927546289827396748⟩, ⟨22, 54, 302009038773661334250795075475989676188410048887348578⟩, ⟨22, 58, 2127128999095551343331946847519908250282728502890⟩, ⟨23, 25, 59726987965491058601113808167594890235064637529011178⟩, ⟨25, 41, 82648835687186716284694545887759328446356102769702638⟩, ⟨25, 43, 59726987965491058601113808167594890235064637529011178⟩, ⟨27, 51, 59726987965491058601113808167594890235064637529011178⟩, ⟨27, 58, 1685248389982551984993880343210065388766472693332⟩, ⟨28, 28, 312310430514967242421049613380208474234282690812409686⟩, ⟨28, 41, 9839966465707412478395559147484415416927462772242102⟩, ⟨28, 47, 9839966465707412478395559147484415416927462772242102⟩, ⟨28, 58, 1633773092111630854006610274066135909030088516954⟩, ⟨30, 46, 22820615241768748547027014013854624149103988717845042⟩, ⟨33, 46, 50156005048872666360075119880677983649338005152686110⟩, ⟨34, 46, 10186243245577383571943506398304448058294252552146192⟩, ⟨36, 48, 73957944611773379274628903841008992598032664467832312⟩, ⟨38, 48, 14230956646282320673515095673414102362968026938821134⟩, ⟨41, 47, 107037487715521306121615493083523289312283882043761260⟩, ⟨41, 54, 98310528978298406828662712280027321969495933789597710⟩, ⟨42, 48, 21070284459474886965262362401686453449704845501333262⟩, ⟨42, 53, 51360728831947773888427537980236098670066021032078050⟩, ⟨43, 48, 40393120531270383516833821495442626554211739384519194⟩, ⟨44, 58, 434768884208616091398403800056661900587561583396⟩, ⟨46, 47, 54429902464693602993352343140921437320928376647993754⟩, ⟨46, 55, 50156005048872666360075119880677983649338005152686110⟩, ⟨48, 53, 21892932672830728221705416536532928192207811344416784⟩, ⟨48, 57, 46087561348850277219207434477133854174443448558⟩, ⟨50, 58, 771532334214514157996497547787738823454362181878⟩, ⟨54, 54, 19835217577806483113864798319677688330866092582681562⟩, ⟨54, 56, 1332673198582163183797296081619963665066555371338⟩, ⟨54, 58, 771532334214514157996497547787738823454362181878⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨11576, 2⟩, 10695492864486168808229954393888626741885372544428290, leaf36_low0, leaf36_high0⟩, ⟨⟨13959, 6⟩, 125678894979222377804013577708509889731291874263931070, leaf36_low1, leaf36_high1⟩, ⟨⟨3384, 6⟩, 73718061964002139452401789184081980577334311779466740, leaf36_low2, leaf36_high2⟩, ⟨⟨4803, 2⟩, 102681172152284071881192488820886933998615801849178882, leaf36_low3, leaf36_high3⟩, ⟨⟨3384, 2⟩, 133281187137086295693705060514706739757991566141228342, leaf36_low4, leaf36_high4⟩, ⟨⟨13831, 3⟩, 124605496047714017127778706464777513794312669468551053, leaf36_low5, leaf36_high5⟩, ⟨⟨12935, 6⟩, 17286520024443600541659484714907630316010158045172650, leaf36_low6, leaf36_high6⟩, ⟨⟨2544, 3⟩, 44571825321385721704739260008487752597207021367637618, leaf36_low7, leaf36_high7⟩, ⟨⟨2512, 3⟩, 9361000483659146617467145495296152074272903641111286, leaf36_low8, leaf36_high8⟩, ⟨⟨11326, 8⟩, 49031495101004889792883853773706263493179264984582888, leaf36_low9, leaf36_high9⟩, ⟨⟨7136, 0⟩, 250284391026936394931792284173287403525604543732482123, leaf36_low10, leaf36_high10⟩, ⟨⟨9246, 0⟩, 55148013992098136192336939451359864450161085326213058, leaf36_low11, leaf36_high11⟩, ⟨⟨9278, 0⟩, 34547973693102979686484850825002265550044821451161731, leaf36_low12, leaf36_high12⟩, ⟨⟨4801, 8⟩, 23984774112866338249493997888871881412538392825582967, leaf36_low13, leaf36_high13⟩, ⟨⟨4833, 8⟩, 26004920711484323836593729564386404748888190587774517, leaf36_low14, leaf36_high14⟩] }

def tree36 : ProofTree 45 := .leaf leaf36_data

theorem checked36 : CheckTree leSystem34 graph tree36 := by decide +kernel

def tree34 : ProofTree 44 := .split normal34 beta34 tree35 tree36

theorem checked34 : CheckTree geSystem33 graph tree34 := ⟨checked35, checked36⟩

def leaf37_low0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf37_high0 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf37_low1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf37_high1 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf37_low2 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf37_high2 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf37_low3 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf37_high3 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf37_low4 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf37_high4 : Dual 44 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 32, 39], coeff := tab [1, 1, 1] }

def leaf37_low5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf37_high5 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf37_low6 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf37_high6 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf37_low7 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf37_high7 : Dual 44 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 30, 32], coeff := tab [1, 1, 1] }

def leaf37_low8 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf37_high8 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf37_low9 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf37_high9 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf37_low10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf37_high10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf37_data : Leaf 44 := {
  den := 120175491751100096647611944864693258440426973143872
  productCount := 72
  products := tab [⟨1, 57, 16523832457568455547230668794548251065705568⟩, ⟨5, 23, 1735093308571017088557281467128611507991292853505⟩, ⟨5, 37, 582235149098196637799382211880596617732424613704⟩, ⟨7, 48, 19457361319838512890202549110391441055011996096800⟩, ⟨10, 17, 2206571312938888034889936073810653242550456059616⟩, ⟨10, 54, 4413142625877776069779872147621306485100912119232⟩, ⟨10, 57, 49798238674806845731808194940851458065800608⟩, ⟨12, 15, 2206571312938888034889936073810653242550456059616⟩, ⟨12, 41, 4413142625877776069779872147621306485100912119232⟩, ⟨12, 45, 28108498873217645994931501629683247967971905118144⟩, ⟨12, 56, 86872819000929646220586742698919190423377933⟩, ⟨13, 19, 11134572421923563544441255502532863598713263581487⟩, ⟨13, 22, 2206571312938888034889936073810653242550456059616⟩, ⟨14, 23, 2206571312938888034889936073810653242550456059616⟩, ⟨14, 26, 4413142625877776069779872147621306485100912119232⟩, ⟨15, 15, 69339087384188706539106106292418938443716629896704⟩, ⟨15, 17, 37767083202968942990821962693511414425018634287840⟩, ⟨15, 22, 62295549893833849185390992502557300357314494525120⟩, ⟨15, 27, 71209731340537387456140388220133804492396616208352⟩, ⟨15, 45, 12159531696125729811055538046388544721971418538080⟩, ⟨15, 57, 7552931495621123227260424490163033680058336⟩, ⟨16, 25, 2206571312938888034889936073810653242550456059616⟩, ⟨16, 46, 49079284588074102450439494666153010282251558972480⟩, ⟨16, 53, 23112227595979374549469505001241243407351861818400⟩, ⟨17, 17, 28265171648312792355444838689678752697782928551808⟩, ⟨17, 21, 3671663182955905268011271031222606793995391929888⟩, ⟨17, 45, 4347492943931246873013746857641191016944448459552⟩, ⟨17, 56, 171276482518619943383528681956018901953228560⟩, ⟨19, 51, 10561378560326569228117025762371224478193117091969⟩, ⟨20, 25, 4413142625877776069779872147621306485100912119232⟩, ⟨20, 44, 23018267358064092466747092536415492965834126619095⟩, ⟨20, 46, 5181859317808451757092531885033119229498127519095⟩, ⟨21, 44, 8483267056577707554098663209730478411341573735904⟩, ⟨22, 22, 27054168453578957738570304888579521927061259836576⟩, ⟨22, 41, 5091258310773895044257074990192243090490121499104⟩, ⟨22, 45, 12159531696125729811055538046388544721971418538080⟩, ⟨22, 46, 81573037617314832080106336143786442884609658424224⟩, ⟨22, 47, 5091258310773895044257074990192243090490121499104⟩, ⟨22, 50, 38510848569811591162065290826062466498564307327392⟩, ⟨22, 54, 37970930736729345873783970327531733295555229597728⟩, ⟨23, 25, 4413142625877776069779872147621306485100912119232⟩, ⟨25, 41, 6619713938816664104669808221431959727651368178848⟩, ⟨25, 43, 4413142625877776069779872147621306485100912119232⟩, ⟨25, 44, 2206571312938888034889936073810653242550456059616⟩, ⟨25, 56, 58175341542826319808327766492648320379398432⟩, ⟨26, 46, 12747103982037652796624207583171641300788892281119⟩, ⟨26, 53, 14482197290608669885181489050300252808780185134624⟩, ⟨27, 27, 17250790006899624855312613036580787812461540037184⟩, ⟨27, 38, 2206571312938888034889936073810653242550456059616⟩, ⟨27, 39, 17250790006899624855312613036580787812461540037184⟩, ⟨27, 44, 11647608491564807321635484937796439732425178868480⟩, ⟨27, 45, 17250790006899624855312613036580787812461540037184⟩, ⟨27, 46, 19978804229639485504166414892966872930590182043008⟩, ⟨27, 54, 2206571312938888034889936073810653242550456059616⟩, ⟨28, 28, 13626301582608976109750012579382995159191719983520⟩, ⟨28, 41, 5091258310773895044257074990192243090490121499104⟩, ⟨28, 46, 19210160025068224632376078775666530173363334664256⟩, ⟨28, 47, 5091258310773895044257074990192243090490121499104⟩, ⟨30, 46, 15405678431768158672852963902540542396706580062111⟩, ⟨36, 48, 2206571312938888034889936073810653242550456059616⟩, ⟨41, 50, 31891134630994927057395482604630506770912939148544⟩, ⟨42, 53, 14118901714294329588119003785474287082873213165152⟩, ⟨44, 44, 3430084694775219534188389106600248469673631926096⟩, ⟨44, 45, 7975945308608902053624213906573832938429786938592⟩, ⟨44, 48, 30068196790849982852890873374373558748629338885600⟩, ⟨44, 56, 38342839546401857698283413371163004207896216⟩, ⟨44, 57, 1979698974800434356321268430609419560646035⟩, ⟨46, 47, 4271106009844595128411708400007678797993316480624⟩, ⟨46, 50, 24456121979072304814324368872814333463987367278848⟩, ⟨47, 51, 10195183648744794284837201339726418694006558475088⟩, ⟨54, 54, 4413142625877776069779872147621306485100912119232⟩, ⟨54, 56, 183589633154983101590929597447168738593134435⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨13959, 6⟩, 24472020217028835299238397625836361837193547899768, leaf37_low0, leaf37_high0⟩, ⟨⟨13959, 3⟩, 651258140170728562799364026174304593698931436600, leaf37_low1, leaf37_high1⟩, ⟨⟨11576, 2⟩, 17048852971966907546142709339220580006731697604080, leaf37_low2, leaf37_high2⟩, ⟨⟨3384, 6⟩, 2206571312938888034889936073810653242550456059616, leaf37_low3, leaf37_high3⟩, ⟨⟨4803, 8⟩, 6813150791304488054875006289691497579595859991760, leaf37_low4, leaf37_high4⟩, ⟨⟨13831, 3⟩, 9237461640636337158727357977650663715445891728, leaf37_low5, leaf37_high5⟩, ⟨⟨2360, 6⟩, 9546265334894789407515291494198802790965835611984, leaf37_low6, leaf37_high6⟩, ⟨⟨2544, 3⟩, 16329919675454647875453628060672378927726474443792, leaf37_low7, leaf37_high7⟩, ⟨⟨4801, 8⟩, 19606850074852343774812921467484033324516339187328, leaf37_low8, leaf37_high8⟩, ⟨⟨7136, 0⟩, 3309856969408332052334904110715979863825684089424, leaf37_low9, leaf37_high9⟩, ⟨⟨9246, 0⟩, 20181508801439499702391059018911015609906700927792, leaf37_low10, leaf37_high10⟩] }

def tree37 : ProofTree 44 := .leaf leaf37_data

theorem checked37 : CheckTree leSystem33 graph tree37 := by decide +kernel

def tree33 : ProofTree 43 := .split normal33 beta33 tree34 tree37

theorem checked33 : CheckTree leSystem25 graph tree33 := ⟨checked34, checked37⟩

def tree25 : ProofTree 42 := .split normal25 beta25 tree26 tree33

theorem checked25 : CheckTree leSystem23 graph tree25 := ⟨checked26, checked33⟩

def tree23 : ProofTree 41 := .split normal23 beta23 tree24 tree25

theorem checked23 : CheckTree leSystem19 graph tree23 := ⟨checked24, checked25⟩

def tree19 : ProofTree 40 := .split normal19 beta19 tree20 tree23

theorem checked19 : CheckTree leSystem17 graph tree19 := ⟨checked20, checked23⟩

def tree17 : ProofTree 39 := .split normal17 beta17 tree18 tree19

theorem checked17 : CheckTree leSystem15 graph tree17 := ⟨checked18, checked19⟩

def tree15 : ProofTree 38 := .split normal15 beta15 tree16 tree17

theorem checked15 : CheckTree leSystem9 graph tree15 := ⟨checked16, checked17⟩

def tree9 : ProofTree 37 := .split normal9 beta9 tree10 tree15

theorem checked9 : CheckTree leSystem5 graph tree9 := ⟨checked10, checked15⟩

def tree5 : ProofTree 36 := .split normal5 beta5 tree6 tree9

theorem checked5 : CheckTree geSystem4 graph tree5 := ⟨checked6, checked9⟩

def normal38 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]

def beta38 : ℤ := 20

def geSystem38 : LinearSystem 37 := leSystem4.append normal38 beta38

def leSystem38 : LinearSystem 37 := leSystem4.append (fun i => -normal38 i) (-beta38)

def normal39 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1]

def beta39 : ℤ := 20

def geSystem39 : LinearSystem 38 := geSystem38.append normal39 beta39

def leSystem39 : LinearSystem 38 := geSystem38.append (fun i => -normal39 i) (-beta39)

def normal40 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1]

def beta40 : ℤ := 20

def geSystem40 : LinearSystem 39 := geSystem39.append normal40 beta40

def leSystem40 : LinearSystem 39 := geSystem39.append (fun i => -normal40 i) (-beta40)

def normal41 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1]

def beta41 : ℤ := 20

def geSystem41 : LinearSystem 40 := geSystem40.append normal41 beta41

def leSystem41 : LinearSystem 40 := geSystem40.append (fun i => -normal41 i) (-beta41)

def leaf42_low0 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf42_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf42_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf42_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf42_low2 : Dual 40 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 1, 3, 8, 27, 28, 30, 37], coeff := tab [1, 3, 1, 1, 1, 1, 2, 2] }

def leaf42_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf42_low3 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf42_high3 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf42_low4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf42_high4 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf42_low5 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf42_high5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf42_low6 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf42_high6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf42_low7 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf42_high7 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf42_low8 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf42_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf42_low9 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf42_high9 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf42_low10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf42_high10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf42_low11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf42_high11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf42_data : Leaf 40 := {
  den := 8447053
  productCount := 85
  products := tab [⟨0, 27, 257368⟩, ⟨0, 28, 232826⟩, ⟨1, 16, 206000⟩, ⟨1, 25, 1016926⟩, ⟨1, 42, 628622⟩, ⟨1, 51, 1239792⟩, ⟨2, 17, 250000⟩, ⟨4, 44, 730496⟩, ⟨4, 49, 393128⟩, ⟨4, 51, 152472⟩, ⟨5, 27, 1403172⟩, ⟨7, 44, 873758⟩, ⟨10, 25, 723520⟩, ⟨10, 28, 222866⟩, ⟨10, 33, 352544⟩, ⟨10, 53, 1184784⟩, ⟨12, 27, 695816⟩, ⟨12, 41, 195794⟩, ⟨12, 45, 1105956⟩, ⟨13, 22, 80152⟩, ⟨14, 14, 242052⟩, ⟨14, 17, 199910⟩, ⟨14, 19, 113314⟩, ⟨14, 22, 569806⟩, ⟨14, 23, 80152⟩, ⟨14, 42, 995180⟩, ⟨14, 44, 2217744⟩, ⟨14, 48, 402488⟩, ⟨14, 50, 348082⟩, ⟨14, 51, 918836⟩, ⟨15, 15, 3463224⟩, ⟨15, 22, 1072658⟩, ⟨15, 27, 4507946⟩, ⟨15, 33, 644540⟩, ⟨15, 48, 419870⟩, ⟨15, 51, 997084⟩, ⟨16, 25, 831576⟩, ⟨16, 28, 795616⟩, ⟨17, 17, 1617612⟩, ⟨17, 19, 389514⟩, ⟨17, 36, 934784⟩, ⟨17, 47, 600686⟩, ⟨17, 49, 358872⟩, ⟨19, 20, 1264936⟩, ⟨20, 25, 80152⟩, ⟨20, 27, 80152⟩, ⟨20, 46, 80152⟩, ⟨21, 22, 405756⟩, ⟨22, 22, 1784122⟩, ⟨22, 33, 616928⟩, ⟨22, 49, 1480180⟩, ⟨22, 51, 1006442⟩, ⟨22, 53, 937984⟩, ⟨25, 26, 93758⟩, ⟨25, 41, 254062⟩, ⟨25, 42, 795270⟩, ⟨25, 43, 93758⟩, ⟨25, 44, 831576⟩, ⟨25, 52, 2133328⟩, ⟨27, 27, 1115516⟩, ⟨27, 33, 135760⟩, ⟨27, 39, 1115516⟩, ⟨27, 41, 266728⟩, ⟨27, 45, 843996⟩, ⟨28, 28, 172930⟩, ⟨28, 33, 405756⟩, ⟨28, 40, 205414⟩, ⟨28, 47, 405756⟩, ⟨28, 49, 148926⟩, ⟨30, 53, 432828⟩, ⟨36, 48, 80152⟩, ⟨37, 44, 102814⟩, ⟨41, 44, 956052⟩, ⟨41, 47, 355366⟩, ⟨41, 49, 318396⟩, ⟨42, 44, 234074⟩, ⟨42, 48, 1731180⟩, ⟨42, 49, 358872⟩, ⟨44, 47, 22662⟩, ⟨44, 49, 244440⟩, ⟨45, 53, 489656⟩, ⟨47, 51, 318396⟩, ⟨48, 51, 578024⟩, ⟨49, 49, 678044⟩, ⟨49, 51, 244440⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨6624, 9⟩, 792098, leaf42_low0, leaf42_high0⟩, ⟨⟨2360, 6⟩, 1233070, leaf42_low1, leaf42_high1⟩, ⟨⟨3384, 6⟩, 982280, leaf42_low2, leaf42_high2⟩, ⟨⟨6849, 8⟩, 97292, leaf42_low3, leaf42_high3⟩, ⟨⟨4801, 8⟩, 1614575, leaf42_low4, leaf42_high4⟩, ⟨⟨4803, 2⟩, 1237117, leaf42_low5, leaf42_high5⟩, ⟨⟨11576, 2⟩, 672544, leaf42_low6, leaf42_high6⟩, ⟨⟨13831, 3⟩, 808806, leaf42_low7, leaf42_high7⟩, ⟨⟨4803, 8⟩, 86465, leaf42_low8, leaf42_high8⟩, ⟨⟨9247, 9⟩, 461176, leaf42_low9, leaf42_high9⟩, ⟨⟨9247, 5⟩, 339022, leaf42_low10, leaf42_high10⟩, ⟨⟨9247, 12⟩, 122608, leaf42_low11, leaf42_high11⟩] }

def tree42 : ProofTree 40 := .leaf leaf42_data

theorem checked42 : CheckTree geSystem41 graph tree42 := by decide +kernel

def leaf43_low0 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf43_high0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf43_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf43_high1 : Dual 40 := { den := 3, massCoeff := 3, terms := 6, row := tab [11, 28, 29, 30, 37, 39], coeff := tab [1, 2, 1, 1, 1, 1] }

def leaf43_low2 : Dual 40 := { den := 2, massCoeff := 2, terms := 6, row := tab [1, 3, 8, 28, 29, 39], coeff := tab [1, 3, 1, 1, 1, 2] }

def leaf43_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf43_low3 : Dual 40 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 1, 3, 8, 27, 28, 30, 37], coeff := tab [1, 3, 1, 1, 1, 1, 2, 2] }

def leaf43_high3 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf43_low4 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf43_high4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf43_low5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf43_high5 : Dual 40 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 1, 3, 19, 28, 30, 37, 39], coeff := tab [1, 3, 2, 1, 1, 2, 2, 1] }

def leaf43_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf43_high6 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf43_low7 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf43_high7 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 30, 33], coeff := tab [1, 1, 1] }

def leaf43_low8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf43_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf43_low9 : Dual 40 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 2, 3, 19, 28, 30, 37, 39], coeff := tab [1, 3, 2, 1, 1, 2, 2, 1] }

def leaf43_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf43_low10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf43_high10 : Dual 40 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 2, 3, 19, 28, 30, 37, 39], coeff := tab [1, 3, 2, 1, 1, 2, 2, 1] }

def leaf43_low11 : Dual 40 := { den := 3, massCoeff := 0, terms := 6, row := tab [11, 28, 29, 30, 37, 39], coeff := tab [1, 2, 1, 1, 1, 1] }

def leaf43_high11 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf43_low12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf43_high12 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf43_low13 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf43_high13 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf43_data : Leaf 40 := {
  den := 870546
  productCount := 71
  products := tab [⟨1, 14, 28738⟩, ⟨1, 25, 167278⟩, ⟨1, 42, 109802⟩, ⟨1, 48, 41674⟩, ⟨1, 51, 24244⟩, ⟨1, 53, 85558⟩, ⟨2, 44, 39826⟩, ⟨4, 14, 26406⟩, ⟨4, 22, 50526⟩, ⟨4, 44, 177686⟩, ⟨7, 25, 51002⟩, ⟨9, 25, 5650⟩, ⟨10, 17, 23010⟩, ⟨10, 33, 133552⟩, ⟨10, 43, 6190⟩, ⟨11, 17, 242574⟩, ⟨11, 20, 161652⟩, ⟨12, 30, 38656⟩, ⟨12, 33, 41218⟩, ⟨12, 53, 35568⟩, ⟨13, 14, 28396⟩, ⟨13, 27, 54952⟩, ⟨13, 48, 56426⟩, ⟨13, 53, 91270⟩, ⟨14, 14, 97392⟩, ⟨14, 23, 74224⟩, ⟨14, 34, 34396⟩, ⟨14, 36, 47668⟩, ⟨14, 41, 43726⟩, ⟨14, 51, 36318⟩, ⟨15, 15, 18600⟩, ⟨15, 21, 57476⟩, ⟨15, 27, 159004⟩, ⟨15, 41, 32420⟩, ⟨15, 43, 159782⟩, ⟨15, 44, 69322⟩, ⟨15, 48, 181292⟩, ⟨16, 47, 162610⟩, ⟨17, 17, 192092⟩, ⟨17, 22, 77898⟩, ⟨17, 43, 85558⟩, ⟨19, 20, 54952⟩, ⟨19, 28, 167278⟩, ⟨19, 47, 66128⟩, ⟨20, 25, 54952⟩, ⟨20, 43, 231668⟩, ⟨20, 47, 15126⟩, ⟨20, 53, 140460⟩, ⟨21, 44, 85778⟩, ⟨22, 33, 85558⟩, ⟨22, 38, 54952⟩, ⟨22, 44, 82694⟩, ⟨22, 45, 224754⟩, ⟨22, 47, 148676⟩, ⟨22, 51, 171116⟩, ⟨24, 44, 41742⟩, ⟨25, 37, 59540⟩, ⟨25, 41, 201062⟩, ⟨25, 52, 169988⟩, ⟨27, 27, 139076⟩, ⟨27, 45, 224754⟩, ⟨27, 52, 2872⟩, ⟨28, 33, 196016⟩, ⟨28, 51, 114296⟩, ⟨28, 53, 110458⟩, ⟨36, 48, 111378⟩, ⟨38, 43, 62⟩, ⟨41, 47, 51002⟩, ⟨43, 47, 26678⟩, ⟨44, 47, 172312⟩, ⟨47, 53, 26616⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨11576, 2⟩, 143341, leaf43_low0, leaf43_high0⟩, ⟨⟨2544, 3⟩, 89761, leaf43_low1, leaf43_high1⟩, ⟨⟨6624, 9⟩, 117392, leaf43_low2, leaf43_high2⟩, ⟨⟨3384, 6⟩, 68892, leaf43_low3, leaf43_high3⟩, ⟨⟨4803, 2⟩, 76447, leaf43_low4, leaf43_high4⟩, ⟨⟨12935, 6⟩, 49273, leaf43_low5, leaf43_high5⟩, ⟨⟨2416, 3⟩, 3520, leaf43_low6, leaf43_high6⟩, ⟨⟨6849, 8⟩, 37081, leaf43_low7, leaf43_high7⟩, ⟨⟨2544, 9⟩, 69538, leaf43_low8, leaf43_high8⟩, ⟨⟨3440, 3⟩, 7329, leaf43_low9, leaf43_high9⟩, ⟨⟨12935, 3⟩, 27189, leaf43_low10, leaf43_high10⟩, ⟨⟨13831, 3⟩, 58731, leaf43_low11, leaf43_high11⟩, ⟨⟨4801, 8⟩, 31021, leaf43_low12, leaf43_high12⟩, ⟨⟨9247, 9⟩, 91031, leaf43_low13, leaf43_high13⟩] }

def tree43 : ProofTree 40 := .leaf leaf43_data

theorem checked43 : CheckTree leSystem41 graph tree43 := by decide +kernel

def tree41 : ProofTree 39 := .split normal41 beta41 tree42 tree43

theorem checked41 : CheckTree geSystem40 graph tree41 := ⟨checked42, checked43⟩

def leaf44_low0 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf44_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf44_low1 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf44_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf44_low2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf44_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf44_low3 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf44_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf44_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf44_high4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf44_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf44_high5 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf44_low6 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf44_high6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf44_data : Leaf 39 := {
  den := 620
  productCount := 60
  products := tab [⟨1, 42, 16⟩, ⟨3, 52, 12⟩, ⟨5, 22, 200⟩, ⟨5, 41, 128⟩, ⟨9, 52, 185⟩, ⟨10, 20, 16⟩, ⟨10, 22, 16⟩, ⟨10, 25, 88⟩, ⟨10, 33, 184⟩, ⟨10, 44, 48⟩, ⟨10, 51, 88⟩, ⟨11, 52, 45⟩, ⟨12, 34, 80⟩, ⟨12, 49, 40⟩, ⟨13, 52, 49⟩, ⟨15, 15, 100⟩, ⟨15, 17, 112⟩, ⟨15, 36, 16⟩, ⟨15, 50, 144⟩, ⟨17, 17, 12⟩, ⟨17, 42, 256⟩, ⟨17, 50, 128⟩, ⟨19, 22, 56⟩, ⟨20, 20, 16⟩, ⟨20, 35, 184⟩, ⟨20, 44, 200⟩, ⟨20, 46, 200⟩, ⟨20, 52, 124⟩, ⟨22, 22, 512⟩, ⟨22, 35, 128⟩, ⟨22, 41, 592⟩, ⟨22, 51, 24⟩, ⟨25, 34, 200⟩, ⟨25, 36, 16⟩, ⟨25, 42, 56⟩, ⟨25, 44, 40⟩, ⟨27, 52, 12⟩, ⟨28, 51, 16⟩, ⟨31, 52, 57⟩, ⟨33, 41, 128⟩, ⟨33, 43, 56⟩, ⟨33, 49, 16⟩, ⟨34, 36, 84⟩, ⟨34, 49, 56⟩, ⟨34, 51, 24⟩, ⟨35, 44, 168⟩, ⟨35, 51, 128⟩, ⟨35, 52, 256⟩, ⟨36, 41, 100⟩, ⟨37, 44, 104⟩, ⟨37, 51, 144⟩, ⟨37, 52, 180⟩, ⟨41, 41, 140⟩, ⟨41, 49, 72⟩, ⟨42, 42, 44⟩, ⟨43, 44, 16⟩, ⟨43, 52, 72⟩, ⟨44, 49, 32⟩, ⟨46, 52, 8⟩, ⟨49, 51, 16⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 7
  halves := tab [⟨⟨6624, 9⟩, 248, leaf44_low0, leaf44_high0⟩, ⟨⟨7104, 5⟩, 20, leaf44_low1, leaf44_high1⟩, ⟨⟨13959, 6⟩, 100, leaf44_low2, leaf44_high2⟩, ⟨⟨4803, 2⟩, 108, leaf44_low3, leaf44_high3⟩, ⟨⟨4743, 6⟩, 8, leaf44_low4, leaf44_high4⟩, ⟨⟨4801, 8⟩, 36, leaf44_low5, leaf44_high5⟩, ⟨⟨11576, 2⟩, 100, leaf44_low6, leaf44_high6⟩] }

def tree44 : ProofTree 39 := .leaf leaf44_data

theorem checked44 : CheckTree leSystem40 graph tree44 := by decide +kernel

def tree40 : ProofTree 38 := .split normal40 beta40 tree41 tree44

theorem checked40 : CheckTree geSystem39 graph tree40 := ⟨checked41, checked44⟩

def normal45 : IVec := tab [1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta45 : ℤ := 20

def geSystem45 : LinearSystem 39 := leSystem39.append normal45 beta45

def leSystem45 : LinearSystem 39 := leSystem39.append (fun i => -normal45 i) (-beta45)

def leaf46_low0 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf46_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf46_low1 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 30, 32], coeff := tab [1, 1, 1] }

def leaf46_high1 : Dual 39 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 2, 3, 8, 27, 35, 37, 38], coeff := tab [1, 1, 3, 1, 1, 2, 1, 2] }

def leaf46_low2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf46_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf46_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf46_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf46_low4 : Dual 39 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 2, 3, 8, 27, 35, 37, 38], coeff := tab [1, 1, 3, 1, 1, 2, 1, 2] }

def leaf46_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf46_low5 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf46_high5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf46_low6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf46_high6 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf46_low7 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf46_high7 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf46_low8 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf46_high8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf46_low9 : Dual 39 := { den := 5, massCoeff := 4, terms := 8, row := tab [0, 2, 3, 8, 27, 28, 34, 37], coeff := tab [2, 1, 1, 7, 2, 1, 1, 2] }

def leaf46_high9 : Dual 39 := { den := 1, massCoeff := 1, terms := 5, row := tab [27, 30, 34, 35, 38], coeff := tab [1, 1, 1, 1, 1] }

def leaf46_data : Leaf 39 := {
  den := 150379521
  productCount := 86
  products := tab [⟨1, 42, 15390564⟩, ⟨1, 49, 2622214⟩, ⟨2, 14, 1932148⟩, ⟨2, 48, 18741720⟩, ⟨4, 19, 4995148⟩, ⟨4, 20, 14687384⟩, ⟨4, 44, 4242122⟩, ⟨5, 20, 19110212⟩, ⟨10, 33, 27245532⟩, ⟨10, 52, 13890820⟩, ⟨12, 17, 1169604⟩, ⟨12, 22, 51912718⟩, ⟨12, 27, 14687384⟩, ⟨12, 36, 15799100⟩, ⟨12, 51, 1902464⟩, ⟨13, 22, 16126052⟩, ⟨13, 27, 16126052⟩, ⟨13, 47, 16898798⟩, ⟨14, 23, 18058200⟩, ⟨14, 42, 12203010⟩, ⟨14, 43, 8902380⟩, ⟨14, 44, 6950510⟩, ⟨14, 45, 6192344⟩, ⟨15, 15, 34512762⟩, ⟨15, 27, 10343642⟩, ⟨15, 33, 4404504⟩, ⟨15, 41, 2519734⟩, ⟨15, 44, 38273150⟩, ⟨15, 48, 51056668⟩, ⟨16, 22, 13506006⟩, ⟨16, 25, 2092408⟩, ⟨17, 17, 41402606⟩, ⟨17, 22, 594108⟩, ⟨17, 25, 10520764⟩, ⟨17, 36, 12965554⟩, ⟨17, 47, 15522086⟩, ⟨17, 49, 523828⟩, ⟨17, 51, 11852216⟩, ⟨19, 19, 3512880⟩, ⟨19, 20, 29091606⟩, ⟨19, 43, 2726080⟩, ⟨20, 25, 12613172⟩, ⟨21, 44, 17883300⟩, ⟨21, 52, 6953568⟩, ⟨22, 22, 35759114⟩, ⟨22, 27, 18315054⟩, ⟨22, 41, 15033660⟩, ⟨22, 45, 16248984⟩, ⟨22, 46, 11604852⟩, ⟨22, 47, 1917078⟩, ⟨22, 49, 3726356⟩, ⟨22, 51, 2032402⟩, ⟨22, 52, 2189910⟩, ⟨23, 25, 3512880⟩, ⟨25, 34, 33056156⟩, ⟨25, 42, 24655922⟩, ⟨25, 48, 10273446⟩, ⟨25, 52, 6238960⟩, ⟨26, 44, 9259686⟩, ⟨26, 48, 2392498⟩, ⟨27, 27, 18185472⟩, ⟨27, 41, 16629462⟩, ⟨27, 45, 16248984⟩, ⟨27, 49, 4158660⟩, ⟨27, 51, 2032402⟩, ⟨28, 33, 8124492⟩, ⟨28, 47, 16248984⟩, ⟨28, 49, 20892842⟩, ⟨28, 52, 22344132⟩, ⟨33, 49, 11634314⟩, ⟨33, 51, 10463390⟩, ⟨33, 52, 11634314⟩, ⟨34, 49, 3214870⟩, ⟨36, 48, 574644⟩, ⟨38, 46, 2417566⟩, ⟨38, 49, 11497072⟩, ⟨38, 52, 11497072⟩, ⟨41, 47, 3512880⟩, ⟨42, 47, 1767406⟩, ⟨42, 49, 523828⟩, ⟨43, 51, 23788772⟩, ⟨44, 48, 18033400⟩, ⟨45, 51, 8124492⟩, ⟨46, 46, 2567666⟩, ⟨46, 52, 16153070⟩, ⟨48, 52, 18185472⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨6624, 9⟩, 22799068, leaf46_low0, leaf46_high0⟩, ⟨⟨13831, 3⟩, 1188192, leaf46_low1, leaf46_high1⟩, ⟨⟨13959, 6⟩, 17256381, leaf46_low2, leaf46_high2⟩, ⟨⟨9247, 9⟩, 25190634, leaf46_low3, leaf46_high3⟩, ⟨⟨2544, 3⟩, 20097913, leaf46_low4, leaf46_high4⟩, ⟨⟨11576, 2⟩, 31058228, leaf46_low5, leaf46_high5⟩, ⟨⟨4801, 8⟩, 10433486, leaf46_low6, leaf46_high6⟩, ⟨⟨3384, 6⟩, 7272660, leaf46_low7, leaf46_high7⟩, ⟨⟨4803, 2⟩, 6903778, leaf46_low8, leaf46_high8⟩, ⟨⟨4833, 8⟩, 8179181, leaf46_low9, leaf46_high9⟩] }

def tree46 : ProofTree 39 := .leaf leaf46_data

theorem checked46 : CheckTree geSystem45 graph tree46 := by decide +kernel

def normal47 : IVec := tab [1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta47 : ℤ := 20

def geSystem47 : LinearSystem 40 := leSystem45.append normal47 beta47

def leSystem47 : LinearSystem 40 := leSystem45.append (fun i => -normal47 i) (-beta47)

def leaf48_low0 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf48_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf48_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf48_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf48_low2 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf48_high2 : Dual 40 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 2, 8, 27, 35, 37, 38, 39], coeff := tab [1, 1, 4, 1, 2, 1, 1, 3] }

def leaf48_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf48_high3 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 35, 39], coeff := tab [1, 1, 1] }

def leaf48_low4 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf48_high4 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [29, 35, 37], coeff := tab [1, 1, 1] }

def leaf48_low5 : Dual 40 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 2, 8, 27, 35, 37, 38, 39], coeff := tab [1, 1, 4, 1, 2, 1, 1, 3] }

def leaf48_high5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf48_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf48_high6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf48_low7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf48_high7 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf48_low8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf48_high8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf48_low9 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf48_high9 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf48_data : Leaf 40 := {
  den := 740475125
  productCount := 88
  products := tab [⟨0, 53, 70528180⟩, ⟨1, 19, 44908398⟩, ⟨1, 42, 1272026⟩, ⟨1, 49, 36369138⟩, ⟨2, 52, 38618208⟩, ⟨4, 14, 23055942⟩, ⟨4, 36, 70573602⟩, ⟨4, 42, 13939386⟩, ⟨5, 33, 3398090⟩, ⟨5, 38, 44020020⟩, ⟨8, 52, 23055942⟩, ⟨9, 48, 19890268⟩, ⟨9, 53, 65642824⟩, ⟨10, 33, 20624176⟩, ⟨11, 22, 623198⟩, ⟨12, 17, 16604406⟩, ⟨12, 22, 269447170⟩, ⟨12, 27, 88585668⟩, ⟨12, 30, 46134736⟩, ⟨12, 36, 125985898⟩, ⟨12, 46, 16289382⟩, ⟨13, 14, 60399152⟩, ⟨13, 22, 106026136⟩, ⟨13, 27, 106026136⟩, ⟨13, 46, 77695814⟩, ⟨14, 14, 41064090⟩, ⟨14, 23, 73247636⟩, ⟨14, 36, 27620652⟩, ⟨15, 15, 78378496⟩, ⟨15, 41, 134327566⟩, ⟨15, 42, 51076874⟩, ⟨15, 43, 156887924⟩, ⟨15, 44, 146280802⟩, ⟨15, 48, 193206028⟩, ⟨15, 51, 7434910⟩, ⟨15, 53, 20734426⟩, ⟨16, 25, 65529726⟩, ⟨17, 17, 230276204⟩, ⟨17, 22, 50462758⟩, ⟨17, 25, 16738866⟩, ⟨17, 36, 1693968⟩, ⟨17, 44, 31545598⟩, ⟨17, 47, 85170098⟩, ⟨17, 51, 72134708⟩, ⟨18, 49, 25506100⟩, ⟨18, 53, 20734426⟩, ⟨19, 20, 107720104⟩, ⟨20, 25, 106026136⟩, ⟨20, 51, 21820874⟩, ⟨22, 22, 119617724⟩, ⟨22, 27, 10908574⟩, ⟨22, 28, 48339991⟩, ⟨22, 33, 66266022⟩, ⟨22, 39, 49526782⟩, ⟨22, 53, 69215664⟩, ⟨23, 52, 3165674⟩, ⟨25, 34, 99461502⟩, ⟨25, 41, 6623470⟩, ⟨25, 42, 35037240⟩, ⟨25, 43, 126118758⟩, ⟨25, 44, 44253994⟩, ⟨25, 49, 55590578⟩, ⟨25, 51, 19054906⟩, ⟨27, 42, 12164304⟩, ⟨27, 49, 127517802⟩, ⟨27, 51, 142260250⟩, ⟨27, 53, 130482388⟩, ⟨28, 28, 44246385⟩, ⟨28, 41, 156764183⟩, ⟨28, 45, 20875673⟩, ⟨28, 46, 51138891⟩, ⟨28, 47, 91121359⟩, ⟨28, 53, 23370712⟩, ⟨30, 51, 1380060⟩, ⟨32, 44, 17669442⟩, ⟨32, 51, 20440814⟩, ⟨33, 47, 41064090⟩, ⟨33, 49, 3279356⟩, ⟨33, 51, 39684030⟩, ⟨38, 44, 95365256⟩, ⟨38, 49, 35452534⟩, ⟨42, 48, 57710304⟩, ⟨42, 52, 1606000⟩, ⟨43, 47, 1076574⟩, ⟨44, 48, 104620360⟩, ⟨48, 49, 100162442⟩, ⟨48, 53, 120253798⟩, ⟨51, 51, 9255104⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨6624, 9⟩, 70966189, leaf48_low0, leaf48_high0⟩, ⟨⟨13959, 6⟩, 12465441, leaf48_low1, leaf48_high1⟩, ⟨⟨11576, 2⟩, 106873120, leaf48_low2, leaf48_high2⟩, ⟨⟨2544, 3⟩, 123440305, leaf48_low3, leaf48_high3⟩, ⟨⟨3384, 6⟩, 27758614, leaf48_low4, leaf48_high4⟩, ⟨⟨4803, 2⟩, 59600372, leaf48_low5, leaf48_high5⟩, ⟨⟨12935, 6⟩, 74441860, leaf48_low6, leaf48_high6⟩, ⟨⟨4801, 8⟩, 120252027, leaf48_low7, leaf48_high7⟩, ⟨⟨9247, 9⟩, 119106081, leaf48_low8, leaf48_high8⟩, ⟨⟨9278, 0⟩, 25571116, leaf48_low9, leaf48_high9⟩] }

def tree48 : ProofTree 40 := .leaf leaf48_data

theorem checked48 : CheckTree geSystem47 graph tree48 := by decide +kernel

def normal49 : IVec := tab [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta49 : ℤ := 20

def geSystem49 : LinearSystem 41 := leSystem47.append normal49 beta49

def leSystem49 : LinearSystem 41 := leSystem47.append (fun i => -normal49 i) (-beta49)

def leaf50_low0 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf50_high0 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf50_low1 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf50_high1 : Dual 41 := { den := 2, massCoeff := 2, terms := 6, row := tab [1, 30, 31, 35, 37, 40], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf50_low2 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf50_high2 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf50_low3 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [40], coeff := tab [1] }

def leaf50_high3 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf50_low4 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf50_high4 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf50_low5 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf50_high5 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf50_low6 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf50_high6 : Dual 41 := { den := 1, massCoeff := 0, terms := 5, row := tab [22, 28, 31, 35, 40], coeff := tab [1, 1, 1, 1, 1] }

def leaf50_low7 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf50_high7 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf50_low8 : Dual 41 := { den := 1, massCoeff := 0, terms := 3, row := tab [35, 37, 40], coeff := tab [1, 1, 1] }

def leaf50_high8 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf50_low9 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf50_high9 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [40], coeff := tab [1] }

def leaf50_low10 : Dual 41 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 33], coeff := tab [1, 1, 1] }

def leaf50_high10 : Dual 41 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 31, 40], coeff := tab [1, 1, 1] }

def leaf50_low11 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf50_high11 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf50_data : Leaf 41 := {
  den := 297039057761808086450450942901448405444926431718693010305434809654203558791052410086727230677897633426004900115200604400
  productCount := 85
  products := tab [⟨2, 48, 45238965835762017175566779004249634084919563229254566342080367367877716413396073343431845390206313930798626937674173800⟩, ⟨2, 52, 28075030690175463775453564795398355068926546053724658551123079530739901593113505105670435654413940183645267522052786400⟩, ⟨4, 45, 15103767295342355590435470828409535652272473300716906703272114976675515169678765772479324140510198830749525590959973600⟩, ⟨5, 45, 131715320297302601504766007071400180943110101006761607386842959862853243910909114356330905221268859324222417360512308000⟩, ⟨7, 14, 27302749518380035188764304410011626463336397841864412006616296434396455439614956067859450098220171160642460988900328800⟩, ⟨7, 36, 67553338599516353567522593683394263376195817290946745215106438076672389393293021668640749356775938259692564404108608800⟩, ⟨7, 47, 19494902864799977682070423487215992476911275267822282572674773619865575711237647013182869731159393079182749784071537600⟩, ⟨7, 49, 79100238777655775367165777392483707199393455765455333243641734362638933262929700075982655352876814112373524153277031200⟩, ⟨7, 54, 217502570687803387364855041896495886139639468132692997522547255727475449030244573551125121245462846743416171003262165280⟩, ⟨10, 33, 55226701133035793349710929191085774452311035619265891708290247767746682293734663692199742098545481337756122789433104000⟩, ⟨10, 43, 1800247010959997939062005613891237582796112979277368677763747037623950292951610465810666917757781274776206080538663520⟩, ⟨10, 54, 45238965835762017175566779004249634084919563229254566342080367367877716413396073343431845390206313930798626937674173800⟩, ⟨11, 46, 62702700006066475623501340433743105075206296433864701531413514888261739183842318013119293182010735992652472966167761600⟩, ⟨12, 19, 29998175440056203281597578694841117345008496476473381036399864003179290525124360534251014085013325598498562708381888160⟩, ⟨12, 51, 23251722646450071228589504993507178173100480749962100339022955867550042922662679206165169583564298265211272273102112000⟩, ⟨13, 27, 5344061591755316220903704820846552344732089503701934005955351026230017361385590288313523983748736018076293912243708800⟩, ⟨13, 47, 1090724933200977943495339998624434031192259393809421659110226173346212233795651383814296357760222436981911884781687200⟩, ⟨14, 15, 26917339369631099248768260911326873239568746838342319515604000216072391107298866506390835310823968420827601577350486000⟩, ⟨14, 19, 135096011346144465140083505931967262221163112454953757088138864853544792070063106763596747680517574716168520864526248800⟩, ⟨14, 35, 29851490448486814460997152642253585972791625270523613372596127987399622413521431607393999200785045579880886186599550800⟩, ⟨14, 42, 13842676045439984152787460642736506461888558054249281483387258774739501281725004746816001930720026889541312774627393280⟩, ⟨14, 49, 11291940068745921602986603322612408914264953639817919689457927564399434783666912531061627762915755831225622089123190400⟩, ⟨14, 52, 14164636369545004822072722992888980139531828630779857338365527182426873973995139850207351204237241166191467197506174400⟩, ⟨15, 15, 57021216708755291864486293886421118972939382089164869503275826928312175573623554709494115095944009573826705988490257475⟩, ⟨15, 27, 23775298670581127797034694201694307894374197249119048343110884129106577577126892018077044856102004981466916170031893600⟩, ⟨16, 16, 47224285661112823520704439792059491440597558279930974853897974754841303392212357211249609130371050928151669839249520000⟩, ⟨16, 17, 18867409634409750387400661442003442744776851826791315051155883040895961132155722064318634553373489418867892717046090800⟩, ⟨16, 22, 172914228265001366292140014076156691402310449456512847356380462669656856909033735970294951491673371269426319232967831840⟩, ⟨16, 25, 14998764888239719382525381569082868554799667961268088105627705834869135810650629457193152476159780324425251538187108800⟩, ⟨16, 27, 39945395050056606630689137441277675120411605591690970231925202508651600920857622782150849634367936440313242216244164800⟩, ⟨16, 36, 44347768301053656645129667352220517007056550696927964872566854629243304561338019340636519211498048737848723937918880400⟩, ⟨16, 47, 9213967345607670397119423119842153950352336001766739244389045030084176905579512945397283412157624988330212805120338400⟩, ⟨16, 49, 70700609884974464515889675018274057797083709731620297163085338204867866050463247384564373497396500973029184253882058240⟩, ⟨16, 52, 7278711660415860978821294576584758721573548976891578142883761359821455968584982805173816651144354862426550839050722400⟩, ⟨17, 17, 26064834620604605922346422340196809042304649012881770011662198417254048529572572058798480456608935840923712209123530600⟩, ⟨17, 48, 18867409634409750387400661442003442744776851826791315051155883040895961132155722064318634553373489418867892717046090800⟩, ⟨19, 42, 29998175440056203281597578694841117345008496476473381036399864003179290525124360534251014085013325598498562708381888160⟩, ⟨19, 45, 44347768301053656645129667352220517007056550696927964872566854629243304561338019340636519211498048737848723937918880400⟩, ⟨19, 48, 649269413788851715727280713206675849533024353182001818209875980782408302375990659800568396568380131886500553636895040⟩, ⟨19, 52, 18859730591009502218744820716955822295959278830524814719429730870346145926159728689445081995557708592893587510405046400⟩, ⟨19, 54, 44347768301053656645129667352220517007056550696927964872566854629243304561338019340636519211498048737848723937918880400⟩, ⟨22, 22, 44556113521259948991784638943808130174203796237114874774652739181192769750552359028814006214505086550711100493331922120⟩, ⟨22, 25, 20856768881223985183017347032964168144965159431492051612143977570660262170888986483854045944124691326116181431382251200⟩, ⟨22, 27, 44556113521259948991784638943808130174203796237114874774652739181192769750552359028814006214505086550711100493331922120⟩, ⟨22, 33, 24098544644067697279507270916110217378170189616781707697049100556553408683426319992068715883212627646475139596628670400⟩, ⟨22, 36, 17851007019735556487093204705051334204408572210382562009075616659131718650061041277569714028247230188586178082264391875⟩, ⟨22, 44, 14544368506625972050048971908838812109595715030319984232780555162724570163394367040165275098269080355536580198702196800⟩, ⟨22, 47, 63476242009823303955238249892398831653135671931663064417254197495441883706021070320467021840420469623602591021590538400⟩, ⟨22, 49, 22519335353705389382129420404812773373243795932115821185745066734176851137463286151747151155345531108662650068832018400⟩, ⟨25, 34, 12032901028118041780188752801182751204453185712183801057969489748007306645596701898213659085707392201195127448044886375⟩, ⟨25, 36, 105600768012965367672836774211936108936782386092122572230985702009479745354739478779309702878452803883182234017460272800⟩, ⟨25, 41, 26971861172460818178989128920386997039415820049196897465788214755910717537677135575618541497774305537773229072221367950⟩, ⟨25, 51, 770533740099610012828095788046833206644250691519496321221837253457721915271117319996783505655081479476197155094369600⟩, ⟨25, 52, 34508151702114766872908376402949349109861710069747283424560208021880505045985881707965289551097333547247777147455247200⟩, ⟨27, 34, 12229196921689260106087513758502773178907506370605743889034337947889673170971395038605505497661201075673685942554084800⟩, ⟨27, 46, 4348569637960805832531533830852144836821691824943643934463105175341636687366221226535901507421667606300632931030893300⟩, ⟨27, 49, 16404617733008265243523601452026661997077005846669513395006925668289251190209941522771757712112326409203298012009123200⟩, ⟨29, 46, 1090724933200977943495339998624434031192259393809421659110226173346212233795651383814296357760222436981911884781687200⟩, ⟨33, 33, 29998175440056203281597578694841117345008496476473381036399864003179290525124360534251014085013325598498562708381888160⟩, ⟨33, 41, 17983007979751763196684250672816254340579550192997715224364348786643568331754465626043851156845296193440155874786217216⟩, ⟨33, 46, 9023109259064388212188059729406263704780031639755948719046727254190516352886261447714460553767737252067861582286740000⟩, ⟨34, 36, 29392338754654239214970376514656037896026492270360637032754430644265095487620746585724381910618048099419616517340398400⟩, ⟨34, 47, 14584165414440464265848011411132921700307187813083693146011918636462563245003778172424090210492646900366358878912920400⟩, ⟨35, 44, 649269413788851715727280713206675849533024353182001818209875980782408302375990659800568396568380131886500553636895040⟩, ⟨36, 41, 23194618289824658585143976612225894801012891408069876037182786139663742439414326278643731194788542117078826453287818400⟩, ⟨37, 49, 39442544676085971297075316887194036111907786719890175084494786740891366876713016609917608321496864709991025113564490400⟩, ⟨39, 46, 18907116848775857751957747402174304261527015712008545409679554314744000564165155143438662603586748061719953308169883200⟩, ⟨40, 46, 1765997365091555647712431190796992872540776703809547157140417724185206886664778399873722006123863914019464942264444000⟩, ⟨41, 47, 81821516076911803436146139396632293353128800521175582830194740761461535018877858309433366181692084626886408194257263200⟩, ⟨42, 42, 44933068796397512012019703571082310632530393498004171515555046619273926855040957666959640784847769178043681715779738720⟩, ⟨42, 44, 26947388782409562476783201863825563609007509715877609352761823488104073467487349569042881756426433993130801132567794400⟩, ⟨42, 47, 41491407300220904881238605577302809051110413427154592382745407914761521037551403116779180390226958904365892522891102080⟩, ⟨42, 49, 11929347662987938150410880573978080367926049862681358708073022538471959772570912725251407286346743387071245112003192000⟩, ⟨43, 54, 58401233541990441616350487203183537855453563429438705919318844576478658656091227653586720009972768812231498951711897920⟩, ⟨45, 45, 23621531356532776138785759546087809237483788594891915056144593336616445195786538915209546038173670802232525112435744000⟩, ⟨45, 49, 47243062713065552277571519092175618474967577189783830112289186673232890391573077830419092076347341604465050224871488000⟩, ⟨45, 51, 105600768012965367672836774211936108936782386092122572230985702009479745354739478779309702878452803883182234017460272800⟩, ⟨45, 54, 47243062713065552277571519092175618474967577189783830112289186673232890391573077830419092076347341604465050224871488000⟩, ⟨46, 51, 14164636369545004822072722992888980139531828630779857338365527182426873973995139850207351204237241166191467197506174400⟩, ⟨47, 49, 9082786448274961289378522095000524837323537171778796669804635393674630300225848952646116782118817190405433849150335200⟩, ⟨49, 49, 47154418197445734354156529335779662603369028415089176327386268247914594336437701779954347829605815140061423848234647600⟩, ⟨49, 52, 61574667438209526437782994317738682774331541824803665715451002323337416929746062381470411659200887363746626401533558400⟩, ⟨49, 54, 133719378494502939700430416990581100866453546553540632198843272227634658357900550579029434458193959636727472270938872800⟩, ⟨51, 54, 60363047020765487727102036686215377273892628656481690280241368810341525035191485251435737466264066739195291139071949600⟩, ⟨54, 54, 23621531356532776138785759546087809237483788594891915056144593336616445195786538915209546038173670802232525112435744000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨11576, 2⟩, 30779877214552479853479663388412055049919456823761449374843944571850136044982514956189420792045767369035837362932179600, leaf50_low0, leaf50_high0⟩, ⟨⟨11576, 6⟩, 11810765678266388069392879773043904618741894297445957528072296668308222597893269457604773019086835401116262556217872000, leaf50_low1, leaf50_high1⟩, ⟨⟨6624, 9⟩, 22476377740694929758467028547321608693218532226437770657836693355497836372682198916612406695744405678400258409099189200, leaf50_low2, leaf50_high2⟩, ⟨⟨7104, 5⟩, 43515524882759185851849116590555710998160820104188625045308407692884658355104214762748286324145095145068166086905911200, leaf50_low3, leaf50_high3⟩, ⟨⟨13959, 3⟩, 30883910462555572120473776214944887737571167173701120365608207064845455668217756647698181877655394883281058753166207700, leaf50_low4, leaf50_high4⟩, ⟨⟨13959, 6⟩, 43704251001734613308649936786112712889077705369738613660922886312391910478513535871987138265266834688145551606094487200, leaf50_low5, leaf50_high5⟩, ⟨⟨2544, 3⟩, 35498002530674135185762487070616367446481046452646466166618940556444789086978527797681488467600206317874228415017190700, leaf50_low6, leaf50_high6⟩, ⟨⟨4803, 2⟩, 33777209804299626883404185598427568025037437504167352114563949435017930245680718104340606717796498165533498701745492800, leaf50_low7, leaf50_high7⟩, ⟨⟨12935, 6⟩, 385266870049805006414047894023416603322125345759748160610918626728860957635558659998391752827540739738098577547184800, leaf50_low8, leaf50_high8⟩, ⟨⟨11326, 0⟩, 21118282243953821977458142778339517798185171487676824873767032556742493821163122772009746535235511107951648252472783600, leaf50_low9, leaf50_high9⟩, ⟨⟨9278, 0⟩, 20891613330514042579268159777574144582960006760795550832104864918717837478946118896715859691370671443214923504972342000, leaf50_low10, leaf50_high10⟩, ⟨⟨9247, 9⟩, 2197976001753485855831518482076511002251068172373531525176667894773427683254873243140930539122872486645367889029763600, leaf50_low11, leaf50_high11⟩] }

def tree50 : ProofTree 41 := .leaf leaf50_data

theorem checked50 : CheckTree geSystem49 graph tree50 := by decide +kernel

def normal51 : IVec := tab [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0]

def beta51 : ℤ := 20

def geSystem51 : LinearSystem 42 := leSystem49.append normal51 beta51

def leSystem51 : LinearSystem 42 := leSystem49.append (fun i => -normal51 i) (-beta51)

def leaf52_low0 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf52_high0 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf52_low1 : Dual 42 := { den := 5, massCoeff := 4, terms := 9, row := tab [0, 2, 3, 8, 27, 28, 29, 34, 37], coeff := tab [2, 1, 1, 7, 7, 1, 5, 1, 2] }

def leaf52_high1 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf52_low2 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [41], coeff := tab [1] }

def leaf52_high2 : Dual 42 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 30, 33], coeff := tab [1, 1, 1] }

def leaf52_low3 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf52_high3 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf52_low4 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf52_high4 : Dual 42 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 35], coeff := tab [1, 1, 1] }

def leaf52_low5 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf52_high5 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf52_low6 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf52_high6 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf52_low7 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf52_high7 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf52_low8 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf52_high8 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf52_low9 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf52_high9 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf52_low10 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf52_high10 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf52_low11 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf52_high11 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf52_data : Leaf 42 := {
  den := 4878089
  productCount := 91
  products := tab [⟨3, 55, 303822⟩, ⟨4, 14, 48276⟩, ⟨4, 38, 173580⟩, ⟨5, 20, 230930⟩, ⟨5, 28, 205024⟩, ⟨5, 49, 1388⟩, ⟨7, 53, 775354⟩, ⟨10, 22, 92575⟩, ⟨10, 27, 809794⟩, ⟨10, 33, 1076488⟩, ⟨11, 17, 418244⟩, ⟨12, 15, 465176⟩, ⟨12, 34, 517392⟩, ⟨12, 35, 170570⟩, ⟨12, 42, 195982⟩, ⟨12, 45, 582272⟩, ⟨12, 49, 600620⟩, ⟨12, 51, 130062⟩, ⟨12, 54, 79870⟩, ⟨13, 14, 61388⟩, ⟨13, 21, 104710⟩, ⟨13, 49, 1235806⟩, ⟨13, 55, 1096872⟩, ⟨14, 23, 509614⟩, ⟨14, 36, 183620⟩, ⟨14, 42, 449578⟩, ⟨14, 43, 158250⟩, ⟨14, 48, 178720⟩, ⟨15, 15, 76588⟩, ⟨15, 21, 396406⟩, ⟨15, 43, 733516⟩, ⟨15, 44, 866506⟩, ⟨15, 48, 1380208⟩, ⟨16, 20, 62812⟩, ⟨16, 22, 1844409⟩, ⟨16, 25, 408998⟩, ⟨16, 28, 692498⟩, ⟨17, 17, 1774490⟩, ⟨17, 20, 181954⟩, ⟨17, 25, 2704⟩, ⟨17, 47, 192874⟩, ⟨19, 19, 205700⟩, ⟨19, 27, 110054⟩, ⟨19, 47, 204916⟩, ⟨20, 20, 831632⟩, ⟨20, 23, 569548⟩, ⟨20, 28, 80486⟩, ⟨20, 43, 317714⟩, ⟨20, 53, 185250⟩, ⟨20, 55, 285908⟩, ⟨21, 43, 235380⟩, ⟨22, 22, 980755⟩, ⟨22, 25, 319269⟩, ⟨22, 27, 1317805⟩, ⟨22, 33, 346249⟩, ⟨22, 39, 460630⟩, ⟨22, 43, 412699⟩, ⟨22, 44, 1549726⟩, ⟨22, 45, 631786⟩, ⟨22, 47, 529869⟩, ⟨22, 49, 666906⟩, ⟨23, 25, 35130⟩, ⟨25, 41, 775572⟩, ⟨25, 44, 74020⟩, ⟨25, 52, 519052⟩, ⟨25, 55, 1246472⟩, ⟨27, 28, 465502⟩, ⟨27, 38, 522048⟩, ⟨27, 41, 337050⟩, ⟨27, 44, 620060⟩, ⟨27, 45, 1097288⟩, ⟨27, 46, 287032⟩, ⟨27, 55, 92042⟩, ⟨28, 28, 426762⟩, ⟨28, 33, 235380⟩, ⟨28, 47, 235380⟩, ⟨32, 55, 226356⟩, ⟨36, 48, 101774⟩, ⟨36, 52, 528266⟩, ⟨37, 55, 82496⟩, ⟨38, 45, 161026⟩, ⟨38, 47, 58648⟩, ⟨41, 47, 410616⟩, ⟨41, 51, 85628⟩, ⟨42, 52, 62812⟩, ⟨44, 52, 1098534⟩, ⟨45, 51, 265736⟩, ⟨48, 49, 2776⟩, ⟨51, 51, 58648⟩, ⟨51, 55, 85024⟩, ⟨52, 55, 214556⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨6624, 9⟩, 601032, leaf52_low0, leaf52_high0⟩, ⟨⟨6880, 8⟩, 5900, leaf52_low1, leaf52_high1⟩, ⟨⟨7104, 0⟩, 169782, leaf52_low2, leaf52_high2⟩, ⟨⟨11576, 2⟩, 1060654, leaf52_low3, leaf52_high3⟩, ⟨⟨2544, 3⟩, 1063595, leaf52_low4, leaf52_high4⟩, ⟨⟨13959, 6⟩, 265821, leaf52_low5, leaf52_high5⟩, ⟨⟨4803, 2⟩, 48845, leaf52_low6, leaf52_high6⟩, ⟨⟨13831, 3⟩, 249987, leaf52_low7, leaf52_high7⟩, ⟨⟨12935, 6⟩, 414572, leaf52_low8, leaf52_high8⟩, ⟨⟨4743, 6⟩, 122378, leaf52_low9, leaf52_high9⟩, ⟨⟨9247, 9⟩, 662142, leaf52_low10, leaf52_high10⟩, ⟨⟨4803, 8⟩, 213381, leaf52_low11, leaf52_high11⟩] }

def tree52 : ProofTree 42 := .leaf leaf52_data

theorem checked52 : CheckTree geSystem51 graph tree52 := by decide +kernel

def normal53 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 610873]

def beta53 : ℤ := 1335000

def geSystem53 : LinearSystem 43 := leSystem51.append normal53 beta53

def leSystem53 : LinearSystem 43 := leSystem51.append (fun i => -normal53 i) (-beta53)

def normal54 : IVec := tab [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1]

def beta54 : ℤ := 20

def geSystem54 : LinearSystem 44 := geSystem53.append normal54 beta54

def leSystem54 : LinearSystem 44 := geSystem53.append (fun i => -normal54 i) (-beta54)

def leaf55_low0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf55_high0 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf55_low1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf55_high1 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf55_low2 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf55_high2 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [40], coeff := tab [1] }

def leaf55_low3 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf55_high3 : Dual 44 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 3, 8, 27, 28, 30, 37, 43], coeff := tab [1, 1, 4, 1, 1, 2, 1, 3] }

def leaf55_low4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf55_high4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf55_low5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf55_high5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf55_low6 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf55_high6 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf55_low7 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf55_high7 : Dual 44 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 3, 8, 27, 28, 30, 37, 43], coeff := tab [1, 1, 4, 1, 1, 2, 1, 3] }

def leaf55_low8 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf55_high8 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf55_low9 : Dual 44 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 3, 8, 27, 28, 30, 37, 43], coeff := tab [1, 1, 4, 1, 1, 2, 1, 3] }

def leaf55_high9 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf55_low10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf55_high10 : Dual 44 := { den := 5, massCoeff := 9, terms := 9, row := tab [0, 2, 3, 8, 27, 28, 29, 34, 37], coeff := tab [2, 1, 1, 7, 7, 1, 5, 1, 2] }

def leaf55_low11 : Dual 44 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 37, 43], coeff := tab [1, 1, 1] }

def leaf55_high11 : Dual 44 := { den := 610873, massCoeff := 0, terms := 2, row := tab [22, 42], coeff := tab [610873, 1] }

def leaf55_data : Leaf 44 := {
  den := 24029666597214902611386189240131378223592244750617704681
  productCount := 88
  products := tab [⟨3, 17, 1280542743939223066228176645177746530581724398327396342⟩, ⟨4, 17, 2251498848999576566380395006622123142697620777320758108⟩, ⟨4, 36, 783646176894320540611104868501328740335272799004484118⟩, ⟨5, 44, 3632900018269864356745230577414143957759394146774753324⟩, ⟨8, 57, 1005068297036345772879758322103081111189578928105472096⟩, ⟨9, 52, 1113178523435473509005029906792456881473369982845400202⟩, ⟨10, 33, 1610004038141724014051549729941687423069682272584780736⟩, ⟨10, 43, 2172514671150305446787662398950414183555656005025693756⟩, ⟨11, 40, 63510226313577164146630878294124424478757893619794208⟩, ⟨11, 41, 152322105999161194549655715925782071742432206709336384⟩, ⟨11, 42, 519060937580037542103710988684360650462518391502219352⟩, ⟨12, 17, 3195971391810491964246156418395237328438594779496251730⟩, ⟨12, 22, 10210327898339960066956700461946404618241592902378055480⟩, ⟨12, 30, 1457159444242670883967926643155623190373566047041897146⟩, ⟨12, 54, 769197602628276134042133170429290572573173918648903258⟩, ⟨14, 22, 23884146500943520211573415063825077213547290870082854⟩, ⟨14, 27, 979221346687037598699912304661553856191541532331415728⟩, ⟨14, 32, 1427054140617784418716650224549998624437678354301876228⟩, ⟨14, 44, 655830425178949571395469778594828300081710386672984356⟩, ⟨14, 49, 1650952008023627679600374562078744814400639738916381568⟩, ⟨14, 52, 2947536207472000566125608407889693105631950127179334742⟩, ⟨14, 54, 349237871857396201484288543508252811107868541432487740⟩, ⟨14, 56, 6079324406617572509289547986424389879599027956772⟩, ⟨14, 57, 655830425178949571395469778594828300081710386672984356⟩, ⟨15, 15, 3694978627424317060967638976406560974277271997573517598⟩, ⟨15, 27, 2156807260964519779033677793599398994435134120703522672⟩, ⟨15, 36, 848287315003466044101608338394704026249928925245573246⟩, ⟨15, 43, 3552656257205243305618291228044076578744989136061696102⟩, ⟨15, 48, 2433053951410283024122708973130513906608649107514504020⟩, ⟨15, 51, 1479516383779150332041722100196864178175590129384851066⟩, ⟨15, 56, 3493374400078315181813043380694313843437295097612⟩, ⟨16, 17, 636407109732035807670008027324587175576078648729843508⟩, ⟨16, 22, 222552612377702461083887909910082806685257521458474182⟩, ⟨16, 43, 2363850843807857165401477853195890736059571462538394134⟩, ⟨16, 53, 3562461872302655309704626532860873101115539507858044342⟩, ⟨17, 19, 4183785435774947139689530150192486660774956966115291588⟩, ⟨17, 36, 3747163596199067943525147806711288190067688210144933482⟩, ⟨17, 51, 2466821278051159446338431602215422112501293253958268388⟩, ⟨17, 57, 2793264269674379175662493362431582528542365589209141084⟩, ⟨18, 27, 1113178523435473509005029906792456881473369982845400202⟩, ⟨19, 22, 633972391488564764462943639056882974650957144782890116⟩, ⟨19, 37, 2283871380527219851003532096823733313869289335675363880⟩, ⟨19, 56, 11410370906658435191520191588864193748413467549500⟩, ⟨21, 44, 2150610268595640342292702279918453270508986669970471178⟩, ⟨22, 22, 5626460121135749524936435024503445401750130498199525642⟩, ⟨22, 51, 2450070459772974003835037932388199802190012228415871716⟩, ⟨22, 56, 5276258585113583899148212786868871987478398868866⟩, ⟨23, 25, 1882376126063749643047163077221747454046543901494303460⟩, ⟨23, 57, 769197602628276134042133170429290572573173918648903258⟩, ⟨25, 25, 2190197761972262884926095279369238920751825026158444234⟩, ⟨25, 34, 1294314899864293010483561475341778343756040087535527418⟩, ⟨25, 37, 1461627868225293649567671819830584876548937499864812618⟩, ⟨25, 43, 1538395205256552268084266340858581145146347837297806516⟩, ⟨25, 50, 1331794964771652550406270468160415641236558250815536802⟩, ⟨25, 56, 2194806096521438489141283233227202681343500286846⟩, ⟨26, 48, 627135295278059713260259248939439990264728065152208512⟩, ⟨27, 39, 222552612377702461083887909910082806685257521458474182⟩, ⟨27, 44, 1586565226695280165343141145029133974419539791113020546⟩, ⟨27, 51, 6380683862194852368007753731874904826857209693082627230⟩, ⟨27, 56, 4017080977610426722382938874894876455554129964120⟩, ⟨27, 57, 4531133719191050440362061667562867324973320522469457370⟩, ⟨28, 28, 4110883192686871732616651499441546316193595775510479870⟩, ⟨28, 41, 500099569257922442857531884684444727936292347794135004⟩, ⟨28, 47, 1425318823540524480625168490224402119969303675064449596⟩, ⟨28, 56, 1259177607503157176765273911973995531924268904746⟩, ⟨28, 57, 3105814895650525959736893177338465205004016847405007774⟩, ⟨30, 51, 1285720784895574585958070910700173554232141842917962030⟩, ⟨32, 52, 1670280131141493662571128150822329124698445234567392642⟩, ⟨33, 47, 769197602628276134042133170429290572573173918648903258⟩, ⟨34, 48, 1406789515361782327910245402879395040175060838332675134⟩, ⟨39, 44, 58717145248254573607768208427741484755836076005853602⟩, ⟨41, 51, 1647043997390608790838126916133342410689879085360369918⟩, ⟨41, 53, 1113178523435473509005029906792456881473369982845400202⟩, ⟨41, 57, 187959269152871471237393301252499489440358655575085610⟩, ⟨42, 47, 134935353478724829344168408683715534288140989325959344⟩, ⟨42, 53, 737213292158272856917463231311906100530964835813534978⟩, ⟨43, 43, 587690828139040663342576342070312357749822015943877460⟩, ⟨43, 51, 1029799592108014877695512146131556654255875170702225232⟩, ⟨43, 57, 1948351076988074395074019777905238095693327264632495296⟩, ⟨44, 48, 3462895612604329755546903092918036545226341678734501404⟩, ⟨44, 53, 2308900925630299062300674814216771243688654883983654876⟩, ⟨44, 56, 3363904424526621278072863068312831188815540646856⟩, ⟨47, 47, 921519708627437328591788886355072644315606125358239642⟩, ⟨48, 52, 222552612377702461083887909910082806685257521458474182⟩, ⟨48, 57, 2397796504003823541070585499513222227118805137348716268⟩, ⟨49, 52, 231407859083701001225092718738770324675416806444920214⟩, ⟨49, 56, 2734251032770303586131860715438935956734779953554⟩, ⟨49, 57, 1179153474359798261031886607475947523120153345983592038⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨2544, 3⟩, 2109972360336815636386747342204080751484935952823823879, leaf55_low0, leaf55_high0⟩, ⟨⟨2360, 6⟩, 2226592463738235261279629207217443554983973857966702505, leaf55_low1, leaf55_high1⟩, ⟨⟨7104, 2⟩, 819147910335745192723229105852472326328118075866012181, leaf55_low2, leaf55_high2⟩, ⟨⟨11576, 2⟩, 3951311167797664129568025476706965199929875671781529696, leaf55_low3, leaf55_high3⟩, ⟨⟨9247, 9⟩, 3957127834681865354614987111160006012932674994316901397, leaf55_low4, leaf55_high4⟩, ⟨⟨13959, 4⟩, 1003515434311285728204086786434355798358528126971462842, leaf55_low5, leaf55_high5⟩, ⟨⟨4801, 8⟩, 4616187293022098963765430043263177667345219846699334210, leaf55_low6, leaf55_high6⟩, ⟨⟨11324, 8⟩, 502534148518172886439879161051540555594789464052736048, leaf55_low7, leaf55_high7⟩, ⟨⟨9277, 1⟩, 893897696448414315652518476449509184064505443415719971, leaf55_low8, leaf55_high8⟩, ⟨⟨4803, 2⟩, 1835136861042522634687354097688476774820855570443675234, leaf55_low9, leaf55_high9⟩, ⟨⟨9247, 8⟩, 130998539758360755500785408389605219600081785333402617, leaf55_low10, leaf55_high10⟩, ⟨⟨12935, 6⟩, 1983244887223721752563517023713745178148685960946404101, leaf55_low11, leaf55_high11⟩] }

def tree55 : ProofTree 44 := .leaf leaf55_data

theorem checked55 : CheckTree geSystem54 graph tree55 := by decide +kernel

def normal56 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1]

def beta56 : ℤ := 20

def geSystem56 : LinearSystem 45 := leSystem54.append normal56 beta56

def leSystem56 : LinearSystem 45 := leSystem54.append (fun i => -normal56 i) (-beta56)

def leaf57_low0 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf57_high0 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf57_low1 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf57_high1 : Dual 45 := { den := 1, massCoeff := 1, terms := 3, row := tab [30, 38, 44], coeff := tab [1, 1, 1] }

def leaf57_low2 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf57_high2 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf57_low3 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 33], coeff := tab [1, 1, 1] }

def leaf57_high3 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf57_low4 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf57_high4 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf57_low5 : Dual 45 := { den := 610873, massCoeff := -610873, terms := 2, row := tab [22, 42], coeff := tab [610873, 1] }

def leaf57_high5 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf57_low6 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf57_high6 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [41], coeff := tab [1] }

def leaf57_low7 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 30, 44], coeff := tab [1, 1, 1] }

def leaf57_high7 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf57_low8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf57_high8 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf57_low9 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf57_high9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf57_low10 : Dual 45 := { den := 5, massCoeff := 4, terms := 8, row := tab [0, 2, 3, 8, 27, 28, 34, 37], coeff := tab [2, 1, 1, 7, 2, 1, 1, 2] }

def leaf57_high10 : Dual 45 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 30, 32], coeff := tab [1, 1, 1] }

def leaf57_low11 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf57_high11 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf57_data : Leaf 45 := {
  den := 61253578705325549378765916731351314244318413148265134698892155
  productCount := 88
  products := tab [⟨1, 42, 8329672638925613996364521436294190050733809105957842294919666⟩, ⟨1, 58, 6367079473882791669079259517818279254970440447376461107926386⟩, ⟨2, 14, 2847652616746646592914261036327180820540150802657194006150420⟩, ⟨4, 43, 982794097018825204114990946432737518696102350301370659479910⟩, ⟨4, 52, 5756630809982433258133169354282105756430188445676838608545706⟩, ⟨5, 43, 4152210921674805155692776829054433620821591672344836537805240⟩, ⟨11, 16, 9308504963031234306637107811919772487106901367146037163332444⟩, ⟨11, 17, 8426552460853110267226373138410396003020998398275145241979306⟩, ⟨11, 58, 6281179967513819127727391916958012668816035609814681433264724⟩, ⟨12, 18, 2736913239310924527500833788224168951492450116426686494945458⟩, ⟨12, 48, 2924491665370728298651109455156098788910505615570044333601802⟩, ⟨14, 14, 2535595064690957208618363687561783479417475337783496047102502⟩, ⟨14, 42, 4677909676044834841006230873696790839555475113160240010475524⟩, ⟨14, 44, 5351780095056472448370304795810461082080890129356577981404806⟩, ⟨14, 45, 655617521249612468420190084635783613833333416316714333240630⟩, ⟨14, 50, 1315625174319840034217060091259539547362944951918164254242952⟩, ⟨14, 55, 1047108057636979925069653238463960310456655009289653928586910⟩, ⟨14, 56, 21232011862708714865595250440171618721879630103274289926⟩, ⟨15, 15, 5924247135193238458035316746088688732877157385168101776683588⟩, ⟨15, 27, 11680910417975584639099491064959044343195398314131541699693656⟩, ⟨15, 36, 3856734468560062253207932369995200812413146007028545033923032⟩, ⟨15, 43, 5849657390777024340131886607030996078107095136385615543579720⟩, ⟨15, 48, 5529345236544714518558577270486215302084311118062916097680080⟩, ⟨15, 51, 8802781188222861726365084913308772010934583536101706907048724⟩, ⟨16, 25, 3911906753206731953544075405721810293636113363309278353040384⟩, ⟨16, 53, 7616178735603726538900921114054268104948181669900844564506560⟩, ⟨17, 19, 9447186998211435449273465476718638360209927438644290608212872⟩, ⟨17, 43, 6898581666722587673169631943632360129363460651644546553823954⟩, ⟨17, 51, 634825358779536335225279711334343818260231039837821824601816⟩, ⟨17, 54, 1565834204395801747817797485917852473671218738409792713060516⟩, ⟨18, 22, 200116150253621280806321801476637088702530040729642067600412⟩, ⟨19, 44, 15993249678068689486294868779022118082164142298253834843442484⟩, ⟨19, 45, 1559407837031312854619547747700655867681092428548656682469836⟩, ⟨19, 56, 14534310665775920040427428843963292525067161616393559564⟩, ⟨20, 25, 2122672630322350443886779341150485709114570254829684285829836⟩, ⟨20, 58, 15094931560419858189421279840575723600850629472418532470322266⟩, ⟨21, 27, 7509453194222528548508774907765418983655111899594438106882036⟩, ⟨21, 51, 3098424009862585299450199214897148107299404410985679349489910⟩, ⟨22, 22, 10483918392369349979254527001353878258352262640591412373254360⟩, ⟨22, 25, 8845886278553622870362905165687420432844311973139233994615702⟩, ⟨22, 27, 17398064677986323364635003647171677771187418238203100993145824⟩, ⟨22, 28, 5738506279938280578197744521556541876195383309978982337228664⟩, ⟨22, 33, 1862848586819853984524518781285859343028880218065416526822364⟩, ⟨22, 37, 1743282491624983615350429699440582890663804934202313439277082⟩, ⟨22, 38, 7312783754938731855038227254280535920994133479681390198478856⟩, ⟨22, 41, 1848942016133256688213234822959313861904703104514219758617608⟩, ⟨22, 42, 6007859614526950213446090416491361798777670844231670300238640⟩, ⟨22, 45, 9558511360609406517528331532201369934262345044838299933100056⟩, ⟨25, 28, 652200749427609876562630324577329476457931899926948043032750⟩, ⟨25, 34, 3033785946473754068746175137082907773643637501041045536726272⟩, ⟨25, 37, 7753426774802204021622624995542554048208191981994625847116852⟩, ⟨25, 44, 18900421523722144463667470217984419542815554757187293396863488⟩, ⟨25, 56, 8496219549098391009508437781879458106479682724317011740⟩, ⟨26, 44, 3134364745466297829417376884730475288136418201485386322887476⟩, ⟨27, 27, 12317444755658532885315231748843039479619532738944505840182582⟩, ⟨27, 28, 3689448113551402609178187897120590925588150164735120511010644⟩, ⟨27, 33, 3911906753206731953544075405721810293636113363309278353040384⟩, ⟨27, 51, 8635450187386166010323517765032262585998408446430921743092594⟩, ⟨27, 55, 3337429023187233971761945272057137030865523433008061877133200⟩, ⟨27, 56, 6507661546264932127097255865332726917262033264972143672⟩, ⟨27, 58, 2924491665370728298651109455156098788910505615570044333601802⟩, ⟨28, 28, 3838735944749002059900945555858430287137938603015447125943458⟩, ⟨28, 33, 316734942674866877996135889681863623693477515885409256480342⟩, ⟨28, 47, 9611889377319202633072836019292638217287217019635377662773648⟩, ⟨32, 43, 509727392968650346948363256060275297527061303714114236826618⟩, ⟨33, 47, 2535595064690957208618363687561783479417475337783496047102502⟩, ⟨33, 51, 12300158886788472310391980112598708160104536385141726024759052⟩, ⟨33, 58, 4219655070684863461512329979737288519210869123416848000929536⟩, ⟨36, 52, 7755597115718488197087091353837183367917794265650247604853130⟩, ⟨37, 58, 8699772231268263849259993098665997471191079633220269907758⟩, ⟨38, 58, 4581165841236524233461695406410267675017823417975840855473988⟩, ⟨39, 47, 4853663849402999883267217885483562455306706454166028932355460⟩, ⟨41, 43, 1488487007053977283548710449097823168960820328493842118515592⟩, ⟨41, 51, 210436091167456860039387400655157846845903526708312251523108⟩, ⟨42, 44, 6344618998168288241138789180985043632783854118157983455368746⟩, ⟨43, 45, 316734942674866877996135889681863623693477515885409256480342⟩, ⟨43, 58, 3340278237984196644391975010141112790446761602530478097952742⟩, ⟨44, 55, 9046217378664216533570846273708743514293867586737778178807414⟩, ⟨44, 56, 12836845916068190332595807561511708057658064553382383992⟩, ⟨45, 47, 4232476459616763839122701260947154291539162856227403384432420⟩, ⟨48, 54, 3416819752659616466664872839869573129984685504826593091347948⟩, ⟨48, 56, 6318225086784606307225457565527074493238932299832290014⟩, ⟨49, 49, 1821838083543991031489668308331784954813352461959165050496502⟩, ⟨49, 56, 15678275515962367347348400833182950175783095222099213184⟩, ⟨51, 54, 1057046877561283638446882230643145803532011707915177032933890⟩, ⟨51, 56, 8043867295037341463208906926052299931319861435918303914⟩, ⟨56, 58, 1024310552397083608034301810171094876055505457470619158⟩, ⟨58, 58, 1482741831373938934011496191513119567718419006990161505984078⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨11576, 2⟩, 10024068091416663855551092182237062564036315852400559071970630, leaf57_low0, leaf57_high0⟩, ⟨⟨2544, 9⟩, 9037037782820483071724200551562572618024860592310672224364144, leaf57_low1, leaf57_high1⟩, ⟨⟨2360, 6⟩, 7640541735244013786520979952558897989441754296799236599310039, leaf57_low2, leaf57_high2⟩, ⟨⟨9278, 0⟩, 6260719046210913783229174700088304520329707571956737982201390, leaf57_low3, leaf57_high3⟩, ⟨⟨9247, 5⟩, 1165782738256320689219015782196030126170206882836639643661560, leaf57_low4, leaf57_high4⟩, ⟨⟨3384, 6⟩, 3224436717099335303486260917198152102770092343677598653074434, leaf57_low5, leaf57_high5⟩, ⟨⟨7104, 13⟩, 2411510034679067789201735600827116179082590304760319801968410, leaf57_low6, leaf57_high6⟩, ⟨⟨13831, 3⟩, 9661643201667994957391434906705839058766344837734300370579780, leaf57_low7, leaf57_high7⟩, ⟨⟨13959, 6⟩, 1272184431395328955404320484588406436113818369328507417301072, leaf57_low8, leaf57_high8⟩, ⟨⟨4803, 2⟩, 6859108727206774751226468735426754453573915776543540640652212, leaf57_low9, leaf57_high9⟩, ⟨⟨4833, 8⟩, 1777178226954151405860760140032963052439837018409298730836755, leaf57_low10, leaf57_high10⟩, ⟨⟨4803, 8⟩, 1919367972374501029950472777929215143568969301507723562971729, leaf57_low11, leaf57_high11⟩] }

def tree57 : ProofTree 45 := .leaf leaf57_data

theorem checked57 : CheckTree geSystem56 graph tree57 := by decide +kernel

def normal58 : IVec := tab [0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1]

def beta58 : ℤ := 20

def geSystem58 : LinearSystem 46 := leSystem56.append normal58 beta58

def leSystem58 : LinearSystem 46 := leSystem56.append (fun i => -normal58 i) (-beta58)

def leaf59_low0 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf59_high0 : Dual 46 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 30, 33], coeff := tab [1, 1, 1] }

def leaf59_low1 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf59_high1 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf59_low2 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf59_high2 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf59_low3 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf59_high3 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf59_low4 : Dual 46 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 33], coeff := tab [1, 1, 1] }

def leaf59_high4 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf59_low5 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf59_high5 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf59_low6 : Dual 46 := { den := 610873, massCoeff := -610873, terms := 2, row := tab [22, 42], coeff := tab [610873, 1] }

def leaf59_high6 : Dual 46 := { den := 1, massCoeff := 1, terms := 5, row := tab [27, 29, 30, 37, 45], coeff := tab [1, 1, 1, 1, 1] }

def leaf59_low7 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf59_high7 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf59_low8 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf59_high8 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf59_low9 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf59_high9 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf59_low10 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf59_high10 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf59_data : Leaf 46 := {
  den := 5013977322543427366245752873416822233733304256467343266600543899480175949150224027383234456368217159863178107146755882009961703859090636200
  productCount := 81
  products := tab [⟨10, 56, 1420840794876054341344177087152099590907595217412787831076852251395840455885305057649059313076788854034080776778867432930859812032000⟩, ⟨11, 22, 4442260592212262927154077677457539281281079752931243698521330065760896618586933899844227826063979570617134965052054429808108294380037116000⟩, ⟨11, 42, 472380359556479646322326837041245249922217809867556742643435605309896127763115326247788707026312864019888613770646361226305696915510840000⟩, ⟨11, 56, 1461427722477247023047307725629878631573318697017534419956497177030118133281564821583863369002444606673412171548276570027758972996000⟩, ⟨12, 59, 2969271904464414944038532738952115088936104765257158469297879095362574540474929726248828295670310358685501473418215357007154872288424546000⟩, ⟨14, 14, 1262512975361382651861470647200162664360459829969764963252059909155585693985592400727003630649462079017184316660396569752320621612318540000⟩, ⟨14, 15, 313743737206520694763483024386021195761292210065348574271476652074521835304161214915022288648830734900306859869696121752921100334557284000⟩, ⟨14, 27, 1298901541281317124405321722150043470022911220396053625671023153832204268637396051856629358627095939786097360004003420861067137254837616000⟩, ⟨14, 35, 690126474734059168686073561643684422709397423910438937777670950341789258566281688712008164394340788136921539387958349645510092600441539000⟩, ⟨14, 42, 667526880466348665378607403254380299614809691881911765355093137153133497060250156220223541250296166303179935996017485628804556892519172000⟩, ⟨14, 48, 12096453804944489995433011887701024321633907728126646899330437868180348886024287003346786466329500533061424781374814626611929443674808000⟩, ⟨15, 43, 1839393072855586121623977160536422146218806678588032667663269831998265658867117675398113350256675717463557230279948883720553103570636796000⟩, ⟨15, 51, 695719727092513119569868513856986425158853530363379708389480997102688439160071492458038501045520388314185916672325163728175587931545596000⟩, ⟨16, 22, 441618011145282782443364813159044162908716315543820194910142054459271620072051010694687352528542850288103938661813721099799000924879752000⟩, ⟨16, 25, 235749064435927907370855872162310846139916794593633372397558631136228141219655671420157067204170523863660990191598953178849122626756335500⟩, ⟨16, 28, 786947549664718334568360627627007221282977203434068743910476804361553414636759388793961904306166946113850313972175440338890432305436220000⟩, ⟨16, 33, 144584390175268538503599934056290513158479024812191414947094811429558320464673403667191352964181445094449944400243149903664318355602288000⟩, ⟨16, 42, 495948031843047489546451621628411724891163241903340280129667881705248554137383797416020774039908255822620013088116652509226818098578174300⟩, ⟨16, 43, 137279768116218139720008672720330594794866166648602865626104037058117140649802354916078360881571235189091488930217827793146727304390308000⟩, ⟨16, 47, 661316320427390912879817958057228062284050387127019742655840904795782982563881733714144758911622993770906070631636298441691754177881140000⟩, ⟨16, 51, 283977634104041973981280477307020153278145401957295299951714916608042739157922376659100487945830964726595996991425736650231207329031244800⟩, ⟨16, 58, 510632859807207111258999395645173359310749671517874911309438624764800578164858390586566458383094614593361098327959807472026659711702648000⟩, ⟨16, 59, 281850952487693286861043447105294133269313137020300022649931548611995081810308497913779931407035448071376481851234770981900148916156658000⟩, ⟨17, 36, 549317167368359165142256925618292553197927676935895737923790035731830924995529480782518462806056327820130878504320398947180194538346788000⟩, ⟨17, 43, 2748363272622423460236978880911913966345672463246779064579874961353105099826904319919593805401622060665135937102636971584303087479220094000⟩, ⟨17, 47, 558178207149079623762389709773935366058350817066972587537050013030563853299251216597812079533642077380671234489504641916271393004579768000⟩, ⟨17, 54, 786947549664718334568360627627007221282977203434068743910476804361553414636759388793961904306166946113850313972175440338890432305436220000⟩, ⟨17, 58, 763951434127855912382324970557496477363574717229140240210515911004178023385927891017846129869599445661986987309190678909923106187529052000⟩, ⟨18, 43, 169840268555873778161208569707507680957727333322673620345753651570393749786321855885723989361932685319500873568831804481303136010712492000⟩, ⟨19, 25, 492026084790370622267507719516325075736739952427469149230008394502690873263543954302019171944696903691743794436808756623100653469473674000⟩, ⟨19, 47, 866361187718347442305560401750222410649375991387998479933473802772538552222649665696163074513312111987963255277200413832369909944499871200⟩, ⟨19, 56, 2187480865780475255854408082437187356613148457300082781289162418964818302944544686442477582512573911457329844825635463464624572891500⟩, ⟨19, 58, 578995321319643615477830229122441945699730608417766700664201488270229997007066065952455440545806027598254970800412481291514929972751390300⟩, ⟨20, 43, 398184417725560421981327837498806340836062028475909749866987934925200993320310438014033926083920507620168237683249122641096135145918288000⟩, ⟨22, 25, 480721803608147085143246864693858696971654321708958812369937509444897091786502296441766595976600774534761168231780455292731919752060140400⟩, ⟨22, 33, 5013980102149491103106983427452074581317254753308495139772466496360754613257066962887242990293577970953960571879860662730644754403207916⟩, ⟨22, 44, 909089837209810102376440509858814080294620806039197166207002293621894141873666255474674461280565043548137900061899422810298212095421240000⟩, ⟨25, 27, 876279873074730089374436607279628339444277200940160991335622376302965387425485332707284452285020348594849365716335524303494274554438612000⟩, ⟨25, 28, 730808253165008208944617356345993126554479463409983448762780287809235463275744867847950499218962568643479677777166002806114254444067060000⟩, ⟨25, 42, 14703753965247774495914907411882916660754412766300572257397262452670834642982601064185463314643923668486687894075837720617726552502076000⟩, ⟨25, 43, 743871513015045755667797826612005358711832374242629806756542818290325934063815926020361299558533679000302281705428686054189806644698464000⟩, ⟨25, 51, 930155319303350823014546395552063305721398849995392207908319756392012781611293341171661685478490612986158763334603126478299821929923730000⟩, ⟨27, 41, 794240382560318094996472590339929917514694449069341363735509240264041948436194874509078361609004269105853668174934824807548253122059874625⟩, ⟨27, 44, 48679418467470787408805664344194898847740337410762088735655014527774316633563756921235368837801727873339423027959812259520822858283572000⟩, ⟨27, 45, 730808253165008208944617356345993126554479463409983448762780287809235463275744867847950499218962568643479677777166002806114254444067060000⟩, ⟨27, 51, 206999178529107430862214912142516840513097673301726863568588066363517392290429370027454985837808264855897454802379568644843132062517758000⟩, ⟨27, 58, 14703753965247774495914907411882916660754412766300572257397262452670834642982601064185463314643923668486687894075837720617726552502076000⟩, ⟨30, 59, 700711504958779812546007000730879988072287154965472923260127305392030924212944140776167498643512449356919955697496055350555943938336510000⟩, ⟨33, 33, 1071005296282528529183949920661003997679938664489523424843999406740543049848466570831523264036456392363674155568609855165615048971568278000⟩, ⟨33, 41, 838350370777406872545219093979125010381020087369909155203113369166428424081567466463461850467093422796160610089237152610911663115648912000⟩, ⟨33, 43, 1000428143167962215377898700400709095918082707566866208526029324539513022007608402276203146823630079210412439961861218419691810500758132000⟩, ⟨33, 44, 242723794709864714534916210180944136025039994973440290307104187237380928719221775520129328714073622383663374848955910367320285482866220000⟩, ⟨33, 51, 1488711431754599496171907193424012642908923620341002119884936608183121916050198029360820365289067093513646250558153403423588109977199500000⟩, ⟨33, 59, 356106541345844538572939163881539387877645934183841984358839950025621776509734869523241689651532526346161972434649194796210564943409653125⟩, ⟨36, 51, 1002796020429898220621396685490414916263450950661699027954493299272150922651413392577448598058715594190792114375972132546128950880641583200⟩, ⟨36, 58, 543233211565386956376472675203400359370611660694693744906855025134975904549644863974084856980748796354912291100308689486383678247919164000⟩, ⟨36, 59, 820003560147105870354804785409538602736723094237845883165514111840941129254988804833348086998609003767598321806587093053052634450950528000⟩, ⟨40, 59, 158049372785147002163154912387076263976304769397767781579784269993980308461364067308402224694036696910505278896212999151292062910535901700⟩, ⟨41, 43, 46859627122892440215953116144411911974927614516901823736191275666922940310813709933525635423304467018261313755886548249819109854235588000⟩, ⟨41, 47, 3348115253396119876039848410706014943733635254660247843878564229051353570726124235566318031644840191933309183619122642978088490685366506000⟩, ⟨41, 51, 144876309484218964034498264863564969058161883575496718862772273136051954905669020284430387910492830819021473810598988998498529335771083000⟩, ⟨41, 58, 2080124177513369957640329611118630941168104336845551362040739478895610359824215618387004862189362752814683642658266518186902621083493013800⟩, ⟨41, 59, 367691874157629347561178784679818802629932015242622976916647543066455338305518243945064485954862384536623775271189781933580615322901913840⟩, ⟨42, 42, 763951434127855912382324970557496477363574717229140240210515911004178023385927891017846129869599445661986987309190678909923106187529052000⟩, ⟨42, 44, 285908052287299387083185961016274580138470703990135942500225122284562565064288929245946273997733062757670402198006838212729479131756312000⟩, ⟨42, 58, 170244669404856762537038867744813047120301092390540360715165894180923760143449152080508798137021815005008518869962410235104038758487892000⟩, ⟨42, 59, 1967136736241540757266161639678837520103819711475014317373858536920296057708524796648977338374766578574857687492688696587539092435476852000⟩, ⟨43, 43, 54964459097862874455496773260741377870712902289618095320282823955233607209882585464050166763266993591456327828159252088399272581764764000⟩, ⟨43, 44, 960762654304094103589362093883032255102707497639951164507298969362539806133090675523304046044278413595968492815302641960363066711991936000⟩, ⟨43, 54, 398184417725560421981327837498806340836062028475909749866987934925200993320310438014033926083920507620168237683249122641096135145918288000⟩, ⟨44, 51, 1253495025537372775776745856863018645329313688327123784943116624090188653314266740721810747573394492738490142969965165682661188600801979000⟩, ⟨44, 56, 3506436965064176184035974519557198978443807224335222377114109874172880008476801091657497378729340665176710600616306993888502061778000⟩, ⟨45, 51, 288518295147015817752656900179979408256202839614952286425476299168503764681977414660696719503674004549450297293242370950285934545752244000⟩, ⟨45, 59, 730808253165008208944617356345993126554479463409983448762780287809235463275744867847950499218962568643479677777166002806114254444067060000⟩, ⟨46, 51, 1044579187947810646480621547385848871107761406939269820785930520075157211095222283934842289644495410615408452474970971402217657167334982500⟩, ⟨46, 59, 46330411621504537913719559391240935556319602443302316486603899863703071375065300478424216542753800552962674688828281277798565492432106000⟩, ⟨51, 54, 442258757728057676786872384370131706659778367984133930277366275576435791528315650059797843246407903079016009417095402045985075773000903360⟩, ⟨51, 56, 944987658598691569541203305291332684331017789541605393407404817694396355836546435340194670601030415871762194259793615446408612648750⟩, ⟨51, 58, 1267371354233358452261359279632719958746243360153623310237689870851334653166454195416148135922915464982827672227935259767709098437711226000⟩, ⟨54, 58, 730808253165008208944617356345993126554479463409983448762780287809235463275744867847950499218962568643479677777166002806114254444067060000⟩, ⟨56, 59, 2489395565112671032413568499207670156296615320802842630813267457357855218148267905922176601929924145797363146056995312787766189300000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨7104, 0⟩, 781819062319701576644259013816625031365190496327742154526376863478932098201166369213088146682374915574006738656524665193824761962355873500, leaf59_low0, leaf59_high0⟩, ⟨⟨7104, 4⟩, 604674227900632331537981992851744319838687072704226201488034913648628891460030487520019698936151879101171338978040826988861106987793484000, leaf59_low1, leaf59_high1⟩, ⟨⟨11576, 2⟩, 980241784676284592821953507443052643060293749349238669194271131641462407090049423540239546545284274598265648135682101883326742642841686000, leaf59_low2, leaf59_high2⟩, ⟨⟨11326, 8⟩, 134256933734177928610485653052269762218587665897034885308016610613161297574339589119534827752454199016274948371654353481974009901630696000, leaf59_low3, leaf59_high3⟩, ⟨⟨9278, 0⟩, 458316279903975420759322068322858736866293853136059884805527102043944663003388205017115447010381898624676469093223095313587271883291400000, leaf59_low4, leaf59_high4⟩, ⟨⟨9263, 4⟩, 166301164250397714862586515006702307838051567273913603309202868867686720174363746696094294868775388754691892931338662113785895668431440000, leaf59_low5, leaf59_high5⟩, ⟨⟨3384, 6⟩, 373748516788666194612332480257322073148648576794784614776617342045239736079941918105127057762709367100925960059851998942077877335101507500, leaf59_low6, leaf59_high6⟩, ⟨⟨2416, 3⟩, 76922986225445470201083427757284268332621760511008990986746347921852581235464067770933992877586272915611668466776105007025233331151028000, leaf59_low7, leaf59_high7⟩, ⟨⟨2544, 3⟩, 132553496953377351001678872219997373988846964742638377258352562547468225407945448444145504341094590036713900176134247405522792357785956400, leaf59_low8, leaf59_high8⟩, ⟨⟨13959, 3⟩, 758872664109112166956732626857611287983152070771015480614211145395141238763231756545096236368757746955194032500735667872746233098863900800, leaf59_low9, leaf59_high9⟩, ⟨⟨13831, 3⟩, 546270205681656618237336715831354429092930478959680404333187011276658090160303015411839703222646627185645509776794157807229778689843664000, leaf59_low10, leaf59_high10⟩] }

def tree59 : ProofTree 46 := .leaf leaf59_data

theorem checked59 : CheckTree geSystem58 graph tree59 := by decide +kernel

def normal60 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1]

def beta60 : ℤ := 20

def geSystem60 : LinearSystem 47 := leSystem58.append normal60 beta60

def leSystem60 : LinearSystem 47 := leSystem58.append (fun i => -normal60 i) (-beta60)

def leaf61_low0 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf61_high0 : Dual 47 := { den := 1, massCoeff := 1, terms := 3, row := tab [30, 38, 46], coeff := tab [1, 1, 1] }

def leaf61_low1 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf61_high1 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf61_low2 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf61_high2 : Dual 47 := { den := 1, massCoeff := 1, terms := 3, row := tab [30, 38, 46], coeff := tab [1, 1, 1] }

def leaf61_low3 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf61_high3 : Dual 47 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 35], coeff := tab [1, 1, 1] }

def leaf61_low4 : Dual 47 := { den := 5, massCoeff := 1, terms := 9, row := tab [0, 3, 5, 8, 28, 30, 37, 45, 46], coeff := tab [1, 1, 4, 1, 1, 2, 1, 1, 4] }

def leaf61_high4 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf61_low5 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf61_high5 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf61_low6 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf61_high6 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf61_low7 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf61_high7 : Dual 47 := { den := 610873, massCoeff := 610873, terms := 4, row := tab [30, 37, 42, 46], coeff := tab [610873, 610873, 1, 610873] }

def leaf61_low8 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf61_high8 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf61_low9 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf61_high9 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf61_low10 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf61_high10 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf61_low11 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf61_high11 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf61_data : Leaf 47 := {
  den := 7342097436396035609119419615374910406176686157772362183752271682173932159854829884122013576907499165530104135800
  productCount := 81
  products := tab [⟨4, 51, 1110500435133796948322998425607725342416035987862310192789106678603048453432815492302777288045456500364002284000⟩, ⟨4, 52, 404061087300529527457508161638486632001292260022828311082040949670071582027860122007400371167638023052631375200⟩, ⟨7, 44, 1683466375235555173299024208587250823724535420917019022304758214141705727185277370067995304538281162938469045000⟩, ⟨7, 57, 1588590272271317896354528355605102274480635666832067393331818274863590791367053145653343059398961860019211481000⟩, ⟨8, 60, 2197949195561292745677279521480753366401312487913520788028221819589491447056939905559907409730440481153936244000⟩, ⟨9, 14, 848748392707731332004376797331835200422084300261469175518885666226846865591082819036923913431023068050249612000⟩, ⟨9, 27, 885798885868607156343794057177685853099544508268101198287334341339270806796605743139934104551309359783351727000⟩, ⟨9, 56, 1572022170587616108676490783945808976585121816140023456415442526333020442725095791559568536595070980343000⟩, ⟨10, 15, 92256573118803064116207967438336623422080265728619208302220561615386028433892720999774213210028959930801289600⟩, ⟨13, 51, 604468895660430718786834498836691849078238421118488136056466882538560900824810825091392121525884191112872238000⟩, ⟨14, 35, 255623870392041372043458246335429812479941935505313376968918674108395523658706620565138414745389719730895256000⟩, ⟨15, 15, 1300242096487478497753042390146970341681731281347546344651789171900834282854310764284993848868988041230456316000⟩, ⟨15, 23, 144260213653971182212047015612600657703692383802636636904842475914441527570922390773948905437433253873180748000⟩, ⟨15, 44, 1335595472902068982228402697785065078862955136727007809973227401844853596728687293837183553133966153169066743200⟩, ⟨16, 34, 513643849308562327135334825569751399608186938993186847320490678266732569144118081423640038225246969985102516000⟩, ⟨16, 42, 842389049537380031395226232472130652170715791891000168399653829766092736479963477526621929698055292846411735000⟩, ⟨16, 46, 62221064497497829259165684253962906333394529499174677915692539790037893470598551239254501140944672834685898000⟩, ⟨16, 49, 1473355744749046131852127334991260658715200955248394110913966172023744827226437891564499521411472398670667643000⟩, ⟨17, 34, 1975915390982863076473788443305734220955673302225915409164060541207718939958667873631849738781840743560421860000⟩, ⟨17, 41, 335000103910482609243264672637305989992724919280727543454831316892371319978583834809066059374819987581426736000⟩, ⟨17, 51, 732146177471961816760238908258007344467948550764164960081000138147384089180722840284373891234318074450840524500⟩, ⟨18, 51, 1037227028757481472614951668895526955224699926666362945678345870162892028389796232565574529614940459363280560000⟩, ⟨19, 23, 2390446477903870091538179311338295843320180528665966695737769203096339535196018759238335718252106965648862872000⟩, ⟨19, 35, 2505043799836410921643985887270659232313724536694044945220788762455936379996982300846843394980883618323066816000⟩, ⟨20, 44, 950716199862747027700984263649779249982073975220251172243911473048652992507230529381514368902225349232491164000⟩, ⟨20, 51, 1328269049230060497546804763860239479077279799251612141374029061671663634687165083862489963102844540029348814000⟩, ⟨22, 34, 1949865358908472957570838065899598225359294796567578923010456705944859625547478533589490235754587485094845288800⟩, ⟨22, 42, 1966898190188796410405282509606868315136222161550597487159049652503897254127837229154184209891048573984815156000⟩, ⟨22, 49, 3307533670110733356875693152529484113383013661690621725285540754975986041159608732470142426264884828422280184000⟩, ⟨22, 51, 3912757557968165962589756465369576838191776976448099807529620166796580453186075973197728526480557800768869166000⟩, ⟨23, 23, 604468895660430718786834498836691849078238421118488136056466882538560900824810825091392121525884191112872238000⟩, ⟨23, 41, 223333402606988406162176448424870659995149946187151695636554211261580879985722556539377372916546658387617824000⟩, ⟨23, 52, 547916836619757003923996324027434548308996603052433730899382066807796375338106645241196353330706820484547460000⟩, ⟨23, 60, 3195392740871499816239811120258334239540241318931037113690283322506331419496718953675734480520673596938786084000⟩, ⟨26, 60, 2588504611391008714076629423718726697430184604801356132832162329981206466994476399324459290120344648330480144000⟩, ⟨27, 35, 223333402606988406162176448424870659995149946187151695636554211261580879985722556539377372916546658387617824000⟩, ⟨27, 44, 1240084164810720811562031358562896101025348343959422401140102790346224396944851554725517323007460315959932884000⟩, ⟨28, 42, 39346653862297662661208739238840423083282714259928252915604071249863190940678612252047326552151508009072540000⟩, ⟨28, 50, 341492353986267155934025615905470834760025789809423813676824171870905647885145537034047959750300995092694696000⟩, ⟨31, 44, 587889417227248173249412425958261623897375358791134412335102110827582231901918695872671532132413189950501990000⟩, ⟨31, 60, 160775597314702420129523008948196122934464696662100992570475613764039520354685307581723309517477475791816116000⟩, ⟨32, 41, 223333402606988406162176448424870659995149946187151695636554211261580879985722556539377372916546658387617824000⟩, ⟨32, 44, 7342085610704743852581550741967622947340554480902611994051719695224471429530629046232031134631471394492935964⟩, ⟨33, 52, 328750101971854202354397794416460728985397961831460238539629240084677825202863987144717811998424092290728476000⟩, ⟨34, 34, 341492353986267155934025615905470834760025789809423813676824171870905647885145537034047959750300995092694696000⟩, ⟨34, 36, 815787290078304872509061193551958105260061608989179110450191077247163492170069894025781237181274599388103996000⟩, ⟨34, 49, 2317391750873741797157503490701203635683641945375072923974240184364437375052252654872835478365644778822920670000⟩, ⟨35, 35, 49552883761786797655218565187633000769452561175945637755129716728174160379284335520126194384464373866094056000⟩, ⟨35, 44, 946742618222453812569726279885298748472860972537442072917195434384208158018423219119393488413005521921457532200⟩, ⟨35, 52, 71144240413805657486255336646973090575005372876963294516005035806438676642738653548759991614646040644311395000⟩, ⟨35, 56, 1572022170587616108676490783945808976585121816140023456415442526333020442725095791559568536595070980343000⟩, ⟨35, 60, 2424489329391597658484873453733856798810276557556625767506175351071009257103572208413069471249021706592682904000⟩, ⟨36, 48, 1305571628672162864799396212242808669412373932550560067775927211579112510413668262523095402525290324450942724000⟩, ⟨36, 50, 336143678562385863130239672523818881926435024426866573221644998094614354605016751514237570019272184326182610400⟩, ⟨36, 51, 723762504307276578963831729645182343386213195780033905917700010606477366528933960858238841523630818359567874500⟩, ⟨36, 52, 409409978292086088433915468882952952453934264734346393720356116834078332501707939380968278882795802666892340000⟩, ⟨37, 41, 1586480810353286360105561215601044154450471571250313144443336416556041565174960045165715270297252612880383148000⟩, ⟨37, 42, 622870465383223232456547252765015732542146721603615015402054693126148159451166833190416215027060139511595840000⟩, ⟨37, 49, 3509424568638745489284263247732951849043283902821374286464972936082137287071244072412794756176049220009202096000⟩, ⟨37, 51, 696748940607695079887841039798968300104766904820349913721234624138648819333008674795488668898700856824329637400⟩, ⟨38, 42, 144260213653971182212047015612600657703692383802636636904842475914441527570922390773948905437433253873180748000⟩, ⟨41, 41, 1838193195110940236745308191584324813599090787067320615686893431701032148295878014486039818277457175913806384000⟩, ⟨41, 42, 1441111845076344351229849835716785495862298916706091197179573080674224764060763965686039168987582195200059745000⟩, ⟨41, 46, 1627671291687335559025256065603667607145673162432955450036984111062522374329756678510769262701394774855690748000⟩, ⟨41, 49, 2257480345820136759270764164915332343004136004185573228056132205140857594712003758467894630475768503479149851000⟩, ⟨41, 51, 4136078034048275970604808018574905326519716235143349230628241497458793145100712040947403530388518907776944552000⟩, ⟨42, 49, 282387908104028609714675028537216267205405941573177384386604603662479670366562655624308889793518130557420614000⟩, ⟨42, 57, 302143440769742545373726367982206705651874669995992263129700398980430923025951812602141198956027629403001480000⟩, ⟨42, 58, 583680446039289260247068887436756635981048264172174175259341733093158816573564652210914609029280152700275244000⟩, ⟨43, 51, 182362817544502277115956443914962557007378783002980643480766255928901558184886034625633602696030067033841822000⟩, ⟨46, 51, 3018020767861805766325589367491498855757776000563333295631836701642751477042638381984801259668225020332432812125⟩, ⟨46, 52, 411156794199465655744566841550186885051071050930546271666896302932570400053715226588993743539362398091604413984⟩, ⟨47, 60, 730196492430745017032700674884211681101628915587035728370171029798280765122718298587010746722911362730991445600⟩, ⟨48, 60, 1399431082845736412169906315918661018150817095688820004235361337881711332876978959147581773312307299353015982400⟩, ⟨49, 52, 801172208334231006714924918097444197836835749544747562868835862508207794427609358465058772020046552819261742000⟩, ⟨49, 53, 341492353986267155934025615905470834760025789809423813676824171870905647885145537034047959750300995092694696000⟩, ⟨49, 60, 334076284251301685122635194050233102050656046700842738095424681065022484901083431265986938907740166864208048000⟩, ⟨52, 55, 562611924191934394833835305897902141558663178613226972724269708446319649772461995879849129090534206474554480000⟩, ⟨53, 60, 505749365107927723812030811204420583070964560442222678925177841238740312247953069692942762243022970166971836000⟩, ⟨54, 60, 164252474512410377015247220178246598374509048789767606130910955150435602450349643092439175271397570346598120000⟩, ⟨60, 60, 4098276235285622107367719056400030912416387091710725229438352157463659698811277851237275999718860110288082790250⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨6624, 4⟩, 2094351654291450076355340093241571669585841697996977587108402281199660849112612160658222013646221657201967740000, leaf61_low0, leaf61_high0⟩, ⟨⟨6624, 9⟩, 635928674942930569908638253241290176541307868424635684524164698011568391534148972508286161267292797948207052000, leaf61_low1, leaf61_high1⟩, ⟨⟨2544, 12⟩, 202004471828913587478434200308103911778681922225891970206713981032630959965922068996860115873458472229435275200, leaf61_low2, leaf61_high2⟩, ⟨⟨2544, 3⟩, 99068621433797143438131869082021898839677646668850836501447492139460633981672655796234303165941892879215028000, leaf61_low3, leaf61_high3⟩, ⟨⟨5056, 0⟩, 246522582549210377531935280387234055166179201548554855274729274438193931210517471625309074593465462880784711200, leaf61_low4, leaf61_high4⟩, ⟨⟨4801, 8⟩, 919096597555470118372654095792162406799545393533660307843446715850516074147939007243019909138728587956903192000, leaf61_low5, leaf61_high5⟩, ⟨⟨2360, 6⟩, 401389646143311736815392295688434967508367443147295416531301304522522356056344184759837693009465406532643424000, leaf61_low6, leaf61_high6⟩, ⟨⟨11576, 6⟩, 302234447830215359393417249418345924539119210559244068028233441269280450412405412545696060762942095556436119000, leaf61_low7, leaf61_high7⟩, ⟨⟨11576, 2⟩, 1228888088032850744120032606456992209625794934392210234465394218491471813737041457383517267924132800780377934400, leaf61_low8, leaf61_high8⟩, ⟨⟨13959, 6⟩, 909206340606579465099978986688400711188643897102453948664194316452564371433220374566682950094176883738805652000, leaf61_low9, leaf61_high9⟩, ⟨⟨4803, 2⟩, 55833350651747101540544112106217664998787486546787923909138552815395219996430639134844343229136664596904456000, leaf61_low10, leaf61_high10⟩, ⟨⟨13831, 3⟩, 247572960529559329064920572964134809604739455625799350695105405950667108266575478903503684202536443228423552000, leaf61_low11, leaf61_high11⟩] }

def tree61 : ProofTree 47 := .leaf leaf61_data

theorem checked61 : CheckTree geSystem60 graph tree61 := by decide +kernel

def normal62 : IVec := tab [0, 0, 972323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta62 : ℤ := 3558760

def geSystem62 : LinearSystem 48 := leSystem60.append normal62 beta62

def leSystem62 : LinearSystem 48 := leSystem60.append (fun i => -normal62 i) (-beta62)

def leaf63_low0 : Dual 48 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf63_high0 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf63_low1 : Dual 48 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf63_high1 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf63_low2 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf63_high2 : Dual 48 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 35], coeff := tab [1, 1, 1] }

def leaf63_low3 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf63_high3 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf63_low4 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf63_high4 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf63_low5 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf63_high5 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf63_low6 : Dual 48 := { den := 610873, massCoeff := -610873, terms := 2, row := tab [22, 42], coeff := tab [610873, 1] }

def leaf63_high6 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf63_low7 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [46], coeff := tab [1] }

def leaf63_high7 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf63_low8 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf63_high8 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf63_low9 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf63_high9 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf63_low10 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf63_high10 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf63_low11 : Dual 48 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf63_high11 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf63_low12 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf63_high12 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf63_low13 : Dual 48 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf63_high13 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf63_low14 : Dual 48 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf63_high14 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf63_data : Leaf 48 := {
  den := 361077351361494182049171675480534949705316623645824460370902371799730
  productCount := 83
  products := tab [⟨0, 28, 5992244289760747706312185082968840576449189754035053522183614266542⟩, ⟨5, 47, 1990507971151975097685501041183073581908758110882723167351877204798⟩, ⟨5, 56, 170975713762164216073918057015463186067589290630123518787979314⟩, ⟨7, 46, 22286506607573627935744036174839951703689646716161980424185316857374⟩, ⟨10, 51, 19728273704370392898052100913745280104447660747878248808590241462010⟩, ⟨11, 27, 19486437289317308056425413655465815940619866555009604456633935478038⟩, ⟨11, 43, 60994666905342003893260268614602067950356382609881154348687191120966⟩, ⟨12, 17, 115079473772526685957502902558434159623829952033411938568542471948790⟩, ⟨12, 41, 45778439164176343997819860446954257346836577571835772047055365498210⟩, ⟨14, 14, 12545270461475118888251143970367547197355448453655670545846231422662⟩, ⟨14, 19, 14581390654583513032918510954286304631028271482501196309560749769088⟩, ⟨14, 37, 25703879523048901414036535548480306295299861488455377222535304003854⟩, ⟨14, 42, 33513258034140151043286921218811134677747884691362762641102712744876⟩, ⟨14, 53, 11130777171117124973248406829130798596673434719153865098776613657802⟩, ⟨14, 56, 85999285545779935746467020462317195930473505675538124036867192⟩, ⟨15, 15, 88154407217234818208404972064347256100055704475242892537881800316638⟩, ⟨15, 22, 23328431827811312357775735234119813168483584975222420005057586143348⟩, ⟨15, 27, 99166265383061509854894788587607681527455787730213383314471854466794⟩, ⟨15, 48, 56779129888948785579315630852580973740742882188452695081059702608546⟩, ⟨15, 61, 54030030719428859226050960628183322239251917143308345523836392⟩, ⟨16, 19, 15328224269281665658687735584121999033548620612896566272398195635916⟩, ⟨16, 48, 23766938402053935410758964476162936857837048271180919736364673012030⟩, ⟨16, 53, 84955880671161535275134937367241416140215528334634909345327695855148⟩, ⟨16, 57, 10064269538150544549132641212357550149269457801503292959047055707014⟩, ⟨17, 19, 55862336215337633500179445791142718650782205853593798704904455200060⟩, ⟨17, 27, 9421190034245107165107535711571945880938853612170231678645878834706⟩, ⟨17, 51, 40654482919168699523374638480048948450724671314365164363615961296796⟩, ⟨17, 61, 71702250293570674963456978989809994017352538602380244430804682⟩, ⟨18, 46, 6699936646085838600189608586992419919923959207395587077454958735640⟩, ⟨19, 26, 12373448201081229050993540862962186536608074381546173685911237187086⟩, ⟨19, 44, 64171610659590015155458991095699524542386323598247065978447697724824⟩, ⟨19, 47, 4189610343274935805074137144032529853409016617799931187988909602426⟩, ⟨19, 56, 114128054623785172028381316873243739390895116319565877695843982⟩, ⟨20, 43, 22703555069763378117357455311814717697973711805083675945021870465234⟩, ⟨20, 44, 32454016353725334632745143844959837076195134705314241003414754447150⟩, ⟨21, 43, 2951395534878437221034800343940494293245345447686747821055390836270⟩, ⟨22, 22, 38832946340130141778496920396288710382761984281624325937140429467168⟩, ⟨22, 33, 29738418615435633667213456101875027362686286747247952804805343961786⟩, ⟨22, 46, 162439387994793479853623202481007102740885474592167557221733913921494⟩, ⟨22, 47, 58189853792237318411594576252690632770278834715887078733599207839442⟩, ⟨22, 56, 85999285545779935746467020462317195930473505675538124036867192⟩, ⟨22, 58, 96747438208685399740618788630995293193328133443234283924331664566598⟩, ⟨22, 61, 54030030719428859226050960628183322239251917143308345523836392⟩, ⟨23, 52, 15328224269281665658687735584121999033548620612896566272398195635916⟩, ⟨25, 26, 3952443757869347753200588848720756515847539839871787055614591425232⟩, ⟨25, 28, 11130777171117124973248406829130798596673434719153865098776613657802⟩, ⟨25, 34, 23623439225009098178791967159677113758732636392224171210347118478660⟩, ⟨25, 37, 59217137557189052457323456767291440973047746179818139863638016748730⟩, ⟨25, 43, 27905130483048780527695635329691488107849966117904035212404300263750⟩, ⟨25, 49, 55060638591974484478796347148247046783434322074991000439287837546936⟩, ⟨27, 39, 11046889798885999397464636415396771695496405589688251800100077097586⟩, ⟨27, 40, 55281908034071041370795773018528426129768713062727655015210706041908⟩, ⟨27, 44, 4622371174010561944545090009457020744229548378142680430334436567832⟩, ⟨27, 45, 12346920087521948450149163045307904509875629148505643094367441130168⟩, ⟨27, 46, 50357494059769937725547568349017594523385893850186279262511410631270⟩, ⟨27, 56, 41679021418088113979156840957194822224175350157825764150063790⟩, ⟨27, 61, 26185319951016010575487237169175749865578278696442949538005290⟩, ⟨28, 28, 13616119231045333128738674896793574476542714043938482273045860716370⟩, ⟨28, 33, 11130777171117124973248406829130798596673434719153865098776613657802⟩, ⟨28, 40, 7623874941284585422426489813824733900093524289903428750862246449828⟩, ⟨30, 43, 78359637319696408509480183853514908776434594975582933467581297895666⟩, ⟨30, 46, 4078174850748067019991266042656363318848654334227078135381233312230⟩, ⟨33, 43, 3406279396432156994620024220192129621275200802516012324188695885416⟩, ⟨33, 51, 76122391763864205024217407648976960369463262339612351324559136647756⟩, ⟨35, 47, 11220496400732066065039678744205793618146620421173411472459348736756⟩, ⟨36, 48, 8900714972350312586295238932342721745700610965324304175296925410432⟩, ⟨37, 49, 7375330800481712458669719727692718664425091192187109672623674829318⟩, ⟨39, 47, 4158213020035642397737678071343816907071245942113038184235739842122⟩, ⟨40, 46, 7593667842875162979204292164516641755221081964994253090319558434660⟩, ⟨41, 47, 20095775058601501661204113324480588063646116132783386570936542057420⟩, ⟨41, 58, 10625767239336682013904377416903200206530774123517680449733538680772⟩, ⟨42, 48, 5139855563849440903884436542846718542886638588961917206347760296376⟩, ⟨43, 43, 46144657146109656015673326047430426001678143054286121884776128066692⟩, ⟨43, 59, 15566792689436198208687664533715882482809007721745782004900506873712⟩, ⟨44, 52, 145710703155094464815783379839325010166164104321227654904900356965906⟩, ⟨44, 61, 23741572793052305341340846907458939105209449943957974943794762⟩, ⟨46, 55, 31261280250824278780505857251799777260867120979363452514188076081738⟩, ⟨46, 58, 35989175471477018797370359438645338412257237185839607201502934162390⟩, ⟨48, 61, 6610467197558170558952628552219043762050275111842733430250308⟩, ⟨51, 56, 85999285545779935746467020462317195930473505675538124036867192⟩, ⟨52, 52, 34813828200939934808223600891559708553333453860869171536464750109616⟩, ⟨53, 57, 14171625925999435458525791568159144879877279025502170799904837088074⟩, ⟨58, 61, 51473943843022348061046874467861314141254359413228303012994576⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨6624, 9⟩, 11272907971537976500544181180835100503036672115860168357987710558641, leaf63_low0, leaf63_high0⟩, ⟨⟨7104, 4⟩, 22137737591492457817540943575598977790317461134458915113885326752502, leaf63_low1, leaf63_high1⟩, ⟨⟨2544, 3⟩, 47034761875610093441692969179375351572404773494896900648956033518788, leaf63_low2, leaf63_high2⟩, ⟨⟨13959, 6⟩, 46566917067703708410726420018925742250255357708047017574095366539011, leaf63_low3, leaf63_high3⟩, ⟨⟨13831, 3⟩, 10504975010653249537058482099841728239510202521809068635315202455607, leaf63_low4, leaf63_high4⟩, ⟨⟨2360, 6⟩, 8820426642802533288746672239153148844558407727916436941254430546721, leaf63_low5, leaf63_high5⟩, ⟨⟨3384, 6⟩, 20394406560006703054738606245083235835048644644929032148020056612293, leaf63_low6, leaf63_high6⟩, ⟨⟨13479, 9⟩, 2811631227380311015342428033994199191585007219759188628688043973549, leaf63_low7, leaf63_high7⟩, ⟨⟨9247, 9⟩, 15033016022844907267538886471472506110993440975528207102309944596194, leaf63_low8, leaf63_high8⟩, ⟨⟨9247, 5⟩, 35492153259607348025405232062911095056004751891697911897478811533174, leaf63_low9, leaf63_high9⟩, ⟨⟨4801, 8⟩, 35040825210304003698054003434506431501323534247564392116174052174701, leaf63_low10, leaf63_high10⟩, ⟨⟨4803, 2⟩, 30947526007327132657278153519768015510783166316629311245028807138876, leaf63_low11, leaf63_high11⟩, ⟨⟨11326, 8⟩, 19102414939796305605855239056981709194880453937362683759953934123874, leaf63_low12, leaf63_high12⟩, ⟨⟨11576, 2⟩, 42023779395905067435017225129611348426404753174644899665279302373577, leaf63_low13, leaf63_high13⟩, ⟨⟨4803, 8⟩, 13893872578522384293632233232476359678209996534720326536475348902222, leaf63_low14, leaf63_high14⟩] }

def tree63 : ProofTree 48 := .leaf leaf63_data

theorem checked63 : CheckTree geSystem62 graph tree63 := by decide +kernel

def leaf64_low0 : Dual 48 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf64_high0 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf64_low1 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf64_high1 : Dual 48 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 35], coeff := tab [1, 1, 1] }

def leaf64_low2 : Dual 48 := { den := 610873, massCoeff := -610873, terms := 2, row := tab [22, 42], coeff := tab [610873, 1] }

def leaf64_high2 : Dual 48 := { den := 1, massCoeff := 1, terms := 3, row := tab [29, 35, 37], coeff := tab [1, 1, 1] }

def leaf64_low3 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf64_high3 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf64_low4 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf64_high4 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf64_low5 : Dual 48 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf64_high5 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf64_low6 : Dual 48 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf64_high6 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf64_low7 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf64_high7 : Dual 48 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf64_low8 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf64_high8 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf64_low9 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf64_high9 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf64_low10 : Dual 48 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 33], coeff := tab [1, 1, 1] }

def leaf64_high10 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf64_low11 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [40], coeff := tab [1] }

def leaf64_high11 : Dual 48 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf64_data : Leaf 48 := {
  den := 13187717786168554425385506040124698125014532687541768687039872075560250077414450276743327759584787152964042504657656703483206000
  productCount := 86
  products := tab [⟨5, 25, 324620693448777903967178673283884484930119344846808348266039358693417100202393268816823608184952725733970111033424478675481600⟩, ⟨5, 49, 38673652995180652048875758364099141349812605232849235039025949990967946321766060251271141004439016079010368799803136205840000⟩, ⟨5, 61, 1747936426084934771555983091780753884180022711032840834162415065196113931685390143505879548858726520653497696023036240000⟩, ⟨6, 46, 289385610343248327400208260862397023203770183983733931154090729242760150062870174983649572343560913418801725157147605402320000⟩, ⟨7, 32, 290638361903175809337005699221108698628894730234745766353891987810910626902969180070158877851541696593774892798520538759040000⟩, ⟨7, 44, 110821140095433633182072551278637035296521835163038564271494528965714871392623752484734950273224407419685174459940079379760000⟩, ⟨10, 27, 413476233920421525783277291156762932022171401491138933692820346520596244585350337240900532290033638904138909989974454583560000⟩, ⟨10, 41, 763219076538807403758634246154489514955992234898073127021853976739654100829146354595408802891102682054547830028954759335440000⟩, ⟨10, 43, 1373720382432979411319441000224771583363135248375165536282067598637507259971065265175360321095177550306514141743007233978275000⟩, ⟨12, 22, 1217913135594260534364595311021788832349654107650363211387737853683815960355299421246380059568365204773913836489038448133120000⟩, ⟨12, 41, 792096726309089919782927413406738683262705593162160781299839188592670150322620561753379523396502798237855151066147058411920000⟩, ⟨14, 19, 1358002757920016260160179661549430947397881984663779202914995886982615872557208683193948875773722429593624963919860698120400000⟩, ⟨14, 22, 383642637712192068324847522971863482190141043909864411587137423910402027511919317692609718764035039503782858494047111161932800⟩, ⟨14, 36, 959402249827422365685981975989285603966559561873851738286267679245726402031579982978204791452908217624672761878223547873360000⟩, ⟨14, 42, 1755553204387194135871490096133893397269182426038550206111268496661351130953438038562760793731856294321423823313747263870000000⟩, ⟨14, 46, 506706972205814852628242747100097748848201960169120715506267199173875276478710423393297720056138291558964973617643113200480000⟩, ⟨14, 48, 1338165266652361120673526056689542201205501159593690663578296437261007072065931811253174524549184719592698481603776458510602000⟩, ⟨14, 56, 1570542894885552914740022845974999065217417633245947583681497920591884732230070706968886808637651717500483344129178320000⟩, ⟨15, 15, 3769808391511165164864584329603786411315484493033553567971651905588986823752090838033887501019464170149069901513408016213200000⟩, ⟨15, 27, 869316460804712917794294220619098090341439865451437152833757223710018619493611006517703473882390057080363507369487887757360000⟩, ⟨15, 45, 1133319315507208014338538825185436556274586579909511567432705768875943489476128843769672264903521479002874166937980968032076875⟩, ⟨16, 19, 912357687955488212800836286941735089327969070618977865606203386264910482093990515739107232123589618316779203572714238415760000⟩, ⟨16, 22, 2397766485701200427030297018574146763688381524436652572419608899440012671949495735578810742275218996898642865587794444762080000⟩, ⟨16, 28, 912357687955488212800836286941735089327969070618977865606203386264910482093990515739107232123589618316779203572714238415760000⟩, ⟨16, 36, 474478659075263999846206923252238565936219412772120667769806205497653301221752066193902231540175611026503932132187895418528000⟩, ⟨16, 43, 107592085896848737110333840577045047088581222250362615429085014718462107074656859929818430743118801142887820891760007136760000⟩, ⟨17, 17, 2347413389501475218062660781184089681650925512423482868398797112551772405838556325131655716687439397963771365410450761422076320⟩, ⟨17, 25, 714196188751050253139376882736505931501640088827793870752188293095167502413168440131471965425805154617794757823064718118680000⟩, ⟨17, 27, 425839456592745989058862033571190545317008222301564937180475445309225257581343339517528446660381981285732738994401435194880000⟩, ⟨17, 36, 2588863646893829655694624381631650071197103206333869010657748870452429789260906889001618645392790980711873630882123700007380000⟩, ⟨17, 54, 346134269589412135135607181158997564311971086204766119378158765011025451331292035319775828937367571730775216817135681002400000⟩, ⟨17, 58, 1051877321405824234953171965886396526689486418755841039210268904099576987634987117334275903010021667091845114248931253446222000⟩, ⟨18, 46, 2165593173665580227130987397862833571960910833225629022089057867840781546862653283266253190220257248048321274412532355263600000⟩, ⟨19, 19, 1385204861514412679709892918554624979236910655596308399286354980491068413912945553565893880049670996064703649037321763908640000⟩, ⟨19, 27, 921200727043292075825978082503670355902337754792758065506798272027504868451184942529359274146177886676133012698251909844255000⟩, ⟨19, 42, 122391792773611158688321425542067816243954509367996186991256138718515728034545025946018181740266398913619821445316653792960000⟩, ⟨19, 56, 5581367941369633810191848035431449757771001416272059941246947095560229966551891624443461074466488943639791284059898448000⟩, ⟨20, 43, 1247486617560759681630627502906819600027063360686636811326418143627574160406156565132219102399945018656726355745001163828920000⟩, ⟨20, 46, 680977761367280473923591911446435888175982410277663923275342325974462037184648977799775594940883984635571745831294266113160000⟩, ⟨21, 27, 2832916699772899763787647218241306731913310023315896928155019403412459416118107924628298617725166148187655830083357140292976000⟩, ⟨22, 22, 1560321308101349993471365067832095504925772732625443994794102719544581624977373789250375136042577094682620840860316749037440000⟩, ⟨22, 25, 1560321308101349993471365067832095504925772732625443994794102719544581624977373789250375136042577094682620840860316749037440000⟩, ⟨22, 45, 2832916699772899763787647218241306731913310023315896928155019403412459416118107924628298617725166148187655830083357140292976000⟩, ⟨22, 47, 1933775615271040248241982331085639998118875003481963793381679773466644835190038027131468759695519166969939137992079413984802500⟩, ⟨23, 25, 110012226664080103012860342875143334308955982351629523656374130944067317586838177649079950636193572329030538150013509457280000⟩, ⟨25, 34, 567976987191670626052937113417294522757947709691589303830216912922533284337969380164025155639890368040593733975036099970560000⟩, ⟨25, 36, 676293111351620633264955569341426010271081968430850725554248663944618958754985976701715850385318178612437731319634330573920000⟩, ⟨25, 37, 1778426387216139320878280465021281053980490446029259947385913239729884917472914368193827469633590853508848183501320568469800000⟩, ⟨25, 48, 13187715671356602348666633602157807200286098384401589148307848946920069695722226545683459082513704482942535760732869446191440⟩, ⟨25, 50, 1275227222937784661073896173793561545310684041887889516699579733074818060199554925408070335809108216510952750448225583240210000⟩, ⟨25, 61, 582315633716663127174013796025417249248352485784179578184313091623043594188434586881150787409922433184354025132830080000⟩, ⟨27, 41, 1347015439248944556206476578803598099534988632344149138706897256522313543879370750959430746484101611107804311639930651835040000⟩, ⟨27, 43, 425839456592745989058862033571190545317008222301564937180475445309225257581343339517528446660381981285732738994401435194880000⟩, ⟨27, 44, 1788396224583555805046924432590758533372131354406426685743610985555413178198355773793512567090367792200281764654250411440040000⟩, ⟨27, 49, 425839456592745989058862033571190545317008222301564937180475445309225257581343339517528446660381981285732738994401435194880000⟩, ⟨28, 33, 1699558789620182031883628147749537958927572222459584898395301903436681086398133600504067320584963546741370840290206665985520000⟩, ⟨28, 46, 1210535455794072569802012803653794397434469074162132913181606004846874648095452760672887712757737452537921749095349787177400000⟩, ⟨28, 47, 1036469897645399977764906053530499842008007732383165227788414188175724195320464547540788924789081220996517805393689842720320000⟩, ⟨30, 58, 716480308121241553747592997061205145007054581155943722828270231411616689750613326760391664924343876832192095659510733918720000⟩, ⟨32, 43, 476862536744814798143805953195232429935532235844945243517366109053219477775491982325212360839024226939318624764654880223880000⟩, ⟨32, 48, 107592085896848737110333840577045047088581222250362615429085014718462107074656859929818430743118801142887820891760007136760000⟩, ⟨33, 43, 110012226664080103012860342875143334308955982351629523656374130944067317586838177649079950636193572329030538150013509457280000⟩, ⟨33, 51, 1434932793256417872134711428214061923347192052188773948779610507177831417669257810670220936439314995553332906608239680673680000⟩, ⟨36, 37, 2557233327298315519533113246572267101337528693129154306002002760540590437792290724403363059269484362878280171552367312482635000⟩, ⟨36, 42, 1723622412973659273533936914567737719186328968174067882605585120722075978468254533326409545738873230293401330430131872906480000⟩, ⟨36, 52, 366891626096474253904172186767914265232070743306381150957559939790666544857805375304949402604708934610456945429971638379360000⟩, ⟨37, 49, 2361195776701778935106094875717909777239553424262883998702333697392850674963528625553404477638395364983080010210792274848600000⟩, ⟨41, 47, 2743246198812728351153937142433589665708367793701857284667090716057800757316264682212780610675560665344916789923440400066540000⟩, ⟨42, 48, 318202254804850995008042097639196420382238298819341293122709492016838142792225305391826090462797159105852069293822587173520000⟩, ⟨42, 61, 5189637480180085500656750298557114974546374554694551117509786381985217446368113678878111922577259618980710652193669640000⟩, ⟨43, 47, 110012226664080103012860342875143334308955982351629523656374130944067317586838177649079950636193572329030538150013509457280000⟩, ⟨43, 51, 1645684586307569264420456807014633613526427117109135913954099194050733823749485268769942617379450475105813906061100065797920000⟩, ⟨44, 52, 299235039544558238057265592269382983474887159451575766736320721648105309141185043175961794416842565253153161507715027952480000⟩, ⟨44, 56, 4858282952509116809848377763497700655927795984249839233090636674662378125915056831735496797731022604742167396478406640000⟩, ⟨45, 46, 776535542069728869261588577588987632098064676441920985382594151189202073453694558019939722625172446711337131088839013075232000⟩, ⟨45, 51, 566198883922287041803218616192821776040905834035130839998905858186192616632081282820041177066778010001110658779228741875840000⟩, ⟨45, 58, 2265790655469704312991077995432462759719936656579285378361533718246555184347337276881828875287848403962349251072416869870340000⟩, ⟨46, 48, 1230580000437630079191287738926078432375063612852403341988290725995651915619492368181971298523829345220143305822662778804800000⟩, ⟨46, 58, 455210490178806578532655373069406542954037913776298508672555192076428801679751982287550871883721779106645904431388386975136000⟩, ⟨46, 61, 1830602674705399575149801038732254941527668422846073735304366666866101769255973555589057357762583354627092484939556320000⟩, ⟨47, 61, 682030253661668870284383015573388698214879892397508614524826895312399059174225576139465941292116769838208171531766126080⟩, ⟨49, 49, 443107246557581838915198889032502321929612905715893395383143724616514341776266811934964225172460470626869201560624413392032384⟩, ⟨49, 56, 765945294311876704916864078449732834385304659684770579297395486919541637489517768112824660877495259540481609532430960000⟩, ⟨49, 61, 1747936426084934771555983091780753884180022711032840834162415065196113931685390143505879548858726520653497696023036240000⟩, ⟨51, 51, 66436854767539558431569942580140086651315357100259894953691934241410930457038924663392740969842339964446023983540904011040000⟩, ⟨51, 58, 282227378180783318745783987594816885609235568537777199671957856840701880647751929965988423944845815782816913167434949237560000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨6624, 9⟩, 1693237567680353881804110981017792529419449669108352186943229988246527467105076000927258943927685513859288542118788175807296000, leaf64_low0, leaf64_high0⟩, ⟨⟨2544, 3⟩, 1844996718012176727611512000301883002473115954022120136320441154374462305362598604323111672127829702601449650224184898189800000, leaf64_low1, leaf64_high1⟩, ⟨⟨3384, 6⟩, 457906794144326470439813666741590527787711749458388512094022532879169086657021755058453440365059183435504713914335744659425000, leaf64_low2, leaf64_high2⟩, ⟨⟨13959, 6⟩, 1701024195290924071059899116800064986703569211901074542317968922138965511477214728356272258469158984031718380732210696682664000, leaf64_low3, leaf64_high3⟩, ⟨⟨13959, 3⟩, 361954010073033238686554382875452942251289096469256026743532846991839621720299773926872981978299765044962198683599042079240000, leaf64_low4, leaf64_high4⟩, ⟨⟨11576, 2⟩, 2036338449253593009720583129744955523573588721120833618488711969745010761839461451907004711270498486336715080701398958603090000, leaf64_low5, leaf64_high5⟩, ⟨⟨4803, 2⟩, 1765957606099588219475877501800829473904401943483582132170813465894264192515719321452212663317169930761203492797922042470560000, leaf64_low6, leaf64_high6⟩, ⟨⟨4801, 8⟩, 1453645931956352758887117567510576475486081299189720622029387895285507682369381789694654012504351516869802237262600382137011000, leaf64_low7, leaf64_high7⟩, ⟨⟨9247, 5⟩, 514970221462142366756082466637741197973820480205834550782819228827099495758253328609031509164372161473138068755273340004080000, leaf64_low8, leaf64_high8⟩, ⟨⟨9247, 9⟩, 343174757247197830634447714554292380676589920783684475978271162187511107323626713084699678727122421489210967751412959566320000, leaf64_low9, leaf64_high9⟩, ⟨⟨9278, 0⟩, 965425744608828868862857511138931713051690950541844007928832280155202759569709117546373285689143812806920626700795713484000000, leaf64_low10, leaf64_high10⟩, ⟨⟨9275, 2⟩, 49085790340036981446650001000587371713223691257077875241840628834690085716087691857382602044095674254128545015134749799720000, leaf64_low11, leaf64_high11⟩] }

def tree64 : ProofTree 48 := .leaf leaf64_data

theorem checked64 : CheckTree leSystem62 graph tree64 := by decide +kernel

def tree62 : ProofTree 47 := .split normal62 beta62 tree63 tree64

theorem checked62 : CheckTree leSystem60 graph tree62 := ⟨checked63, checked64⟩

def tree60 : ProofTree 46 := .split normal60 beta60 tree61 tree62

theorem checked60 : CheckTree leSystem58 graph tree60 := ⟨checked61, checked62⟩

def tree58 : ProofTree 45 := .split normal58 beta58 tree59 tree60

theorem checked58 : CheckTree leSystem56 graph tree58 := ⟨checked59, checked60⟩

def tree56 : ProofTree 44 := .split normal56 beta56 tree57 tree58

theorem checked56 : CheckTree leSystem54 graph tree56 := ⟨checked57, checked58⟩

def tree54 : ProofTree 43 := .split normal54 beta54 tree55 tree56

theorem checked54 : CheckTree geSystem53 graph tree54 := ⟨checked55, checked56⟩

def normal65 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0]

def beta65 : ℤ := 20

def geSystem65 : LinearSystem 44 := leSystem53.append normal65 beta65

def leSystem65 : LinearSystem 44 := leSystem53.append (fun i => -normal65 i) (-beta65)

def leaf66_low0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf66_high0 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf66_low1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf66_high1 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf66_low2 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf66_high2 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf66_low3 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf66_high3 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf66_low4 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf66_high4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf66_low5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf66_high5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf66_low6 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf66_high6 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf66_low7 : Dual 44 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 30, 32], coeff := tab [1, 1, 1] }

def leaf66_high7 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf66_low8 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf66_high8 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf66_low9 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf66_high9 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf66_low10 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf66_high10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [43], coeff := tab [1] }

def leaf66_low11 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf66_high11 : Dual 44 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 29, 39], coeff := tab [1, 1, 1] }

def leaf66_low12 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf66_high12 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf66_data : Leaf 44 := {
  den := 605955146297898763230308558129266986355558463944313455613491726008377665776251550248591787023876372019037906688961821000
  productCount := 87
  products := tab [⟨5, 22, 140027840083151735848841091095741374322298212015293928852945776278974586595079529511187255696028791158108935074387340000⟩, ⟨7, 49, 106523461908004927819255368842696406219611333889260130351145051726379754003380135235451126935883089529410724125081876000⟩, ⟨12, 15, 35170568608251287791974861716494064468709305173749387225841649823725563284698099828982054574036479130018013845006680000⟩, ⟨12, 22, 7964144404609804990227823482414365529512768963769380878303557444045632167988591781020627347761788858858092573383456000⟩, ⟨12, 34, 24488712419252273427205709044760648826369703324087767265436508627818033212916216541174566318804319162120906930955502400⟩, ⟨12, 41, 79349109380452650314343284954253445449302320141999893016669273224752265737211733389672778227749648322928396542152826000⟩, ⟨12, 51, 4161666575897866275227794665432873013075296510944050333042094749549944007196419583374446410546310226727013804658365000⟩, ⟨12, 56, 208061785852668838842085589714345489961222760211413632022830714986603054974185434875954888608624522828983598388800⟩, ⟨13, 19, 46991160879852478627714984336544897564781633746431105474806738429203939189829286267130892041368622902929024445742452800⟩, ⟨14, 14, 14157445174082460973672123908575381091209419906389105805862826998468968398313053535965406480736980584379747896220980000⟩, ⟨14, 15, 51126073884905287191173457464842844965630017636947658341422133998221062128408014581755074153561421135341364590228014025⟩, ⟨14, 19, 9987999782154879060546707197038895231380711626265720799301027398919865617271407000098671385311144544144833131180076000⟩, ⟨14, 23, 18517649850786295304103572596207934792305156359732032449637897995960090414363966798145584300101476811895004718588528000⟩, ⟨14, 35, 6665325187958022626404835936157289417741394891927991013400218950879190321925785604732513371130970459125985309540837384⟩, ⟨14, 38, 10831710944965718826965128660230754239709751760135345304254251234580464149960649582301187965703708804621140451409448000⟩, ⟨14, 43, 13689458282477832656111975222893578957635553231718930845811713335499363973255856284717085077449836636406196182172296000⟩, ⟨14, 44, 121325600690931014815105090988073527512926414415071508776340731756617798806385175967827319611030179005706217238513536000⟩, ⟨14, 52, 91262214004838392910494489812056502137519497007770614098458657821303991034169330044100644788610644719763530746777904000⟩, ⟨15, 15, 56562942972332029701250558568638722136510081505826689247543801085299410652315972260215437308661181227463979899536954000⟩, ⟨15, 27, 33185281223467934890822528171906106265723338019925457746967713751380811117830759971930271255861368688254029754306216000⟩, ⟨15, 43, 109482097612120412975038110934814981138520845848817207761429216238614799709318172639717936571262841219114841344730696700⟩, ⟨15, 45, 68181844852895133284457981858068296304234694489281544766674406031102095357102575069034124568572870560272412009822128000⟩, ⟨15, 48, 88627956573187588676261964069990362872645858144270721698362021131079388475248563774734476172148890488189732991819886000⟩, ⟨16, 16, 4916337959032286650492226395837941668996050077025993740291513148352712758197149625471151297164647213074671074712032000⟩, ⟨16, 22, 285484213430616441787252822220225407666306048504785649624792359910784742396706833590088572320691189177484251071624152000⟩, ⟨16, 46, 144944485364526852488913903353372688091331913954093365625018021102178213216801320565414791670929133777535481962010360000⟩, ⟨16, 48, 4916337959032286650492226395837941668996050077025993740291513148352712758197149625471151297164647213074671074712032000⟩, ⟨16, 56, 48038129967505574778315451052700308698279393528661037346072414865864610129648013013944899248034122904475849074000⟩, ⟨16, 57, 166171542082055965755245217244918572741475218912332185929645347805852390297318754688622217008805357706742016027333896000⟩, ⟨17, 17, 155322575847280841585372142124245194397984002358977706856095062938791591298094448450615404394326909493248810898391008000⟩, ⟨17, 45, 33028102703813338724323562862605207711316231597127456898876632880285677219376867871744872812922666654712334295418672000⟩, ⟨17, 56, 114502074710642866849873362420843768719045312944748340007134992155478319850511665891828701555345049287087314952000⟩, ⟨19, 27, 73839258021005961028011544747288382083247522215282677969372000712115287942759388266223594906316141449888142419536458000⟩, ⟨19, 55, 81644331552614503835832553527310363292877180641975096533680367904807083341180667826564139581444886084335416276843197000⟩, ⟨20, 25, 29345196567640032981553894530916195675444027963033753866707294286355311983728470653867562438344348761025875351381602000⟩, ⟨20, 43, 224170129639843810305095379018742917637042429100717186549334718078896535490777542760062108894539365217241658392629060000⟩, ⟨20, 44, 21287681677064518482871610153120121329617777686093731992153088927183452607952777111042588615451941696763726322247456000⟩, ⟨20, 46, 17124353249694524534241673353763787041628089643293257544308862917278552210481267363937287317134904341628025498820333200⟩, ⟨20, 57, 45706579462878289953794917273805863953947653059851035554272661301091626423864125424302109715827579559053582647713422500⟩, ⟨21, 27, 50738824443539331953308661788929739382601747091239281612767001236380895438463014411666036495214531382601557033541728000⟩, ⟨22, 22, 138569722153225965060664046087705114183007024287369558772248556651815026296989068831860403813062940155076561555148256000⟩, ⟨22, 27, 138569722153225965060664046087705114183007024287369558772248556651815026296989068831860403813062940155076561555148256000⟩, ⟨22, 33, 105971334011562528507863270081587561064783693756702670005140048546387453141094838395665724204691336284514238512879192000⟩, ⟨22, 43, 31803409987745462054668981111749999733070442728938179119689643412030290335657942363113449033522963014413290025433428000⟩, ⟨22, 44, 124635084079581087503889910085296440276047567105874508704917561444727250897359030603711210838733085967344861566906448000⟩, ⟨22, 47, 86967794255018874149658900315766646778075213453038600657044411215556021786579531362273610855772129093687512193696928000⟩, ⟨22, 55, 29345196567640032981553894530916195675444027963033753866707294286355311983728470653867562438344348761025875351381602000⟩, ⟨22, 57, 203535633978827417363251748715827019620062205692716352559356735017742469558736694471450891568364135045449614438983408000⟩, ⟨23, 42, 29345196567640032981553894530916195675444027963033753866707294286355311983728470653867562438344348761025875351381602000⟩, ⟨23, 57, 4926330515859588046123308156805091956941163999946778280414056874263998759738200742596092661589778609849213089091528000⟩, ⟨25, 34, 86844627856130587966186787441788787201842278722188807992185263203637658917599812439511574868155966894149645726916448000⟩, ⟨25, 44, 36691786973660080516541248468937579367874932560157232694087395923367672423309609337156018872221447950520523094358180000⟩, ⟨25, 49, 1068674873810810105243680605444490847802051449723904283052784824575788090736858362150475127646459910073109717739432000⟩, ⟨25, 51, 32609965079325858793424501678776134368287630032188373373103813276573578773786412675332583338108058908000610798754808000⟩, ⟨25, 52, 73839258021005961028011544747288382083247522215282677969372000712115287942759388266223594906316141449888142419536458000⟩, ⟨27, 28, 68921932146054520910691970042126215435499128567975779543991923662688740941929708967505523872099651451539701606626496000⟩, ⟨27, 38, 29345196567640032981553894530916195675444027963033753866707294286355311983728470653867562438344348761025875351381602000⟩, ⟨27, 43, 12025243398140163102664833802829629098861893159737780719775878632437148019912212176524530488158511402652875170064656000⟩, ⟨27, 46, 59080819955956961989535893067224919711900808684260648913503183868997255042472642912989525071099294957121478259901488000⟩, ⟨27, 49, 12025243398140163102664833802829629098861893159737780719775878632437148019912212176524530488158511402652875170064656000⟩, ⟨27, 57, 1068674873810810105243680605444490847802051449723904283052784824575788090736858362150475127646459910073109717739432000⟩, ⟨33, 41, 108431127459604195836250919535573129283831304461986456677324136043010751648553450029141365846149758665207416518846158400⟩, ⟨33, 46, 198565072392176581375342080140872081010856071966645435084153585012596756250774083507813378593805952914026279466165152000⟩, ⟨33, 49, 6732651705008103663035187814300292341152924133260596983232544394827464971642207681547993304172697433460591221758421600⟩, ⟨33, 51, 125101521300669607856397780494091937273325960538440850518888454672053587881379429930493854821478841583679497788383128000⟩, ⟨36, 48, 58688397881391394194759561702013869087031149991818788797234632271892241828277357525946658613731815363373455555705486400⟩, ⟨38, 46, 16194351539885861817545663339519634139076075866194754436283180281544904608849853666084260063488893603869573540087072000⟩, ⟨41, 47, 33771500513867015158633096431859987306104699832432576507533020115533264809523614093938487313535073942760521884061536000⟩, ⟨41, 57, 184280312131922837374829109762549238822278490451617371035901086270792984533093416438246620851324862740596594781119684000⟩, ⟨42, 42, 64182568076216204623695355359559734505068308650787240033777217066863191130575487807012191293764780772283768252981764000⟩, ⟨42, 57, 21137394887816139407203496626291615489666157162562339365962639379109483050504605511836723164263119849236739882264812000⟩, ⟨43, 43, 95036694067535442232949335357649389784063908028446953205419389825932952915496847378482726535743023771270029772400456480⟩, ⟨43, 47, 142609804296989832135199887339269828680784665731792645190289349454072667126603126345516585442930772908756159515428384800⟩, ⟨43, 51, 2853714223472822588727630627725398637537346178933063085514579256834247319220402000028191824374612726898523751765736000⟩, ⟨43, 56, 366966832123606396591591671294594650012428817611381067012840178038473685186245819933213792219560146245196069220000⟩, ⟨43, 57, 19758869134262912924125007715881292740340103434569143320356380289167560242863000804543023827463351163416952498638846000⟩, ⟨44, 45, 4926330515859588046123308156805091956941163999946778280414056874263998759738200742596092661589778609849213089091528000⟩, ⟨44, 46, 85263412774492870029057256560088130023981684614463470237935599746876901610853474391086219142900014401236380388122600000⟩, ⟨44, 47, 16099819294584595715953709990718090381017862057797079742512606161543937975666148803701723118673841688710109443335356000⟩, ⟨44, 48, 1687851402369719581262303351774446547921345882990121806381417814859253056957656521836544282383127490282599470635816000⟩, ⟨45, 45, 43718517564987686123605115677274625591902104761432447943068470096282240075598751178883073403718814502990852089340400000⟩, ⟨45, 51, 45706579462878289953794917273805863953947653059851035554272661301091626423864125424302109715827579559053582647713422500⟩, ⟨45, 55, 50630992606395173099375132080587104128885871514277804806519673481317054638495308440751755575853978003652424551768184000⟩, ⟨46, 49, 30688703353646851826119444455269651511936281340185695300725929730732949170308769927745702237769946275364548349179012250⟩, ⟨46, 55, 76002614608081170216737429450090929005798473463096429862264289817897671587095024858711883175970141130302550389953316000⟩, ⟨46, 57, 89316514135367313705800847886422754175846321216426371431854857242090760122209987376633506081866855665527037310920312000⟩, ⟨57, 57, 92140156065961418687414554881274619411139245225808685517950543135396492266546708219123310425662431370298297390559842000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13959, 6⟩, 59740430621902891657917863704354706689103411323298254921640886883680322987811138582749799741250695536340457319828248000, leaf66_low0, leaf66_high0⟩, ⟨⟨13959, 3⟩, 17766719777104717999676190065514660344709105351659908705752547708572477008500270270751648997122396004965449057418057000, leaf66_low1, leaf66_high1⟩, ⟨⟨11576, 2⟩, 104306540571359975209876975424267269792720274227638693919163315199591982799621065779814890601452435888721277365407936000, leaf66_low2, leaf66_high2⟩, ⟨⟨3384, 6⟩, 38054118332654498964981496341697304536951310318429461209575250927285671578847260808749527371410898536951167775156296000, leaf66_low3, leaf66_high3⟩, ⟨⟨4803, 2⟩, 7626230192171650602293862627182253338376882027377564088558602918626075883210281012279763582529714484125841315264116000, leaf66_low4, leaf66_high4⟩, ⟨⟨2544, 3⟩, 88735786070190487609041178305631468094693351547158495804110940768646504856372193292368949406460238139752562127778360000, leaf66_low5, leaf66_high5⟩, ⟨⟨6624, 9⟩, 51638784921906814502891246342691562616609806458989044822851554096249488617449942411872958352392533712950165681448088000, leaf66_low6, leaf66_high6⟩, ⟨⟨13831, 3⟩, 35691165665103200141391357087856971447075742393188706899064090767760055271356281685314663299228757478586266717755488000, leaf66_low7, leaf66_high7⟩, ⟨⟨7104, 5⟩, 44151308919776760202316181395285836709570683386457683734263670528893677326598397107638850562539548495809404745702212000, leaf66_low8, leaf66_high8⟩, ⟨⟨7104, 0⟩, 16848963587198446860118956116117106476829665956563594921992876291895715634490797802432156260699953412264919329426328000, leaf66_low9, leaf66_high9⟩, ⟨⟨4803, 11⟩, 32733780798658847341287527788614866724693088523055723627961350298981072191057552353264553279591145985012478329077560000, leaf66_low10, leaf66_high10⟩, ⟨⟨4803, 8⟩, 35195808756164811927640777741946583196293936206841111388013144167622383603718291333681032500620223631748459605110744000, leaf66_low11, leaf66_high11⟩, ⟨⟨9247, 9⟩, 73465508083705660210874945188106396387931206223655211570543495450572238017218077807672993068577830711809457319588388000, leaf66_low12, leaf66_high12⟩] }

def tree66 : ProofTree 44 := .leaf leaf66_data

theorem checked66 : CheckTree geSystem65 graph tree66 := by decide +kernel

def leaf67_low0 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf67_high0 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf67_low1 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf67_high1 : Dual 44 := { den := 1, massCoeff := 1, terms := 3, row := tab [30, 33, 43], coeff := tab [1, 1, 1] }

def leaf67_low2 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf67_high2 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf67_low3 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf67_high3 : Dual 44 := { den := 1, massCoeff := 1, terms := 3, row := tab [29, 35, 37], coeff := tab [1, 1, 1] }

def leaf67_low4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf67_high4 : Dual 44 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 30, 32], coeff := tab [1, 1, 1] }

def leaf67_low5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf67_high5 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf67_low6 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf67_high6 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf67_low7 : Dual 44 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 30, 32], coeff := tab [1, 1, 1] }

def leaf67_high7 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf67_low8 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf67_high8 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf67_low9 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf67_high9 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf67_low10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [43], coeff := tab [1] }

def leaf67_high10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf67_low11 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf67_high11 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf67_low12 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [43], coeff := tab [1] }

def leaf67_high12 : Dual 44 := { den := 610873, massCoeff := 610873, terms := 2, row := tab [0, 42], coeff := tab [610873, 1] }

def leaf67_low13 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [43], coeff := tab [1] }

def leaf67_high13 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf67_data : Leaf 44 := {
  den := 891244481622667090601721383265469
  productCount := 85
  products := tab [⟨1, 47, 54301527726177072436009203868480⟩, ⟨4, 14, 176499407162243085571199060527246⟩, ⟨4, 25, 72213866106718506577023729862996⟩, ⟨4, 32, 28505384336372788222989132036796⟩, ⟨11, 44, 75230151670207055865437478809238⟩, ⟨12, 15, 10907076844806980406416585403116⟩, ⟨12, 56, 259772223215901888702733496⟩, ⟨12, 57, 278036776795523897235672914036060⟩, ⟨13, 14, 64664608608306227406182038709104⟩, ⟨13, 19, 34514766710855430350150184036774⟩, ⟨13, 27, 92153829820342461874625153843204⟩, ⟨14, 14, 96060337394068496503842483800238⟩, ⟨14, 15, 11185803279276563660338825031500⟩, ⟨14, 23, 27489221212036234468443115134100⟩, ⟨14, 44, 145727302000369472185730947663922⟩, ⟨14, 53, 6585160246842459923841823740684⟩, ⟨15, 15, 146045752320318896751406877683998⟩, ⟨15, 17, 69002147487167838265782361656894⟩, ⟨15, 27, 179003104981231804298489036724480⟩, ⟨15, 41, 14173020850939208912764202982802⟩, ⟨15, 43, 65738011417273133658245215874350⟩, ⟨15, 51, 1453587023880092560452245564542⟩, ⟨15, 57, 8302120187585192742098541969756⟩, ⟨16, 22, 33541221493470422772889749785348⟩, ⟨16, 25, 36644230801670433694655281797824⟩, ⟨16, 43, 191345691191108011285747861059350⟩, ⟨16, 47, 114445560989107372915330394842608⟩, ⟨16, 53, 217150088822504364875821886426896⟩, ⟨17, 17, 195064259642432982056018157269076⟩, ⟨17, 49, 36146426010177107188698334785046⟩, ⟨17, 56, 105101172937197452924756414⟩, ⟨18, 22, 109538262078618550589808027964988⟩, ⟨19, 19, 53226375168899687756681811528808⟩, ⟨19, 20, 121842531925151651184979694695852⟩, ⟨19, 42, 48628771083142018729274117169668⟩, ⟨19, 49, 453888591083195413002067403906⟩, ⟨20, 25, 56582883356894600144330693667850⟩, ⟨20, 43, 102088372587671586798159779046536⟩, ⟨21, 27, 24228275026245866623767434825308⟩, ⟨21, 48, 17859911860606597605187915870326⟩, ⟨22, 22, 17265859931128639079781478916272⟩, ⟨22, 38, 92153829820342461874625153843204⟩, ⟨22, 47, 80679176684069988291480984362126⟩, ⟨22, 49, 184920498921026881180024301454836⟩, ⟨22, 57, 62603647913762265178107745838236⟩, ⟨23, 25, 53226375168899687756681811528808⟩, ⟨25, 41, 131574748180548122284866274162810⟩, ⟨25, 42, 60662044482499382013241306668862⟩, ⟨25, 43, 190932395005207074552387842028396⟩, ⟨25, 53, 138159908427390582208708097903494⟩, ⟨25, 56, 28901962773689172751762398⟩, ⟨27, 35, 5340349842143089577969827587794⟩, ⟨27, 39, 38937450512100796477873761370064⟩, ⟨27, 40, 104197912236475461011838200377194⟩, ⟨27, 46, 121155770337300362273299516203418⟩, ⟨27, 57, 38375372887516398554340311012928⟩, ⟨28, 28, 78990180395113782667113788523402⟩, ⟨28, 33, 60886687973019532359851027609164⟩, ⟨28, 43, 45247011999497081986242577970566⟩, ⟨28, 46, 53963356349217461341560566306936⟩, ⟨33, 46, 164491081518329872610829983162274⟩, ⟨33, 51, 170906026857095323001086644482720⟩, ⟨36, 48, 49595887305610165784364365133394⟩, ⟨38, 49, 125940066854495554854232123707500⟩, ⟨39, 46, 5091716333584918676914801745474⟩, ⟨39, 48, 1434075591511974329661884747482⟩, ⟨41, 47, 13139677394368193015726376768788⟩, ⟨42, 48, 6525791925096893006576686492956⟩, ⟨42, 53, 63764728583726518906724785251418⟩, ⟨43, 43, 119279916841382195051614643940416⟩, ⟨43, 47, 42218595807814067704250961712716⟩, ⟨43, 48, 26433270239456399802008134830750⟩, ⟨43, 51, 212629913679090377144555048034770⟩, ⟨43, 53, 75382236842408330590216273489848⟩, ⟨43, 57, 181515936814924944936309879069578⟩, ⟨44, 48, 44303135089761894871556773457392⟩, ⟨44, 52, 99853211053096324548758879605190⟩, ⟨46, 55, 12804393179960766496779041628524⟩, ⟨47, 55, 36791494125649399287585323504870⟩, ⟨48, 50, 30229285462904983304398620477378⟩, ⟨48, 57, 18338123443476224523558527083916⟩, ⟨51, 51, 66387822748214870048010932164176⟩, ⟨51, 57, 131574748180548122284866274162810⟩, ⟨52, 52, 40371526103612770807535646117546⟩, ⟨52, 56, 23004058418623032720830118⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨6624, 9⟩, 64616580332265822024320337667500, leaf67_low0, leaf67_high0⟩, ⟨⟨11576, 2⟩, 142651311290999471348670178040350, leaf67_low1, leaf67_high1⟩, ⟨⟨7104, 5⟩, 37235035007061087540066664290082, leaf67_low2, leaf67_high2⟩, ⟨⟨3384, 6⟩, 109515521749588983348092054816132, leaf67_low3, leaf67_high3⟩, ⟨⟨2544, 3⟩, 93030057803307293648939284445181, leaf67_low4, leaf67_high4⟩, ⟨⟨13959, 6⟩, 47608412652730054436636708866825, leaf67_low5, leaf67_high5⟩, ⟨⟨13959, 3⟩, 59335168393476875243298318839533, leaf67_low6, leaf67_high6⟩, ⟨⟨13831, 3⟩, 4502072017909197379069794189357, leaf67_low7, leaf67_high7⟩, ⟨⟨9247, 9⟩, 153076317975942495996937693615712, leaf67_low8, leaf67_high8⟩, ⟨⟨9247, 5⟩, 4899568044232230094400343993975, leaf67_low9, leaf67_high9⟩, ⟨⟨4803, 2⟩, 6473942489494642539524311312259, leaf67_low10, leaf67_high10⟩, ⟨⟨4801, 8⟩, 60731886083802050045809839646733, leaf67_low11, leaf67_high11⟩, ⟨⟨6851, 2⟩, 68073517584299995622398959280129, leaf67_low12, leaf67_high12⟩, ⟨⟨4803, 8⟩, 39495090197556891333556894261701, leaf67_low13, leaf67_high13⟩] }

def tree67 : ProofTree 44 := .leaf leaf67_data

theorem checked67 : CheckTree leSystem65 graph tree67 := by decide +kernel

def tree65 : ProofTree 43 := .split normal65 beta65 tree66 tree67

theorem checked65 : CheckTree leSystem53 graph tree65 := ⟨checked66, checked67⟩

def tree53 : ProofTree 42 := .split normal53 beta53 tree54 tree65

theorem checked53 : CheckTree leSystem51 graph tree53 := ⟨checked54, checked65⟩

def tree51 : ProofTree 41 := .split normal51 beta51 tree52 tree53

theorem checked51 : CheckTree leSystem49 graph tree51 := ⟨checked52, checked53⟩

def tree49 : ProofTree 40 := .split normal49 beta49 tree50 tree51

theorem checked49 : CheckTree leSystem47 graph tree49 := ⟨checked50, checked51⟩

def tree47 : ProofTree 39 := .split normal47 beta47 tree48 tree49

theorem checked47 : CheckTree leSystem45 graph tree47 := ⟨checked48, checked49⟩

def tree45 : ProofTree 38 := .split normal45 beta45 tree46 tree47

theorem checked45 : CheckTree leSystem39 graph tree45 := ⟨checked46, checked47⟩

def tree39 : ProofTree 37 := .split normal39 beta39 tree40 tree45

theorem checked39 : CheckTree geSystem38 graph tree39 := ⟨checked40, checked45⟩

def leaf68_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf68_high0 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf68_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf68_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [30, 34, 36], coeff := tab [1, 1, 1] }

def leaf68_low2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf68_high2 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf68_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf68_high3 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf68_low4 : Dual 37 := { den := 2, massCoeff := 1, terms := 8, row := tab [0, 1, 3, 9, 21, 22, 29, 36], coeff := tab [1, 1, 2, 1, 1, 1, 1, 2] }

def leaf68_high4 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf68_low5 : Dual 37 := { den := 2, massCoeff := 3, terms := 8, row := tab [1, 2, 5, 8, 21, 25, 30, 36], coeff := tab [1, 1, 1, 2, 1, 1, 1, 2] }

def leaf68_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 30, 34], coeff := tab [1, 1, 1] }

def leaf68_low6 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf68_high6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf68_low7 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf68_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf68_low8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf68_high8 : Dual 37 := { den := 2, massCoeff := 5, terms := 7, row := tab [1, 2, 3, 5, 21, 34, 36], coeff := tab [1, 1, 3, 1, 3, 1, 4] }

def leaf68_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf68_high9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf68_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf68_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf68_data : Leaf 37 := {
  den := 6356509051113991552796374151331651170022731922106116292774628445159895625181173065653445975665597777647040
  productCount := 71
  products := tab [⟨3, 42, 79728295617978483575023694884896756359368793343383421936199768241408236337148942546070451338903941643200⟩, ⟨4, 21, 390471916370076181051651760753810594684176177373030159043640189630096883183145944461670492265117732896976⟩, ⟨4, 28, 390471916370076181051651760753810594684176177373030159043640189630096883183145944461670492265117732896976⟩, ⟨5, 32, 89413958129113977103958798483445595047527406345456855547374931902448878858925348609851388522018870615200⟩, ⟨6, 35, 1242982786971287866230505547414559399380321356707838348786167538944528991482153507295094302455733975892400⟩, ⟨7, 35, 1322743956516456481046057853339968676709401756929743246121754641575271065494727490312420541078231868396800⟩, ⟨9, 19, 120846379635269841160207017653049525280273819153382753263130308931412069249359873164368796792635252024000⟩, ⟨9, 20, 147066005448166433946637537678544075238256107936276080706339044339667027204747979321368093577464083054400⟩, ⟨10, 15, 72158632876127069241791311056815743371688784068263427283846436272151726798430983088651997754611720145600⟩, ⟨10, 18, 672834940431691806437386592994193290056298912879614059115166745103360568288636530587577579468299002076800⟩, ⟨10, 20, 240065599479063142587222413721936478955788614797639499011059191699872448896347413061171379901034692772800⟩, ⟨10, 22, 1265418247495617253408130706146608408698719093338523663567352466393832491797232227422080299007325986240200⟩, ⟨10, 33, 132565580162986311679392891106369239410686191605170653214612184562925439885637733648504665511837627872000⟩, ⟨10, 48, 71536393861264237162682031993332532489062411916841687703351414386729781185875088905338570705865433754400⟩, ⟨12, 35, 189746852800453541642593705329862836708728444402027845422109082083351487836308338162561155560973559894400⟩, ⟨12, 42, 122364611760373535213283579982226641909934807357538727062991317878473375894437950598247391605430264308800⟩, ⟨12, 50, 882659875540538191828276316020454519738180809992856118397894938883964967367714190925197022343107899982400⟩, ⟨13, 35, 345821012811189291568820393004037579338317255535820179415683262294398372261251077454305111236126682346400⟩, ⟨14, 35, 411173468612171616898592478595043681993826760203345304896336026647402393659273050965899566989207565540400⟩, ⟨15, 15, 1351914994160166680118004160761710977263575779236905131154749450748423051050368589008947942560252173435200⟩, ⟨15, 27, 1020182153019722436856167391001916856625323920210902798534919817867895962379163966293770163540789942395200⟩, ⟨15, 32, 24047362807623683398588483462359665938495849511227993020078137136666865734614108430438078352935488990400⟩, ⟨15, 41, 63438319050051832784699492300902245805812404066546235744916709079763221981200891501455076959008126312000⟩, ⟨15, 50, 581296920188562839272055181589526350700908577595048488439822300752975252819189261627466152932935032954400⟩, ⟨16, 34, 151345704019409372500640217346438214993866735415903162420015577376006543869436412582042826459347958487200⟩, ⟨16, 41, 310733156392666214315873432426481011018225858473458990218352917630653180399310466640283465164144798934400⟩, ⟨17, 34, 1728527251169043885928364587588268034403635872907946644481230541610180001035142185805436491667289841669600⟩, ⟨17, 42, 137495431604987549726039199120058677848005386916943638404872720877370337691700967171040571126129759291200⟩, ⟨17, 48, 159456591235956967150047389769793512718737586686766843872399536482816472674297885092140902677807883286400⟩, ⟨18, 42, 305335001122127205656313451589757446843521536079245681388852387544607088505151190449361510149426885681600⟩, ⟨18, 50, 1341180547320936247798226606910457798828627559589865258466733786746951606842984379583422068517413291700400⟩, ⟨19, 23, 1049425400511942347056326035373887622834830665383856833761428767654384997585243049507561107996422164982000⟩, ⟨19, 35, 3630410968689882144096354123263471200787457516207022899171713226776480958861870332964890229710215826640000⟩, ⟨19, 43, 1170264669107827401448612384833726479318772362582124453078711999710247782877754795880866362340591960696800⟩, ⟨20, 20, 301954035546641354635869276508484526382404034849268428799007936348232300679825631923734652546177778321600⟩, ⟨20, 43, 483360342211988683423919694150187049136661886234540724978924750244620899483012542683899277004542542418495⟩, ⟨20, 48, 79728295617978483575023694884896756359368793343383421936199768241408236337148942546070451338903941643200⟩, ⟨22, 34, 1522273294797166115637507428843786317802387746513356080263457652053813392706175955679576390406645485366400⟩, ⟨22, 41, 49211764403730531445369464221035393778650861064267867006250226450004708458190936736354570668071852308096⟩, ⟨22, 42, 1450716152971053014906908544222639295652345532200509475280722634737597455789283540229636530581666098222400⟩, ⟨22, 50, 1139978401867861127156902641418652265018364936776888956535267978800623178356587038817395751666537707400000⟩, ⟨23, 23, 120060180733130624984768105261182886186110442785333463577682871454628486007653649435492525501854204214400⟩, ⟨23, 49, 120283485290534959804002268808086266938356968758490722971366092063027034865665620480051503998259076177600⟩, ⟨23, 50, 1494873488607943562722244477681989112093426693618889508523192362594229047251498884733351205777451427638400⟩, ⟨25, 41, 1265418247495617253408130706146608408698719093338523663567352466393832491797232227422080299007325986240200⟩, ⟨25, 42, 312221993934247546796031078102601758387851023439860680156153042496094104355336075326682808237294654914400⟩, ⟨26, 42, 826416411980306866092336614762782885773660180385863422098459924133340174541667951693928326495247790656000⟩, ⟨26, 43, 48103391331574438394798079891732794819672238067324897028631978106536133943366816539589828085457621400256⟩, ⟨26, 50, 158535523687789865256015049524416277463884157525922315029042445659902341677960707716581678072618645351200⟩, ⟨27, 34, 71536393861264237162682031993332532489062411916841687703351414386729781185875088905338570705865433754400⟩, ⟨27, 35, 159456591235956967150047389769793512718737586686766843872399536482816472674297885092140902677807883286400⟩, ⟨27, 48, 310733156392666214315873432426481011018225858473458990218352917630653180399310466640283465164144798934400⟩, ⟨30, 34, 369883681806056526758030186359614085782424305951797815052365656776705648163665715232837425010561605440700⟩, ⟨30, 44, 151345704019409372500640217346438214993866735415903162420015577376006543869436412582042826459347958487200⟩, ⟨30, 49, 48103391331574438394798079891732794819672238067324897028631978106536133943366816539589828085457621400256⟩, ⟨30, 50, 878250721852155860354791023423725270247534713783791397780475445611163681525472455345852143576102989001600⟩, ⟨32, 35, 48103391331574438394798079891732794819672238067324897028631978106536133943366816539589828085457621400256⟩, ⟨32, 36, 24047362807623683398588483462359665938495849511227993020078137136666865734614108430438078352935488990400⟩, ⟨34, 34, 367193043127963689378960219235902729574336495424976863894517896329463886923279614608550631589432145752000⟩, ⟨34, 50, 747407116154082119516039595182298463743507618347293332891678271252171174092065598529461214653666849864000⟩, ⟨35, 41, 874914210314450810691903278929690579936454330016653674888741736628711986750843081724281283295893535299600⟩, ⟨36, 44, 1350654888460067706778621859984149807116579630803279218409700770208185889512101849337752714218882179328000⟩, ⟨36, 48, 1581669188484531752048944243254326134161255178571833049516219132577420500720025607547546158208960354894400⟩, ⟨37, 43, 497011818137813494878645652026574878868747550871978286465730167679231366287285009220041874545513048859200⟩, ⟨37, 44, 151345704019409372500640217346438214993866735415903162420015577376006543869436412582042826459347958487200⟩, ⟨41, 41, 958151846769937277375376670112377228747935729360975167967892736181923781408711406126021129275724943069700⟩, ⟨41, 44, 541748826887658549292064414365091337762136609727380638208010305380023424078096249583448753803347805948500⟩, ⟨42, 46, 151345704019409372500640217346438214993866735415903162420015577376006543869436412582042826459347958487200⟩, ⟨42, 50, 171310456464522949298597011975117298673908730300554217888187845029862726252213130837546348247602370032320⟩, ⟨43, 49, 192205775298947540022411334340616998739511102428835981647881553989399239298549914899009032306904102787200⟩, ⟨50, 50, 416095292109072564507331182509566903061132222438708694452800487103394035652183117600212450460658593389600⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨6592, 5⟩, 2937978975964410808440263188281888235396402709156140771514323012361034248516997576206047857968579441560800, leaf68_low0, leaf68_high0⟩, ⟨⟨2544, 12⟩, 155366578196333107157936716213240505509112929236729495109176458815326590199655233320141732582072399467200, leaf68_low1, leaf68_high1⟩, ⟨⟨4801, 8⟩, 374729319558974297850930145132884139307958248824528790795409748350199608619958279187852762456114814245600, leaf68_low2, leaf68_high2⟩, ⟨⟨2360, 6⟩, 1173241903885999928971905155958339220365677667934852614462600095691687092144887231421125381974118884801600, leaf68_low3, leaf68_high3⟩, ⟨⟨3384, 6⟩, 60030090366565312492384052630591443093055221392666731788841435727314243003826824717746262750927102107200, leaf68_low4, leaf68_high4⟩, ⟨⟨4817, 8⟩, 79728295617978483575023694884896756359368793343383421936199768241408236337148942546070451338903941643200, leaf68_low5, leaf68_high5⟩, ⟨⟨4803, 2⟩, 270901899432002164476031804565314065194501188507004747345416010645637284003740062703930538685225569529600, leaf68_low6, leaf68_high6⟩, ⟨⟨11576, 6⟩, 223035774344392759474627688721066843148856241665541502513707166659378064649695765910378902150618044086400, leaf68_low7, leaf68_high7⟩, ⟨⟨13959, 8⟩, 39877789013897074310080860279488111855347571439572978805775748116639114444895416113210782379501971496000, leaf68_low8, leaf68_high8⟩, ⟨⟨11576, 2⟩, 522718868095462624616424385190439398384908257751170110205982735262105849993728604674223041233199751039040, leaf68_low9, leaf68_high9⟩, ⟨⟨13831, 3⟩, 518899556637974991430766459473502451407543092854525128297196265289165293266639128852718262146335857670400, leaf68_low10, leaf68_high10⟩] }

def tree68 : ProofTree 37 := .leaf leaf68_data

theorem checked68 : CheckTree leSystem38 graph tree68 := by decide +kernel

def tree38 : ProofTree 36 := .split normal38 beta38 tree39 tree68

theorem checked38 : CheckTree leSystem4 graph tree38 := ⟨checked39, checked68⟩

def tree4 : ProofTree 35 := .split normal4 beta4 tree5 tree38

theorem checked4 : CheckTree geSystem3 graph tree4 := ⟨checked5, checked38⟩

def normal69 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 493443, 0, 0, 0, 0]

def beta69 : ℤ := 1475840

def geSystem69 : LinearSystem 36 := leSystem3.append normal69 beta69

def leSystem69 : LinearSystem 36 := leSystem3.append (fun i => -normal69 i) (-beta69)

def normal70 : IVec := tab [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1]

def beta70 : ℤ := 20

def geSystem70 : LinearSystem 37 := geSystem69.append normal70 beta70

def leSystem70 : LinearSystem 37 := geSystem69.append (fun i => -normal70 i) (-beta70)

def normal71 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0]

def beta71 : ℤ := 20

def geSystem71 : LinearSystem 38 := geSystem70.append normal71 beta71

def leSystem71 : LinearSystem 38 := geSystem70.append (fun i => -normal71 i) (-beta71)

def leaf72_low0 : Dual 38 := { den := 1480329, massCoeff := 986886, terms := 10, row := tab [1, 2, 3, 8, 21, 27, 29, 33, 34, 35], coeff := tab [493443, 493443, 986886, 986886, 986886, 986886, 493443, 493443, 986886, 1] }

def leaf72_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf72_low1 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf72_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf72_low2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf72_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf72_low3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf72_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf72_data : Leaf 38 := {
  den := 12392540256483958371369158244092663116270835274783363982710323102313201216832491743532959934273231041007369600
  productCount := 65
  products := tab [⟨4, 51, 3025683351649609602119389070228026815464733234722090719407635327200540443926589036810689125108586522774096640⟩, ⟨7, 47, 2290349450936225792489784016365292400162195370430737866386792277734837861493478675431446441167794587143091200⟩, ⟨8, 51, 1072937358740996312808293996534761282079692636426273304754480612482461150328577672627903945073966852047552000⟩, ⟨11, 49, 4384025044797047123890458556797404739627957324375005780387531136653100379527523182504947636887712544000⟩, ⟨14, 51, 2022928232222661235787719857091278388969919207894446011669807051953596578868218713488741519063943800676030400⟩, ⟨15, 15, 4411392072514160500453874429903581716565770234031117279982054155963266212605667181931066956057888994899661440⟩, ⟨15, 19, 5120301741544048564968241930638822865238575031941177180560804575625636383981750509358425495202620576102452000⟩, ⟨15, 22, 9875614102518996113607597984702916433608049290628074232828573278696170638459887368941052172383646546503455040⟩, ⟨15, 35, 4740522311765800498675316666977477568627748997140215282095119414597324200538459322217788887949498930993123200⟩, ⟨15, 41, 7672296348574580632503991929460547364319524868550188517039778592354395816548766049356734401316266332340032000⟩, ⟨15, 47, 1456110112981374621019955990047237904942402869210006158714924501215260088639670973965144141458507264085034008⟩, ⟨15, 49, 3326010855695152730611651723433374979472754283706533966913214659678553852148201730796362229954349561600⟩, ⟨15, 51, 4536752247605220316398741607701977388681352627748652063823899691300704655565906531631670088271990832450958400⟩, ⟨16, 16, 2053993341457211173414772761322070631163610489070186188383577526105927008778188748981042635183035990245728000⟩, ⟨16, 22, 8426144898823849990587923649315453146847475215427897991776688497090213036769622294184061010467800275205305600⟩, ⟨16, 41, 6957151715625828723051674756478031050116743831985098481355369024096800722130566803566198212269090324855705600⟩, ⟨16, 42, 576391929928302670369106774882627572466067439568532868368104701124298897036980098551269328632758936797638400⟩, ⟨16, 43, 5886844539688563435816861561729204144180898478731684837491363206418570546842024273292172265829154932956764800⟩, ⟨16, 48, 225903607953670708048308775051654816812872785560063012211978535206268187510587252166578213435495364552199425⟩, ⟨16, 49, 15002430366644391298735968836451028617823837269394122224486308149478261964182400478717213103119466531680⟩, ⟨17, 22, 822870285090206335520305156704946401594983396462380920977041903995513033618530685182755017636408840713760000⟩, ⟨17, 35, 1504888116945858872742995249099574100234795928546143101415141365923789886931291756777205295717525312811152000⟩, ⟨17, 41, 88427100361069879603007716228170692819717787619841179092150619285634030585184000848079545320316228326243200⟩, ⟨17, 49, 3579625879337679427629109713004939752334230313047374629280226215425574495410595286348496837449718228800⟩, ⟨18, 42, 1154275171447622941437745520722260649647441651296363363821249776637017713600575928276021889681126564246758400⟩, ⟨19, 35, 7006052668034292944699264415670600797239524896153686749556385105763134617783840164457525973259583550923270400⟩, ⟨22, 22, 10204770726181304650527607433397049633188179450595743654456906647786847398787115462357078316224531145307721600⟩, ⟨22, 41, 9445876849393856617368581447308589512370536367445638189809497405796957465094082274893099748526612610432288000⟩, ⟨22, 42, 5913984071929991632881368322204102675463175390562643400445620854237565753604584106408805332032702072536017600⟩, ⟨22, 48, 6303152967738794125767343782383982636363700939403504356981766282396330527343990996492383323216002931691128960⟩, ⟨22, 51, 2937770554375806431781106817557031684038236883143123284019738985863914077886310919661144007205030106916844800⟩, ⟨25, 51, 2022928232222661235787719857091278388969919207894446011669807051953596578868218713488741519063943800676030400⟩, ⟨27, 42, 2766166628004131118958882959816181430361707578286485863820145329056345153190864312243814858393820790435095000⟩, ⟨27, 48, 1199871854132139900798624693250371467039801508088201553516659710661172893075468404851053852040357484165734400⟩, ⟨27, 49, 11799888228075957382597767975540810811575076664856732177096905863036828361795778208417031889709221124800⟩, ⟨29, 48, 1546441080128043083570402831093187972670342826903095773311390521903473094748457566264872684409307703954540800⟩, ⟨33, 41, 5822572246926484638741190423154784309296040554736900495663228519774481697329594186495925466753787199484686400⟩, ⟨35, 47, 2425948827273049456148279200269712432492781349455838774534335933472657016145045290099513240398850113666369600⟩, ⟨35, 49, 3326010855695152730611651723433374979472754283706533966913214659678553852148201730796362229954349561600⟩, ⟨35, 51, 10670134863531592159020723081825579583887314669841152159871879589379732947917472519272384819244542337601884800⟩, ⟨37, 42, 2085989841645285854669148328146652167020053590819452285522664632640319817848118451899831856004270437934310400⟩, ⟨39, 51, 5731780443957956810736300369239584424916222737720355644402752324982858958743424581480127080617718897094614400⟩, ⟨40, 41, 734464932263165848827013751399468862544315460441584177635004104611512333778263972561288772745945520218973500⟩, ⟨41, 41, 1444433153376971996932603633570244804420684253515697019260157804941666244698880955029624281611832172225454400⟩, ⟨41, 42, 2413339926444129878504820421237954991287136609280673162719262753990568082038347377984376776814221856639574400⟩, ⟨41, 48, 5180833785652330841020900379138559573933710689076645111035119158750794989367230150333086636459095166106256896⟩, ⟨42, 42, 573149725322455967848280549273912792370945810220959870983534112180474715741147085496918438659199667778151684⟩, ⟨42, 47, 2398035089246028275911421132704564775584481575982691365588900020595163638421643169066298424055766737675568000⟩, ⟨42, 48, 7690850165729518652056172950570891321136813201268655778752404062425510458707714546828704917763803377996592000⟩, ⟨42, 49, 2592911567792943800413088320465721682287331691850114038252802338934945799691057221511038351610579248000⟩, ⟨42, 51, 562723705555633535400717260039295838911120330759390060692372652207627833383731831834866877348329234461872000⟩, ⟨43, 43, 3397234159413625308028950879200452338750433693387982087097182622057613412967097356719852068846700733521942880⟩, ⟨43, 46, 658976888869285475429377612642767712095622153952798286731038461846687365297817719761717075866699286678540800⟩, ⟨43, 48, 3114585913914438698197959281563240878611522660487677274752384910928974159720437008594525155451085026166494200⟩, ⟨43, 49, 6884754995842732206210141554749894797880269237557290481569669895119828253652594842200319122668070544160⟩, ⟨43, 51, 1756069652874880658745510214489756469339303391634775541934853550833189439186974505321234723006141714702021600⟩, ⟨45, 48, 1546441080128043083570402831093187972670342826903095773311390521903473094748457566264872684409307703954540800⟩, ⟨46, 48, 5491602830629913015345522578512443471783974304072059344932692738613337791582106988190112349118911933592505600⟩, ⟨46, 51, 5857188773392495936731004700757224773057395436546825853300565699783475054989289034055913817968978765199750400⟩, ⟨47, 47, 2165021991890393042131334075644339043630582360094237338902489737502792588066556007902383024859060765281161600⟩, ⟨47, 48, 2418034437748001446426496714141754694247892673311893984373512404716570982691721389044349378654500905590092800⟩, ⟨47, 49, 3431919363533693260770725343289542218163053941171226906986479996488018001401017655989685779487961292200⟩, ⟨48, 48, 1626096174803021078522792234748238209729667506761596430761235061584530010053533272738289978978767540214289920⟩, ⟨48, 49, 11480777423435858917094360040984550534470601711506137586516897866435221238795342342429283280927168849920⟩, ⟨48, 50, 1546441080128043083570402831093187972670342826903095773311390521903473094748457566264872684409307703954540800⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 4
  halves := tab [⟨⟨6384, 8⟩, 2053993341457211173414772761322070631163610489070186188383577526105927008778188748981042635183035990245728000, leaf72_low0, leaf72_high0⟩, ⟨⟨7104, 0⟩, 4019165349229786187979176970803186856655281065099499460512730078109976092852455822330472615871670424156505600, leaf72_low1, leaf72_high1⟩, ⟨⟨4801, 8⟩, 1468885277187903215890553408778515842019118441571561642009869492931957038943155459830572003602515053458422400, leaf72_low2, leaf72_high2⟩, ⟨⟨2360, 6⟩, 4850496288609057794084655103188889786432825279042116691804146005165341076258691712390872679616009573146713600, leaf72_low3, leaf72_high3⟩] }

def tree72 : ProofTree 38 := .leaf leaf72_data

theorem checked72 : CheckTree geSystem71 graph tree72 := by decide +kernel

def normal73 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0]

def beta73 : ℤ := 20

def geSystem73 : LinearSystem 39 := leSystem71.append normal73 beta73

def leSystem73 : LinearSystem 39 := leSystem71.append (fun i => -normal73 i) (-beta73)

def leaf74_low0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf74_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf74_low1 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf74_high1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf74_low2 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf74_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf74_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf74_high3 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [3], coeff := tab [1] }

def leaf74_low4 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf74_high4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf74_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf74_high5 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf74_low6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf74_high6 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf74_low7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf74_high7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf74_low8 : Dual 39 := { den := 1, massCoeff := 0, terms := 2, row := tab [19, 37], coeff := tab [1, 1] }

def leaf74_high8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf74_low9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf74_high9 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf74_low10 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf74_high10 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf74_low11 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf74_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf74_low12 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf74_high12 : Dual 39 := { den := 1973772, massCoeff := 2960658, terms := 9, row := tab [1, 2, 8, 27, 28, 32, 33, 34, 35], coeff := tab [493443, 493443, 493443, 493443, 1973772, 493443, 493443, 1480329, 4] }

def leaf74_data : Leaf 39 := {
  den := 862597104201794
  productCount := 77
  products := tab [⟨0, 43, 24784986697140⟩, ⟨1, 48, 9492313240056⟩, ⟨5, 52, 36739340458204⟩, ⟨7, 17, 13424357679584⟩, ⟨10, 33, 187003422486618⟩, ⟨10, 38, 23782516197518⟩, ⟨12, 15, 115630204056610⟩, ⟨12, 22, 141443055552120⟩, ⟨13, 22, 76838573086260⟩, ⟨14, 14, 16795044312322⟩, ⟨14, 23, 76838573086260⟩, ⟨14, 42, 103024221921740⟩, ⟨14, 52, 96494157381398⟩, ⟨15, 15, 201056159991292⟩, ⟨15, 17, 30933197932558⟩, ⟨15, 27, 193522974874334⟩, ⟨15, 33, 878634559536⟩, ⟨15, 43, 228462636751398⟩, ⟨16, 25, 66508794633426⟩, ⟨16, 47, 153117729583694⟩, ⟨16, 48, 118730771411620⟩, ⟨16, 50, 21978850744760⟩, ⟨17, 17, 68782959814918⟩, ⟨17, 21, 21978850744760⟩, ⟨17, 30, 14518951694624⟩, ⟨17, 36, 105808463080200⟩, ⟨17, 43, 12846133590048⟩, ⟨17, 48, 134091603997104⟩, ⟨17, 51, 102667360861632⟩, ⟨18, 22, 81481824031390⟩, ⟨18, 25, 56008540843276⟩, ⟨19, 20, 175187137116324⟩, ⟨19, 43, 11954353761064⟩, ⟨19, 48, 78027019577170⟩, ⟨20, 25, 30851192432056⟩, ⟨20, 44, 74708622651074⟩, ⟨20, 46, 127124378203682⟩, ⟨20, 48, 119428006889802⟩, ⟨21, 43, 18580903894098⟩, ⟨22, 22, 306649450460928⟩, ⟨22, 27, 594816863708582⟩, ⟨22, 41, 69940887691678⟩, ⟨22, 46, 49687165693004⟩, ⟨22, 48, 65472397479742⟩, ⟨25, 25, 31622614270708⟩, ⟨25, 34, 244260529683310⟩, ⟨25, 41, 45987380654204⟩, ⟨25, 42, 67366619720370⟩, ⟨25, 48, 42726278435908⟩, ⟨27, 27, 323178025645088⟩, ⟨27, 38, 122825953740464⟩, ⟨27, 41, 140953490762134⟩, ⟨27, 43, 75277741228348⟩, ⟨27, 46, 39217944732070⟩, ⟨27, 47, 41809127293730⟩, ⟨27, 48, 53962767695916⟩, ⟨34, 46, 11954353761064⟩, ⟨36, 41, 45987380654204⟩, ⟨36, 42, 74713930754454⟩, ⟨37, 46, 59161483599342⟩, ⟨38, 52, 18580903894098⟩, ⟨41, 47, 16795044312322⟩, ⟨42, 48, 117330957968934⟩, ⟨42, 50, 262232574277532⟩, ⟨43, 44, 74161782371154⟩, ⟨43, 47, 131773619995126⟩, ⟨43, 48, 49585474048252⟩, ⟨43, 50, 18580903894098⟩, ⟨44, 45, 132254765878506⟩, ⟨44, 50, 122762452638450⟩, ⟨45, 47, 69073392566986⟩, ⟨46, 50, 262232574277532⟩, ⟨47, 48, 34386958172074⟩, ⟨47, 49, 16266040⟩, ⟨47, 50, 69073392566986⟩, ⟨47, 51, 111247543554462⟩, ⟨52, 52, 12846133590048⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13959, 6⟩, 60350655704329, leaf74_low0, leaf74_high0⟩, ⟨⟨11576, 2⟩, 220796865311381, leaf74_low1, leaf74_high1⟩, ⟨⟨3384, 6⟩, 39634425507543, leaf74_low2, leaf74_high2⟩, ⟨⟨13847, 3⟩, 15735581992408, leaf74_low3, leaf74_high3⟩, ⟨⟨4805, 1⟩, 81755056806817, leaf74_low4, leaf74_high4⟩, ⟨⟨2360, 6⟩, 40177424291317, leaf74_low5, leaf74_high5⟩, ⟨⟨6640, 3⟩, 1228637074169, leaf74_low6, leaf74_high6⟩, ⟨⟨6640, 9⟩, 189714728487203, leaf74_low7, leaf74_high7⟩, ⟨⟨6896, 8⟩, 15604026746082, leaf74_low8, leaf74_high8⟩, ⟨⟨9735, 3⟩, 39375407085311, leaf74_low9, leaf74_high9⟩, ⟨⟨9231, 9⟩, 102001154063777, leaf74_low10, leaf74_high10⟩, ⟨⟨4801, 8⟩, 53011607733945, leaf74_low11, leaf74_high11⟩, ⟨⟨3008, 3⟩, 3211533397512, leaf74_low12, leaf74_high12⟩] }

def tree74 : ProofTree 39 := .leaf leaf74_data

theorem checked74 : CheckTree geSystem73 graph tree74 := by decide +kernel

def leaf75_low0 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 32, 34], coeff := tab [1, 1, 1] }

def leaf75_high0 : Dual 39 := { den := 1, massCoeff := 3, terms := 5, row := tab [1, 3, 8, 13, 34], coeff := tab [2, 1, 1, 1, 1] }

def leaf75_low1 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf75_high1 : Dual 39 := { den := 493443, massCoeff := 493443, terms := 2, row := tab [35, 38], coeff := tab [1, 493443] }

def leaf75_low2 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf75_high2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf75_low3 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf75_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf75_low4 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf75_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf75_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf75_high5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf75_low6 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf75_high6 : Dual 39 := { den := 493443, massCoeff := 493443, terms := 2, row := tab [35, 38], coeff := tab [1, 493443] }

def leaf75_low7 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf75_high7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf75_low8 : Dual 39 := { den := 493443, massCoeff := 0, terms := 2, row := tab [35, 38], coeff := tab [1, 493443] }

def leaf75_high8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf75_low9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf75_high9 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf75_low10 : Dual 39 := { den := 3, massCoeff := 0, terms := 5, row := tab [13, 27, 32, 33, 34], coeff := tab [2, 1, 1, 1, 2] }

def leaf75_high10 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf75_low11 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf75_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 3, row := tab [32, 34, 38], coeff := tab [1, 1, 1] }

def leaf75_low12 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf75_high12 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [13], coeff := tab [1] }

def leaf75_low13 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf75_high13 : Dual 39 := { den := 3, massCoeff := 3, terms := 5, row := tab [13, 27, 32, 33, 34], coeff := tab [2, 1, 1, 1, 2] }

def leaf75_low14 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf75_high14 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf75_data : Leaf 39 := {
  den := 12786290886892782558047066551321242832997306017849648
  productCount := 73
  products := tab [⟨0, 46, 634838251444533912627188502160371901471658730895038⟩, ⟨4, 15, 967276019981782958844363293217317538203395794791970⟩, ⟨6, 27, 370592215328894163402231463161208544315493561853290⟩, ⟨10, 18, 549518570857344397187735981409013275481794533442728⟩, ⟨10, 20, 719629327676200736714795631099089961189081188687794⟩, ⟨10, 41, 3020759661540668410847175408178037801689779739731222⟩, ⟨10, 43, 965902549370854301662322565730845503657445652520870⟩, ⟨10, 52, 347970535892873340342629676671069268901171790738540⟩, ⟨11, 52, 826490504740622620019985356727632654645129382764490⟩, ⟨12, 22, 1871169540577720959489392657846731742028971336527504⟩, ⟨12, 27, 30209013780023660584624337242643744389988875591458⟩, ⟨12, 30, 2375267716595185790604672341519356995692663662683460⟩, ⟨12, 49, 1286548297259326634742388689596107152136434666⟩, ⟨13, 27, 1090221543005094900117027094260298505504574750541084⟩, ⟨14, 14, 2345622784855200232508049447232099886099071075911876⟩, ⟨14, 23, 719629327676200736714795631099089961189081188687794⟩, ⟨14, 46, 1351771255618295800999971734900918613273284321721966⟩, ⟨14, 49, 6511626076569161095897155487111861186243785730⟩, ⟨15, 21, 549518570857344397187735981409013275481794533442728⟩, ⟨15, 41, 2161305555963477545261277807650265496545869242930446⟩, ⟨15, 43, 3932745633776717295357575726126028080512773550656184⟩, ⟨17, 44, 1645828066984085901935999209696186156921118887113036⟩, ⟨17, 45, 635878926997312697227359691602766969065894534324008⟩, ⟨17, 49, 5424007486971010218308021227740918743472916258⟩, ⟨17, 52, 3311276777837970107779753420840534069007164947991332⟩, ⟨18, 28, 86360356139968300039623710193753693584100000881280⟩, ⟨18, 47, 24518239296877241455884636708512826356473274664792⟩, ⟨18, 48, 555489764657696841564610715415929703018143814548934⟩, ⟨19, 20, 719629327676200736714795631099089961189081188687794⟩, ⟨19, 49, 2626758039880529939314576913758849258326028918⟩, ⟨19, 52, 661317116028234422218014273895535953104511956489636⟩, ⟨20, 44, 2761879273484424573777003344161200318206147900025972⟩, ⟨20, 46, 1441747884994747432916377789037471713926984067964948⟩, ⟨21, 27, 1448074254061995367688036130755907967837176693719960⟩, ⟨21, 47, 136036365150561241238027895722249994476357017532160⟩, ⟨22, 25, 236198234060428352725822576208094290115631397979634⟩, ⟨22, 27, 4899088779918541617553666004282830434618404190569852⟩, ⟨22, 29, 419326729032740037608643893063339896588278804437766⟩, ⟨22, 36, 1272218731877037237963673751592996354774816796807536⟩, ⟨22, 44, 2715127607989608485150158244128132281501193903620144⟩, ⟨22, 45, 3076190739145117666078416154468039888682331732999798⟩, ⟨22, 50, 2208732704789116920277000327257643128667589932395066⟩, ⟨23, 48, 1160119002322207093607174880333657860099813669852514⟩, ⟨25, 25, 1419051106460008230241109165210741546460452189612424⟩, ⟨25, 33, 865221845198179834785970644080653820539894569268068⟩, ⟨25, 37, 719629327676200736714795631099089961189081188687794⟩, ⟨25, 47, 191652253296088707392796854567260753173470651869452⟩, ⟨25, 49, 1753438280000283385894562581859817284954684876⟩, ⟨26, 36, 115497379701795256603566897303600400648360409623974⟩, ⟨27, 27, 5611775718255211098425219760212641722630320019578794⟩, ⟨27, 48, 621768812829601129618756841561122980472865661975796⟩, ⟨27, 49, 7059502386098271805575862717926776275432760134⟩, ⟨27, 50, 580616219705994621886620303545511207822434893115228⟩, ⟨27, 52, 3367964656201694277955203529818341865030007049177388⟩, ⟨28, 33, 29137023561826956563943187109846707064260408742694⟩, ⟨28, 47, 251533744852356497841594793025850395124717427156134⟩, ⟨29, 46, 123620070876912660604847613062523232037912806263102⟩, ⟨33, 47, 24518239296877241455884636708512826356473274664792⟩, ⟨33, 48, 489131857962714995438997267614127756433309445679606⟩, ⟨34, 47, 1327253016321418559544087098192405786916811047057174⟩, ⟨35, 48, 443185998148445205234391647593111148298188079025586⟩, ⟨35, 50, 202442083796861092010112948497783083884586857538030⟩, ⟨36, 41, 1153650518831749877298964715204502836022515312506548⟩, ⟨36, 42, 309694606239804767498227227897941368750337459456008⟩, ⟨37, 47, 746636796615423937657466794646894579094376153941946⟩, ⟨42, 50, 3433740681340769688755699660734436631301028881604624⟩, ⟨45, 46, 1025027956915446993671889208113865090995677126590110⟩, ⟨46, 46, 407037105233487019693402537033952946103342585747716⟩, ⟨46, 48, 271000740082925778455374641311702951626985568215556⟩, ⟨46, 50, 4690347745614904731001645004455931513245553274475458⟩, ⟨47, 49, 1619988751973548418241873271849024010540154972⟩, ⟨47, 50, 202442083796861092010112948497783083884586857538030⟩, ⟨49, 50, 234064278349870717800367818174744399349794018⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨13831, 6⟩, 274759285428672198593867990704506637740897266721364, leaf75_low0, leaf75_high0⟩, ⟨⟨13831, 3⟩, 827819194459492526944938355210133517251791236997833, leaf75_low1, leaf75_high1⟩, ⟨⟨11576, 2⟩, 624620597328452210983588044361018202622609506411054, leaf75_low2, leaf75_high2⟩, ⟨⟨11576, 1⟩, 1511304509164692661501809566353364163300146982689139, leaf75_low3, leaf75_high3⟩, ⟨⟨3384, 6⟩, 1394981667258132020729814252916143193839515431500795, leaf75_low4, leaf75_high4⟩, ⟨⟨12935, 6⟩, 847169942237572579002162868854822503034786795605252, leaf75_low5, leaf75_high5⟩, ⟨⟨9735, 3⟩, 1795490165060729941736325629053837909283904259959964, leaf75_low6, leaf75_high6⟩, ⟨⟨4805, 1⟩, 1144459683861484463969554952216902450356624911918424, leaf75_low7, leaf75_high7⟩, ⟨⟨6640, 3⟩, 72513140642883911438174445709434357750369050088899, leaf75_low8, leaf75_high8⟩, ⟨⟨9230, 0⟩, 443327466749294902017388507003540098651093221857296, leaf75_low9, leaf75_high9⟩, ⟨⟨9246, 0⟩, 292020499999713193356430451619483522974656010560059, leaf75_low10, leaf75_high10⟩, ⟨⟨9278, 0⟩, 141708517178287179544277461985714857032714889742307, leaf75_low11, leaf75_high11⟩, ⟨⟨7152, 0⟩, 1283204870508824308144025092685536864375891692793402, leaf75_low12, leaf75_high12⟩, ⟨⟨7136, 0⟩, 962509635304654570453742042825832950353769326859470, leaf75_low13, leaf75_high13⟩, ⟨⟨4801, 8⟩, 1170401711709895889630966889820971604428535434144390, leaf75_low14, leaf75_high14⟩] }

def tree75 : ProofTree 39 := .leaf leaf75_data

theorem checked75 : CheckTree leSystem73 graph tree75 := by decide +kernel

def tree73 : ProofTree 38 := .split normal73 beta73 tree74 tree75

theorem checked73 : CheckTree leSystem71 graph tree73 := ⟨checked74, checked75⟩

def tree71 : ProofTree 37 := .split normal71 beta71 tree72 tree73

theorem checked71 : CheckTree geSystem70 graph tree71 := ⟨checked72, checked73⟩

def normal76 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0]

def beta76 : ℤ := 20

def geSystem76 : LinearSystem 38 := leSystem70.append normal76 beta76

def leSystem76 : LinearSystem 38 := leSystem70.append (fun i => -normal76 i) (-beta76)

def normal77 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0]

def beta77 : ℤ := 20

def geSystem77 : LinearSystem 39 := geSystem76.append normal77 beta77

def leSystem77 : LinearSystem 39 := geSystem76.append (fun i => -normal77 i) (-beta77)

def leaf78_low0 : Dual 39 := { den := 1480329, massCoeff := 986886, terms := 10, row := tab [1, 2, 3, 8, 21, 27, 29, 33, 34, 35], coeff := tab [493443, 493443, 986886, 986886, 986886, 986886, 493443, 493443, 986886, 1] }

def leaf78_high0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf78_low1 : Dual 39 := { den := 4, massCoeff := 2, terms := 8, row := tab [1, 2, 3, 8, 27, 32, 33, 34], coeff := tab [1, 1, 4, 1, 1, 1, 1, 3] }

def leaf78_high1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf78_low2 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf78_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 33, 34], coeff := tab [1, 1, 1] }

def leaf78_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf78_high3 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf78_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf78_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf78_data : Leaf 39 := {
  den := 1092847083465986124738010718927414767272636857837526497910379665613165845137486102460226396398000
  productCount := 66
  products := tab [⟨0, 49, 311965641516844599748959509680481810534139171908415738310288107172206763634390039533708200⟩, ⟨4, 15, 449473303305161097797531518746101066095720935435356321284993409418099407946770641497664714234500⟩, ⟨7, 48, 525274020523231275346310545289161838513844393378070659561680728933000322437374547853027442888000⟩, ⟨10, 49, 311965641516844599748959509680481810534139171908415738310288107172206763634390039533708200⟩, ⟨13, 52, 123646706361325661323529342837582894955542189432032138937693649165637833769289779160231530127568⟩, ⟨14, 48, 102407755799375235028547486225061218828539195201167883790160453414943508963382134241534234180000⟩, ⟨14, 49, 311965641516844599748959509680481810534139171908415738310288107172206763634390039533708200⟩, ⟨15, 15, 164282693967233045100417774120707451045110355999184445508753197957249713118568482577385590798000⟩, ⟨15, 22, 421420823655076072214115159700945200507022217563125316739845159977292742347632194437641298134000⟩, ⟨15, 27, 2065854539080024319911557445587921427624055598576084504219547899026810726320455151996383282000⟩, ⟨15, 35, 642780910860467326544986525727753632735575768172987463430627928105713774718643983129632190257000⟩, ⟨15, 41, 289819469545967730507340790194078239107883363885353691605064603943449965595965153226142504521000⟩, ⟨15, 47, 353143850597496209726016715130937869894197731274495213983311886704382238832054748384499650468000⟩, ⟨16, 16, 181133212901657380977880755035802834565711394195593707635161464958870089650307310840787860140000⟩, ⟨16, 22, 743067013457828036389013141971910367043917420721402389624414396648246676925807867203569657828000⟩, ⟨16, 41, 743067013457828036389013141971910367043917420721402389624414396648246676925807867203569657828000⟩, ⟨16, 42, 362266425803314761955761510071605669131422788391187415270322929917740179300614621681575720280000⟩, ⟨16, 43, 519136573524564684911070221030572717440757149897813577760061197216641793318733834822006975474000⟩, ⟨16, 49, 1323002542800744545058313420824558357208961843744187354654176824128657490374770615627985900⟩, ⟨17, 22, 72565541246569247359443153301195912032744051238163924484205898976439765884695934621918111300000⟩, ⟨17, 35, 132709884778176641501393450055270538595046908489309504555645402784895491589973483813833133010000⟩, ⟨17, 41, 331634868889667203502543522237648787875266163615815797774111985639902745945630540805513088942000⟩, ⟨17, 42, 15102019551390278288398684391804164305709019507681200665896418623664587457862724283249942610500⟩, ⟨17, 49, 41013294686268798101008247667917456007456803770826496554787664640960176728863830473049000⟩, ⟨18, 52, 315629376343221001250852219759455782591412985339886161701139482153809603195935424818696066388000⟩, ⟨19, 35, 229229235124162503439161937633114383971533622930781435207229541752013968739567772402252343978800⟩, ⟨19, 48, 217151206712627696763403191710308768984033559117712485208114378293384070040094840901425446152000⟩, ⟨19, 49, 1077907920451351762856817828336064628366191848040711273814924739313745921368703118975186750⟩, ⟨20, 48, 102407755799375235028547486225061218828539195201167883790160453414943508963382134241534234180000⟩, ⟨22, 22, 899916699460491134091317355920868406151618329632265546486591573206697839313864979124638419158000⟩, ⟨22, 41, 1022623686227481427259680975658608728494769167582398008877847852064684078159418922478441803967600⟩, ⟨22, 42, 848056970928159542685386439215246193110714605157970774606952326238942618445060213719009122960000⟩, ⟨22, 48, 624078520900520432642782835297491234449492872720166352648572105005110834703828765468776815948000⟩, ⟨22, 49, 311965641516844599748959509680481810534139171908415738310288107172206763634390039533708200⟩, ⟨22, 52, 182646860920334183604436861623845755188823188576058279008157243217579310455184530708538176520000⟩, ⟨23, 52, 412149016094216347678765494355503935502385972554810141094493286346762344659084224058064770225250⟩, ⟨27, 35, 388604827879665943730675389476644779132547099633985765746153587009422290834073330820528345686000⟩, ⟨27, 42, 667733464294898796555339862279690779680680297391499666073032842658469535993453978367388788637200⟩, ⟨28, 52, 56086504959129058402326684801910333377967556118728938087341598247762107075235125331883146118000⟩, ⟨30, 48, 102407755799375235028547486225061218828539195201167883790160453414943508963382134241534234180000⟩, ⟨30, 52, 535796999171374860492310049111305332167126281736094936328716998615197651077190531354604089962000⟩, ⟨34, 48, 82187510311507994565130069186632982201692157867675578113815527226147713220100269830775032192000⟩, ⟨35, 47, 213934435204754688081813691431937204898330036943316142554795650446226572634779004661790050773000⟩, ⟨40, 48, 149362694921184446273332194357541289550768848972220779416693508690457796021437919189897962120000⟩, ⟨41, 41, 381777135781076983487585637979392291777511060837292123225202039680413231169788917172432054560000⟩, ⟨41, 42, 50788901416709379954748722392250484969840764323326462146205263331683178449490548857013647322375⟩, ⟨41, 47, 129534942626555314576891796492214926377515699877995255248717862336474096944691110273509448562000⟩, ⟨41, 48, 604254293697735391519154598816119513940906625713052205302131585315661936774458564600521903100000⟩, ⟨41, 52, 312239157478095104352346825347431552918035831899071057923468811024337964063863078687453358908000⟩, ⟨42, 42, 147811663240739034987197443928329571059868403792575766888382685484913869906063785587076035758000⟩, ⟨42, 47, 214395391799646426371309193438453796940008696876615599157418934399001942451061870042551484510000⟩, ⟨42, 48, 162914772590583898299184224977250739525786922084444583541135250148171984514278940403301290094000⟩, ⟨42, 49, 41013294686268798101008247667917456007456803770826496554787664640960176728863830473049000⟩, ⟨43, 43, 299588088166482630296691393630768377929115414572125937473121367819041512071620350499254817641900⟩, ⟨43, 46, 58112457669482988402357016238960673068940199142220019643068050500836903208340838869452176104000⟩, ⟨43, 49, 295147777992768044049540315381746662370295355392861621499483975402180349966633297051541000⟩, ⟨43, 52, 528827587137196285892531066873642876597095898392440770637987669375727326460275143833327695897000⟩, ⟨45, 52, 56086504959129058402326684801910333377967556118728938087341598247762107075235125331883146118000⟩, ⟨46, 47, 201976484705302443739471873822100938521237699842303390603960022972839079064413080603105143056000⟩, ⟨46, 52, 86470271725836102131247563585273552954573896207739375468704746487379789711288680882299793839000⟩, ⟨47, 47, 190924372284301454483401783344812112475604975453826407872817745647786504285566866442864031358000⟩, ⟨47, 48, 48757345360041004756558773496560465571047133750393403660357052798415851311510926902733101429480⟩, ⟨47, 49, 46663424424247481794015866876625695489845504452382821039644960418077867202046043747294000⟩, ⟨47, 52, 487556367342574316907907415799114411644880137919636870426229500141153741650534167076496022319250⟩, ⟨48, 49, 199824172606783317063558981118876026261894803334553156146634636746933793385742572530344000⟩, ⟨49, 52, 1346852007084835733783859713565700439679566472439818310844161937759668673048941550609592000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 5
  halves := tab [⟨⟨6384, 8⟩, 90566606450828690488940377517901417282855697097796853817580732479435044825153655420393930070000, leaf78_low0, leaf78_high0⟩, ⟨⟨2544, 12⟩, 90566606450828690488940377517901417282855697097796853817580732479435044825153655420393930070000, leaf78_low1, leaf78_high1⟩, ⟨⟨7104, 0⟩, 354433638218378226562123423367354735744797430804350930615829461162762013261682413645217326328000, leaf78_low2, leaf78_high2⟩, ⟨⟨4801, 8⟩, 129534942626555314576891796492214926377515699877995255248717862336474096944691110273509448562000, leaf78_low3, leaf78_high3⟩, ⟨⟨2360, 6⟩, 427745289719395202621114744032042270584612332959586604410670877155059645280805267700711761368000, leaf78_low4, leaf78_high4⟩] }

def tree78 : ProofTree 39 := .leaf leaf78_data

theorem checked78 : CheckTree geSystem77 graph tree78 := by decide +kernel

def leaf79_low0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf79_high0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf79_low1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf79_high1 : Dual 39 := { den := 4, massCoeff := 6, terms := 8, row := tab [1, 2, 3, 8, 27, 32, 33, 34], coeff := tab [1, 1, 4, 1, 1, 1, 1, 3] }

def leaf79_low2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf79_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf79_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf79_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf79_low4 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf79_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf79_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf79_high5 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf79_low6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf79_high6 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf79_low7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf79_high7 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf79_low8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf79_high8 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf79_low9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf79_high9 : Dual 39 := { den := 2, massCoeff := 4, terms := 5, row := tab [1, 3, 8, 27, 28], coeff := tab [1, 1, 3, 1, 1] }

def leaf79_data : Leaf 39 := {
  den := 116505116515196836764169
  productCount := 64
  products := tab [⟨0, 48, 4798009128939722762784⟩, ⟨1, 42, 2922912542746598179536⟩, ⟨4, 15, 18003098509704653883198⟩, ⟨4, 44, 16207368520200958735128⟩, ⟨5, 25, 8556990095529236038242⟩, ⟨7, 25, 1462508164143597432738⟩, ⟨10, 33, 30853143149310374647410⟩, ⟨10, 43, 30521350896566085006312⟩, ⟨10, 49, 492144609500106⟩, ⟨12, 22, 14752954898349769167700⟩, ⟨12, 30, 20224671630006596713590⟩, ⟨12, 33, 17638660023413824266750⟩, ⟨12, 44, 3747597571458720039282⟩, ⟨12, 49, 16660089945049456⟩, ⟨13, 19, 19729934411962430859972⟩, ⟨13, 51, 9857267263609136921232⟩, ⟨14, 15, 4615789885794307954560⟩, ⟨14, 34, 674889865263999805374⟩, ⟨14, 41, 2591120290002308538438⟩, ⟨14, 42, 15496153310596690937040⟩, ⟨14, 43, 18762163465862999280852⟩, ⟨14, 49, 38022960029553564⟩, ⟨15, 15, 30217241946596122506156⟩, ⟨15, 17, 14033645146453093504302⟩, ⟨15, 27, 40306008317235042825642⟩, ⟨15, 46, 331792252744289641098⟩, ⟨16, 28, 2206888838937414224346⟩, ⟨16, 47, 13697345133422990556828⟩, ⟨16, 48, 4272914427123845011782⟩, ⟨17, 17, 28438341414452392449828⟩, ⟨17, 19, 7955347096515188117004⟩, ⟨17, 22, 16224041906850178400874⟩, ⟨17, 27, 7652260601077555077558⟩, ⟨17, 28, 11826756307515679279956⟩, ⟨17, 30, 5696289265509337355670⟩, ⟨17, 40, 1927265578261561120236⟩, ⟨17, 47, 3823934032881065156826⟩, ⟨17, 48, 8729562912026849650002⟩, ⟨17, 50, 14033645146453093504302⟩, ⟨19, 27, 6960608451021057808404⟩, ⟨19, 48, 8213814447654153160968⟩, ⟨20, 43, 13631573463355534097139⟩, ⟨20, 46, 1371157521556893434277⟩, ⟨20, 47, 5257777285458362871438⟩, ⟨20, 48, 6189522804064904934225⟩, ⟨20, 51, 4213718202696748547397⟩, ⟨22, 22, 47228878085535198536386⟩, ⟨22, 27, 82590671152425401850234⟩, ⟨22, 46, 331792252744289641098⟩, ⟨23, 44, 439412002950351371490⟩, ⟨25, 26, 9417855260658785549742⟩, ⟨25, 34, 10548457036516670631372⟩, ⟨25, 41, 12679471791180703297188⟩, ⟨25, 48, 1901920167093948804228⟩, ⟨27, 27, 54618109606623302548614⟩, ⟨27, 35, 9551728741023366346842⟩, ⟨28, 46, 2922912542746598179536⟩, ⟨38, 43, 439412002950351371490⟩, ⟨42, 48, 8653226450604504532458⟩, ⟨47, 47, 3940900020530308149186⟩, ⟨47, 48, 13365330726829453694232⟩, ⟨47, 52, 14666659787679652920192⟩, ⟨48, 51, 4798009128939722762784⟩, ⟨48, 52, 10200442911484219798506⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨6640, 9⟩, 26267135192794279435329, leaf79_low0, leaf79_high0⟩, ⟨⟨13831, 3⟩, 14219170707226196224914, leaf79_low1, leaf79_high1⟩, ⟨⟨13959, 6⟩, 5758132313758317561867, leaf79_low2, leaf79_high2⟩, ⟨⟨11576, 2⟩, 22671250103178676713984, leaf79_low3, leaf79_high3⟩, ⟨⟨9231, 9⟩, 5879593715351542862730, leaf79_low4, leaf79_high4⟩, ⟨⟨4801, 8⟩, 4583982519277352238008, leaf79_low5, leaf79_high5⟩, ⟨⟨2360, 6⟩, 9350488659539743691211, leaf79_low6, leaf79_high6⟩, ⟨⟨9735, 3⟩, 4708927630329392774871, leaf79_low7, leaf79_high7⟩, ⟨⟨4801, 2⟩, 18022259923152137881880, leaf79_low8, leaf79_high8⟩, ⟨⟨11294, 8⟩, 5044175750589197379375, leaf79_low9, leaf79_high9⟩] }

def tree79 : ProofTree 39 := .leaf leaf79_data

theorem checked79 : CheckTree leSystem77 graph tree79 := by decide +kernel

def tree77 : ProofTree 38 := .split normal77 beta77 tree78 tree79

theorem checked77 : CheckTree geSystem76 graph tree77 := ⟨checked78, checked79⟩

def leaf80_low0 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf80_high0 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf80_low1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf80_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf80_low2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf80_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf80_low3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf80_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf80_data : Leaf 38 := {
  den := 10
  productCount := 7
  products := tab [⟨12, 45, 4⟩, ⟨15, 15, 6⟩, ⟨15, 22, 6⟩, ⟨15, 27, 12⟩, ⟨22, 22, 4⟩, ⟨22, 27, 6⟩, ⟨27, 27, 6⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 4
  halves := tab [⟨⟨4803, 2⟩, 2, leaf80_low0, leaf80_high0⟩, ⟨⟨2360, 6⟩, 3, leaf80_low1, leaf80_high1⟩, ⟨⟨9230, 0⟩, 3, leaf80_low2, leaf80_high2⟩, ⟨⟨4801, 8⟩, 2, leaf80_low3, leaf80_high3⟩] }

def tree80 : ProofTree 38 := .leaf leaf80_data

theorem checked80 : CheckTree leSystem76 graph tree80 := by decide +kernel

def tree76 : ProofTree 37 := .split normal76 beta76 tree77 tree80

theorem checked76 : CheckTree leSystem70 graph tree76 := ⟨checked77, checked80⟩

def tree70 : ProofTree 36 := .split normal70 beta70 tree71 tree76

theorem checked70 : CheckTree geSystem69 graph tree70 := ⟨checked71, checked76⟩

def normal81 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0]

def beta81 : ℤ := 20

def geSystem81 : LinearSystem 37 := leSystem69.append normal81 beta81

def leSystem81 : LinearSystem 37 := leSystem69.append (fun i => -normal81 i) (-beta81)

def leaf82_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf82_high0 : Dual 37 := { den := 3, massCoeff := 5, terms := 8, row := tab [1, 3, 8, 13, 27, 28, 33, 34], coeff := tab [1, 1, 1, 2, 2, 1, 2, 2] }

def leaf82_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf82_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf82_low2 : Dual 37 := { den := 1480329, massCoeff := 1480329, terms := 8, row := tab [1, 3, 5, 21, 28, 29, 34, 35], coeff := tab [1973772, 986886, 493443, 493443, 493443, 493443, 1480329, 2] }

def leaf82_high2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf82_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf82_high3 : Dual 37 := { den := 4, massCoeff := 6, terms := 8, row := tab [1, 2, 3, 8, 27, 32, 33, 34], coeff := tab [1, 1, 4, 1, 1, 1, 1, 3] }

def leaf82_low4 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf82_high4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf82_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf82_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf82_low6 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf82_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf82_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf82_high7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf82_low8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf82_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf82_data : Leaf 37 := {
  den := 5895309932597052616424054151187456086090826165665681439897014401459622387884578868776490395014116841763503051960
  productCount := 80
  products := tab [⟨1, 42, 285554626413659152971265342318597031676778996186211598394838678349020434900221332745139124136908172468323609535⟩, ⟨2, 17, 53920621824766480498114620107366866721028291962777957210669774039154134048822281556910613527032227688747180400⟩, ⟨4, 15, 175605315900232396061944918817750817009192848718493886178294753466521832306519090006619530011441127338104292480⟩, ⟨6, 49, 454414698855842250059845071859466977923057422295345213294489376082832829934967373885455415070549177011200⟩, ⟨10, 15, 33194376799030415922262754120150773807239639196304748432994905940019812252277981138638665985109929958538054000⟩, ⟨10, 17, 1050279938151973185354580426439145925696551078231501079581741685632219654516190527717215428700453826285162470400⟩, ⟨10, 22, 84000692376406503297580979856381543665574299396244762355827523632671897948251637244099090503252278713730495200⟩, ⟨10, 34, 292329982785510836419530502400269955115657516756878842398341915451943073851466253730027789039116870775356614400⟩, ⟨10, 41, 428591609281724468133381886432047617181190261338163861666609598594107439383121517894494253514570703963177390400⟩, ⟨10, 48, 574999185503976387962745688090277326862898341730974086039325264566156696351999807042039297089981397661209660800⟩, ⟨10, 49, 1531707665480963994592747010381002473661587785621596311906104681133907669278656051932277601012374629776000⟩, ⟨10, 50, 1212203644099977011277140907265813701945326374342688671177937050292463155598572712397765627181683099006588485600⟩, ⟨12, 22, 880414018433083148631001820552496775509381423087700993870262547708121380545338336636408729214441293096498617600⟩, ⟨12, 36, 237106159102690385907614319740864905703193269228157062298716081332441335342048497083892131146291624010968710400⟩, ⟨13, 27, 56746408423069750599085332818875932463627635605747069406736960058318361394696390429946570813475627856392754560⟩, ⟨13, 47, 29774350098524251857544773392620088021039191521533956170201491388623831595982673991021348883613755356749284800⟩, ⟨14, 19, 866959017574676745263803695843937857083199988421135782602925778668752743530083742679739276316988758917111528000⟩, ⟨14, 42, 547285529661147730397801811904088458315062403114059005434680833570046520182834623229099256515415053674710795200⟩, ⟨14, 46, 429370223270510425053194801502361824247910838196086207245194686221611185350621821230058157195604606150393732480⟩, ⟨14, 47, 385315118922078553450579420375083492036977772631615903379078123852778997124481663413217456140883892852049568000⟩, ⟨15, 15, 2261727047106766754310853918465820271183090284258409576249645364728293320857098971468904728404320359740992841600⟩, ⟨15, 22, 1173509190808973516675103895481570536348661279968868364390202950348799355553324189737993376140734371905235062400⟩, ⟨15, 27, 2336940269360915116725897911630065048162959799655281443591396126432684456661430807434815174004568007651833400000⟩, ⟨15, 43, 24744265769182799025367744519365277767747156017896005547533663357597140214080039665151005577987507075073907200⟩, ⟨15, 44, 6847063088859235618808205727919602123305179931781327899767590354178302736358384959607696955813616214444086400⟩, ⟨15, 50, 1235073406766555324312478444164518535498795013955371999186823374824571508931529775198810057954141354968883852800⟩, ⟨16, 16, 182985681982023539756084882631567990347925071780115568689740339789194236286241696835507723098484536969819491200⟩, ⟨16, 17, 94958195750461238138961586014584334413408213496865342094494957770966743452422595171364731473109104332397719040⟩, ⟨16, 25, 580485603071740081611416387652027956481794774855890915308045956152121402189708245098608037186157690753196414400⟩, ⟨16, 28, 53920621824766480498114620107366866721028291962777957210669774039154134048822281556910613527032227688747180400⟩, ⟨16, 47, 368039355928409878239117573491070100509780698830311898630526948038721368990069602454282053737291482219068912000⟩, ⟨17, 17, 1361837143716087969459981003076434907418230255367911770362285843209761148499535800051335130700972007928155737600⟩, ⟨17, 27, 2337051669247572349272646850331776120313871178040403461914679838270467437764166858815751428776269592386863420800⟩, ⟨17, 30, 481589628917538744129639686818097311033259261173656271350132291699938143729950743820970662787916009178744769920⟩, ⟨17, 36, 1193100743233721806577329848089990669985927603112896386534502619215569251810448579211641194550522625366882055200⟩, ⟨17, 47, 388772541070244231281541376255205862830390654267121213647236338369512041098679715095736056017607499674397688448⟩, ⟨17, 48, 1241120277791116182693445290892374195403317878160783857199977956831056559158856726362574121885373381186601766400⟩, ⟨17, 49, 1561297472655028071761015986717908203266413913298377149749745339746721794707902816571878418304659139669400⟩, ⟨19, 20, 1841915356651072575478568580088253008395571097745693130844557781737900166537322507703405629319774297509236342400⟩, ⟨19, 46, 181506198260708185584786488046144625251408864570927442170563278785330007881914084058566104647645429822547980000⟩, ⟨20, 20, 56746408423069750599085332818875932463627635605747069406736960058318361394696390429946570813475627856392754560⟩, ⟨20, 46, 83675528405917187800945182515002002206223689205033492307998513863771232536839050261218706927110656989677344896⟩, ⟨20, 48, 113486428643007330788331750256369575618185854613992647530190486934146762374961316670944594225081000660679644800⟩, ⟨20, 49, 3559722842682016881288171823008363290744248708483709864541561717048634583351513506166633977771775675904000⟩, ⟨22, 22, 783594111004152273185477400688020260441554797426538510049414950937987941815768317371178677161274159669214822400⟩, ⟨22, 25, 1321136196601410553706057613982000797528137640012928987633197256412788527640663649317818906207375212349814549200⟩, ⟨22, 47, 1195554673186896882279874746995975842075573690326209624680398346527818468700227371024088009018952330478702051200⟩, ⟨22, 49, 3281098908051217699747074076178221308727790387081532789322017835424038177270066917156408447291778855951200⟩, ⟨22, 50, 1619035288485517015416295473371610057242567071972672784161424446765143670306673629802409653456997234017127981600⟩, ⟨25, 34, 264273024667591118211449126595186574366051306815270355800340133911440491476066906389272248366971745821629858880⟩, ⟨25, 41, 1033265994709431940269247329541312603001095556092459033803314981802629613901876150952927971902957355251318728640⟩, ⟨25, 46, 838949572391494881186050037978210634008204296487529857318831253511762270277573344839316930466747583629020232480⟩, ⟨25, 49, 1578624837216416945778470792680961107989960744820816379117643022718189525815119390459932950953294213030400⟩, ⟨26, 48, 588355421108563060658070372429019703409756479168036259650688153188375115369717510002218271352846662738159520000⟩, ⟨27, 27, 1511899747991853246537541057770645871798967950287191036376910416969935596281614674503486280396342758170578996800⟩, ⟨27, 41, 223482768974805561001336063817548425381447108126337223959865311834611818332199364779666124561712657854188749440⟩, ⟨27, 46, 474652474966205751315958802905455825604944497744687175259384802043615854450776303460132635295135502548318236800⟩, ⟨27, 47, 435130859297004423575261474009290714936044184664703388030230367008031138895575364183069141541955310427921690720⟩, ⟨27, 48, 1098673518635544893543402138187681247976346167144602982680435032240219385891760670268687773805347572664048609120⟩, ⟨28, 46, 285554626413659152971265342318597031676778996186211598394838678349020434900221332745139124136908172468323609535⟩, ⟨30, 49, 3559722842682016881288171823008363290744248708483709864541561717048634583351513506166633977771775675904000⟩, ⟨34, 48, 387700048091422173123774496091138167422893302365505982471559845315697551845561627287341819505779112304905580800⟩, ⟨35, 49, 1578624837216416945778470792680961107989960744820816379117643022718189525815119390459932950953294213030400⟩, ⟨36, 41, 56746408423069750599085332818875932463627635605747069406736960058318361394696390429946570813475627856392754560⟩, ⟨40, 48, 475661622356375211826888873709974706918019749148417774122485439445643314543155970311328835221350311738385884800⟩, ⟨41, 41, 268362644500355151103685490578417181017824607282195922133181724145922288305641193769293743682263187048057430400⟩, ⟨41, 47, 1520618594317488577010322355408811638217358709849769904406719024490431399366257993112876032270273934291124188000⟩, ⟨42, 42, 321122332922829906467702828347538749941197611332967457399891521718621262865613752170378247877330676992525174400⟩, ⟨42, 48, 727507737300962783685200377959253384752370373262331814167221121504161876698436230027423767190256098972146354560⟩, ⟨42, 49, 156004175722544319797476735768946497861506655858739297926454187327675470995084011382873975467636850214400⟩, ⟨42, 50, 1841915356651072575478568580088253008395571097745693130844557781737900166537322507703405629319774297509236342400⟩, ⟨43, 47, 53351324158441645862387919744242329666658460825916048160180047918077091909543614934137801619507000548745324800⟩, ⟨43, 49, 1561297472655028071761015986717908203266413913298377149749745339746721794707902816571878418304659139669400⟩, ⟨44, 46, 305118293800773479294322040089992177428172417366699173766353176078614643933693058421852787820248908868425203200⟩, ⟨44, 48, 373121602500493789100877539983466925833275944383779957069613626262501180759782876596343486009843263331415088000⟩, ⟨44, 49, 1669431076471961972235351237316839877125691669140427572028889306169034239784877859760939256510449626864000⟩, ⟨47, 48, 619008738548319196118355838832571629957404791732690948778489005969489458880479792273333843290329973866817630992⟩, ⟨48, 49, 384937511157865175729394415735368879419010009131155349984994804113127631444015470807801506889267418891200⟩, ⟨48, 50, 596224447174163656391949208369866035046691921861553029439205096909036974497882152860452274239051918413171436800⟩, ⟨49, 50, 1561297472655028071761015986717908203266413913298377149749745339746721794707902816571878418304659139669400⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨7104, 0⟩, 358545858028544675000328639591130323116514053690893114302215854195638561534780832060299190766885643453907176960, leaf82_low0, leaf82_high0⟩, ⟨⟨13959, 6⟩, 169730940100992376232069053696893783920319383529665738628595833827663684913759197223288687493921023818705136000, leaf82_low1, leaf82_high1⟩, ⟨⟨7088, 6⟩, 882533131662844590987105558643529555114634718752054389476032229782562673054576265003327407029269994107239280000, leaf82_low2, leaf82_high2⟩, ⟨⟨13831, 3⟩, 869801506156888800166307970256540932024456381825795244185230453352912588590838115606558093616388722061102057600, leaf82_low3, leaf82_high3⟩, ⟨⟨11576, 2⟩, 935904126390704450821874731596512143640558325779255779557698511215704000285591886014507859715491129062448587200, leaf82_low4, leaf82_high4⟩, ⟨⟨4801, 8⟩, 1393663826578204207239972301017744454775587596449373923330728385625668636252126250784752426615008707849180958400, leaf82_low5, leaf82_high5⟩, ⟨⟨11576, 6⟩, 28376997927835388051956029514988098330521106720884348118892396124897803398337277738735148394491088137840473600, leaf82_low6, leaf82_high6⟩, ⟨⟨9278, 0⟩, 26960310912383240249057310053683433360514145981388978605334887019577067024411140778455306763516113844373590200, leaf82_low7, leaf82_high7⟩, ⟨⟨2360, 6⟩, 1229793234838654887675382556816433361807720452936369923692285850314997372830157903566566274619144419428705792000, leaf82_low8, leaf82_high8⟩] }

def tree82 : ProofTree 37 := .leaf leaf82_data

theorem checked82 : CheckTree geSystem81 graph tree82 := by decide +kernel

def leaf83_low0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf83_high0 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [13], coeff := tab [1] }

def leaf83_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf83_high1 : Dual 37 := { den := 4, massCoeff := 6, terms := 8, row := tab [1, 2, 3, 8, 27, 32, 33, 34], coeff := tab [1, 1, 4, 1, 1, 1, 1, 3] }

def leaf83_low2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf83_high2 : Dual 37 := { den := 493443, massCoeff := 493443, terms := 2, row := tab [12, 35], coeff := tab [493443, 1] }

def leaf83_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf83_high3 : Dual 37 := { den := 1, massCoeff := 3, terms := 5, row := tab [1, 3, 8, 13, 34], coeff := tab [2, 1, 1, 1, 1] }

def leaf83_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf83_high4 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf83_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf83_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf83_low6 : Dual 37 := { den := 3, massCoeff := 0, terms := 5, row := tab [13, 27, 32, 33, 34], coeff := tab [2, 1, 1, 1, 2] }

def leaf83_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf83_low7 : Dual 37 := { den := 4, massCoeff := 2, terms := 8, row := tab [1, 2, 3, 8, 27, 32, 33, 34], coeff := tab [1, 1, 4, 1, 1, 1, 1, 3] }

def leaf83_high7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf83_low8 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf83_high8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf83_low9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf83_high9 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf83_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf83_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf83_low11 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf83_high11 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf83_low12 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf83_high12 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf83_low13 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf83_high13 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf83_data : Leaf 37 := {
  den := 824305116421314
  productCount := 60
  products := tab [⟨1, 46, 6405580960200⟩, ⟨1, 47, 15021920776896⟩, ⟨2, 15, 30043841553792⟩, ⟨2, 17, 29165157734832⟩, ⟨4, 22, 127533866533020⟩, ⟨4, 23, 8616339816696⟩, ⟨4, 48, 34518520841832⟩, ⟨10, 17, 49434118468632⟩, ⟨10, 18, 81302538544488⟩, ⟨10, 41, 32947218716580⟩, ⟨10, 46, 55093919547492⟩, ⟨10, 48, 23611679806068⟩, ⟨12, 14, 24357459687408⟩, ⟨12, 22, 196903926976068⟩, ⟨12, 33, 60121288549656⟩, ⟨13, 15, 13144180679784⟩, ⟨13, 19, 58436638619760⟩, ⟨13, 27, 22865899924728⟩, ⟨13, 46, 31482239741424⟩, ⟨14, 22, 7124780054016⟩, ⟨14, 23, 31482239741424⟩, ⟨14, 27, 15741119870712⟩, ⟨15, 15, 423417601973146⟩, ⟨15, 22, 342754520159902⟩, ⟨15, 23, 9721719244944⟩, ⟨15, 27, 854921962737540⟩, ⟨15, 34, 7510960388448⟩, ⟨15, 36, 1438398187632⟩, ⟨15, 42, 14635740442464⟩, ⟨15, 44, 31482239741424⟩, ⟨15, 49, 100964648⟩, ⟨16, 28, 37781497551528⟩, ⟨17, 17, 58463219407284⟩, ⟨17, 21, 8616339816696⟩, ⟨17, 30, 6405580960200⟩, ⟨17, 33, 8616339816696⟩, ⟨17, 40, 7124780054016⟩, ⟨17, 48, 22865899924728⟩, ⟨19, 22, 34438778479260⟩, ⟨20, 22, 39352799676780⟩, ⟨20, 25, 22865899924728⟩, ⟨20, 48, 31482239741424⟩, ⟨22, 27, 264897551738930⟩, ⟨22, 28, 206905503405348⟩, ⟨22, 30, 47969139493476⟩, ⟨22, 33, 8616339816696⟩, ⟨22, 38, 31482239741424⟩, ⟨22, 45, 236949344959140⟩, ⟨25, 25, 47969139493476⟩, ⟨25, 34, 15741119870712⟩, ⟨25, 41, 15021920776896⟩, ⟨25, 43, 8616339816696⟩, ⟨27, 27, 467408118218810⟩, ⟨27, 41, 15741119870712⟩, ⟨27, 45, 45065762330688⟩, ⟨27, 48, 77880077109648⟩, ⟨27, 49, 17461672⟩, ⟨28, 28, 15021920776896⟩, ⟨28, 41, 15021920776896⟩, ⟨28, 46, 8616339816696⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨7152, 0⟩, 15741119870712, leaf83_low0, leaf83_high0⟩, ⟨⟨13831, 3⟩, 17618859967824, leaf83_low1, leaf83_high1⟩, ⟨⟨6640, 3⟩, 23128954388028, leaf83_low2, leaf83_high2⟩, ⟨⟨13831, 6⟩, 43081699083480, leaf83_low3, leaf83_high3⟩, ⟨⟨6624, 3⟩, 2263920431544, leaf83_low4, leaf83_high4⟩, ⟨⟨9230, 0⟩, 198699300522259, leaf83_low5, leaf83_high5⟩, ⟨⟨9246, 0⟩, 41423629941108, leaf83_low6, leaf83_high6⟩, ⟨⟨2544, 3⟩, 17329224717000, leaf83_low7, leaf83_high7⟩, ⟨⟨4803, 2⟩, 111556272986532, leaf83_low8, leaf83_high8⟩, ⟨⟨2360, 6⟩, 156448372059389, leaf83_low9, leaf83_high9⟩, ⟨⟨4801, 8⟩, 109125843175296, leaf83_low10, leaf83_high10⟩, ⟨⟨11576, 2⟩, 44959439180592, leaf83_low11, leaf83_high11⟩, ⟨⟨3384, 6⟩, 35417519709102, leaf83_low12, leaf83_high12⟩, ⟨⟨4803, 8⟩, 7510960388448, leaf83_low13, leaf83_high13⟩] }

def tree83 : ProofTree 37 := .leaf leaf83_data

theorem checked83 : CheckTree leSystem81 graph tree83 := by decide +kernel

def tree81 : ProofTree 36 := .split normal81 beta81 tree82 tree83

theorem checked81 : CheckTree leSystem69 graph tree81 := ⟨checked82, checked83⟩

def tree69 : ProofTree 35 := .split normal69 beta69 tree70 tree81

theorem checked69 : CheckTree leSystem3 graph tree69 := ⟨checked70, checked81⟩

def tree3 : ProofTree 34 := .split normal3 beta3 tree4 tree69

theorem checked3 : CheckTree geSystem2 graph tree3 := ⟨checked4, checked69⟩

def normal84 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta84 : ℤ := 20

def geSystem84 : LinearSystem 35 := leSystem2.append normal84 beta84

def leSystem84 : LinearSystem 35 := leSystem2.append (fun i => -normal84 i) (-beta84)

def normal85 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1]

def beta85 : ℤ := 20

def geSystem85 : LinearSystem 36 := geSystem84.append normal85 beta85

def leSystem85 : LinearSystem 36 := geSystem84.append (fun i => -normal85 i) (-beta85)

def normal86 : IVec := tab [1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta86 : ℤ := 20

def geSystem86 : LinearSystem 37 := geSystem85.append normal86 beta86

def leSystem86 : LinearSystem 37 := geSystem85.append (fun i => -normal86 i) (-beta86)

def leaf87_low0 : Dual 37 := { den := 4, massCoeff := 2, terms := 8, row := tab [0, 1, 2, 8, 27, 32, 33, 36], coeff := tab [4, 1, 1, 1, 1, 1, 3, 1] }

def leaf87_high0 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf87_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf87_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf87_low2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf87_high2 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf87_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf87_high3 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf87_low4 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf87_high4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf87_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf87_high5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf87_low6 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf87_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf87_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf87_high7 : Dual 37 := { den := 4, massCoeff := 6, terms := 8, row := tab [0, 1, 2, 8, 27, 32, 33, 36], coeff := tab [4, 1, 1, 1, 1, 1, 3, 1] }

def leaf87_low8 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 32], coeff := tab [1, 1, 1] }

def leaf87_high8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf87_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf87_high9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf87_low10 : Dual 37 := { den := 4, massCoeff := 2, terms := 7, row := tab [1, 2, 8, 27, 32, 33, 36], coeff := tab [1, 1, 5, 1, 1, 3, 1] }

def leaf87_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf87_low11 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf87_high11 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf87_low12 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf87_high12 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf87_data : Leaf 37 := {
  den := 306453
  productCount := 70
  products := tab [⟨1, 16, 72892⟩, ⟨1, 25, 8552⟩, ⟨1, 42, 34004⟩, ⟨4, 25, 33046⟩, ⟨4, 46, 6540⟩, ⟨10, 33, 52212⟩, ⟨10, 45, 21968⟩, ⟨11, 20, 3024⟩, ⟨11, 23, 16936⟩, ⟨11, 40, 7993⟩, ⟨11, 41, 45887⟩, ⟨12, 22, 69498⟩, ⟨12, 27, 5748⟩, ⟨12, 45, 1516⟩, ⟨12, 46, 6362⟩, ⟨13, 19, 19080⟩, ⟨14, 14, 50753⟩, ⟨14, 22, 84530⟩, ⟨14, 27, 2564⟩, ⟨14, 42, 13398⟩, ⟨14, 47, 28124⟩, ⟨14, 49, 19072⟩, ⟨14, 50, 21762⟩, ⟨15, 15, 76309⟩, ⟨15, 27, 129466⟩, ⟨15, 45, 22582⟩, ⟨15, 46, 52212⟩, ⟨15, 47, 59268⟩, ⟨15, 48, 19072⟩, ⟨16, 17, 2092⟩, ⟨16, 25, 38794⟩, ⟨16, 50, 24674⟩, ⟨17, 17, 48892⟩, ⟨17, 19, 28798⟩, ⟨17, 25, 20⟩, ⟨17, 27, 26766⟩, ⟨17, 36, 63368⟩, ⟨17, 45, 59906⟩, ⟨17, 46, 29088⟩, ⟨17, 47, 13396⟩, ⟨19, 20, 24328⟩, ⟨19, 25, 9148⟩, ⟨20, 46, 19960⟩, ⟨20, 48, 19960⟩, ⟨20, 49, 19960⟩, ⟨21, 47, 17784⟩, ⟨22, 22, 89834⟩, ⟨22, 25, 42206⟩, ⟨22, 45, 22582⟩, ⟨22, 46, 57886⟩, ⟨22, 47, 51344⟩, ⟨25, 25, 9148⟩, ⟨25, 28, 13416⟩, ⟨25, 42, 15510⟩, ⟨25, 47, 45156⟩, ⟨27, 27, 24674⟩, ⟨27, 38, 19960⟩, ⟨27, 44, 18048⟩, ⟨27, 45, 49348⟩, ⟨27, 46, 23882⟩, ⟨28, 28, 17784⟩, ⟨28, 40, 8982⟩, ⟨28, 41, 17784⟩, ⟨28, 46, 60770⟩, ⟨36, 50, 19960⟩, ⟨41, 47, 4186⟩, ⟨42, 47, 26236⟩, ⟨42, 50, 30422⟩, ⟨44, 47, 8718⟩, ⟨47, 50, 24326⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨3384, 6⟩, 25017, leaf87_low0, leaf87_high0⟩, ⟨⟨13959, 6⟩, 13727, leaf87_low1, leaf87_high1⟩, ⟨⟨13959, 3⟩, 13425, leaf87_low2, leaf87_high2⟩, ⟨⟨2360, 6⟩, 21229, leaf87_low3, leaf87_high3⟩, ⟨⟨11576, 2⟩, 41664, leaf87_low4, leaf87_high4⟩, ⟨⟨2544, 3⟩, 15956, leaf87_low5, leaf87_high5⟩, ⟨⟨13831, 3⟩, 8490, leaf87_low6, leaf87_high6⟩, ⟨⟨12935, 6⟩, 15160, leaf87_low7, leaf87_high7⟩, ⟨⟨9246, 0⟩, 61120, leaf87_low8, leaf87_high8⟩, ⟨⟨4803, 2⟩, 24519, leaf87_low9, leaf87_high9⟩, ⟨⟨6849, 8⟩, 18004, leaf87_low10, leaf87_high10⟩, ⟨⟨4801, 8⟩, 39250, leaf87_low11, leaf87_high11⟩, ⟨⟨4803, 8⟩, 8892, leaf87_low12, leaf87_high12⟩] }

def tree87 : ProofTree 37 := .leaf leaf87_data

theorem checked87 : CheckTree geSystem86 graph tree87 := by decide +kernel

def leaf88_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf88_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf88_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf88_high1 : Dual 37 := { den := 3, massCoeff := 5, terms := 7, row := tab [0, 2, 3, 8, 27, 32, 36], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf88_low2 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf88_high2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf88_low3 : Dual 37 := { den := 2, massCoeff := 0, terms := 4, row := tab [13, 27, 32, 36], coeff := tab [1, 1, 1, 1] }

def leaf88_high3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf88_low4 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf88_high4 : Dual 37 := { den := 1, massCoeff := 3, terms := 5, row := tab [1, 3, 8, 13, 36], coeff := tab [2, 1, 1, 1, 1] }

def leaf88_low5 : Dual 37 := { den := 3, massCoeff := 2, terms := 6, row := tab [1, 2, 8, 27, 32, 33], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf88_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf88_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf88_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf88_low7 : Dual 37 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 1, 3, 8, 27, 28, 32, 33], coeff := tab [3, 1, 1, 1, 1, 1, 2, 2] }

def leaf88_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf88_low8 : Dual 37 := { den := 3, massCoeff := 2, terms := 7, row := tab [1, 2, 3, 8, 27, 32, 36], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf88_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf88_data : Leaf 37 := {
  den := 356145
  productCount := 64
  products := tab [⟨1, 16, 34888⟩, ⟨1, 42, 6564⟩, ⟨2, 17, 46552⟩, ⟨4, 14, 29412⟩, ⟨4, 15, 52990⟩, ⟨4, 45, 11978⟩, ⟨4, 47, 35976⟩, ⟨10, 17, 39988⟩, ⟨10, 27, 29448⟩, ⟨10, 33, 87982⟩, ⟨10, 46, 84950⟩, ⟨10, 47, 14320⟩, ⟨10, 50, 26316⟩, ⟨11, 23, 65688⟩, ⟨11, 41, 3532⟩, ⟨12, 22, 159576⟩, ⟨12, 27, 41430⟩, ⟨12, 36, 44962⟩, ⟨12, 46, 38578⟩, ⟨12, 50, 5394⟩, ⟨13, 19, 13368⟩, ⟨13, 27, 19512⟩, ⟨13, 46, 30642⟩, ⟨13, 50, 19512⟩, ⟨14, 15, 76998⟩, ⟨14, 22, 4008⟩, ⟨14, 27, 13490⟩, ⟨14, 49, 3532⟩, ⟨15, 15, 32368⟩, ⟨15, 42, 26620⟩, ⟨15, 45, 44254⟩, ⟨15, 46, 29652⟩, ⟨15, 47, 73966⟩, ⟨15, 48, 3532⟩, ⟨16, 22, 17122⟩, ⟨16, 25, 36036⟩, ⟨16, 28, 13522⟩, ⟨17, 17, 98078⟩, ⟨17, 19, 6564⟩, ⟨17, 25, 11958⟩, ⟨17, 27, 20476⟩, ⟨17, 44, 44314⟩, ⟨17, 45, 46112⟩, ⟨19, 20, 13672⟩, ⟨20, 46, 11958⟩, ⟨20, 47, 23088⟩, ⟨20, 48, 19512⟩, ⟨20, 49, 19512⟩, ⟨21, 27, 88508⟩, ⟨22, 22, 83022⟩, ⟨22, 25, 3986⟩, ⟨22, 43, 2556⟩, ⟨22, 45, 44254⟩, ⟨22, 46, 1452⟩, ⟨22, 49, 2556⟩, ⟨22, 50, 62888⟩, ⟨25, 42, 38578⟩, ⟨25, 47, 69220⟩, ⟨27, 27, 27072⟩, ⟨27, 41, 6926⟩, ⟨27, 46, 6926⟩, ⟨27, 50, 27072⟩, ⟨28, 40, 44254⟩, ⟨28, 46, 50818⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨11576, 2⟩, 44576, leaf88_low0, leaf88_high0⟩, ⟨⟨13831, 3⟩, 4980, leaf88_low1, leaf88_high1⟩, ⟨⟨4803, 2⟩, 49614, leaf88_low2, leaf88_high2⟩, ⟨⟨9246, 0⟩, 74448, leaf88_low3, leaf88_high3⟩, ⟨⟨13831, 6⟩, 40777, leaf88_low4, leaf88_high4⟩, ⟨⟨6849, 8⟩, 34610, leaf88_low5, leaf88_high5⟩, ⟨⟨4801, 8⟩, 25178, leaf88_low6, leaf88_high6⟩, ⟨⟨3384, 6⟩, 37903, leaf88_low7, leaf88_high7⟩, ⟨⟨2544, 3⟩, 44059, leaf88_low8, leaf88_high8⟩] }

def tree88 : ProofTree 37 := .leaf leaf88_data

theorem checked88 : CheckTree leSystem86 graph tree88 := by decide +kernel

def tree86 : ProofTree 36 := .split normal86 beta86 tree87 tree88

theorem checked86 : CheckTree geSystem85 graph tree86 := ⟨checked87, checked88⟩

def leaf89_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf89_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf89_low1 : Dual 36 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 1, 3, 8, 32, 33, 35], coeff := tab [3, 1, 1, 1, 1, 2, 1] }

def leaf89_high1 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf89_low2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf89_high2 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf89_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf89_high3 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf89_low4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf89_high4 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf89_low5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf89_high5 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf89_low6 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf89_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 3, row := tab [32, 33, 35], coeff := tab [1, 1, 1] }

def leaf89_low7 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [32, 33, 35], coeff := tab [1, 1, 1] }

def leaf89_high7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf89_low8 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf89_high8 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf89_low9 : Dual 36 := { den := 3, massCoeff := 2, terms := 6, row := tab [1, 2, 8, 32, 33, 35], coeff := tab [1, 1, 4, 1, 2, 1] }

def leaf89_high9 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf89_low10 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf89_high10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf89_low11 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf89_high11 : Dual 36 := { den := 3, massCoeff := 5, terms := 7, row := tab [0, 1, 2, 8, 32, 33, 35], coeff := tab [3, 1, 1, 1, 1, 2, 1] }

def leaf89_data : Leaf 36 := {
  den := 11357
  productCount := 60
  products := tab [⟨1, 16, 820⟩, ⟨1, 26, 626⟩, ⟨1, 46, 2026⟩, ⟨1, 49, 626⟩, ⟨2, 17, 1202⟩, ⟨4, 14, 1208⟩, ⟨4, 15, 1094⟩, ⟨4, 16, 328⟩, ⟨4, 42, 2126⟩, ⟨4, 47, 340⟩, ⟨5, 27, 1912⟩, ⟨9, 14, 384⟩, ⟨10, 45, 484⟩, ⟨10, 46, 910⟩, ⟨10, 47, 426⟩, ⟨10, 49, 1636⟩, ⟨11, 23, 1068⟩, ⟨11, 28, 1542⟩, ⟨12, 17, 8⟩, ⟨12, 22, 3430⟩, ⟨12, 27, 2610⟩, ⟨12, 45, 724⟩, ⟨12, 46, 484⟩, ⟨14, 15, 1736⟩, ⟨15, 15, 2860⟩, ⟨15, 22, 2694⟩, ⟨15, 27, 6172⟩, ⟨15, 46, 1110⟩, ⟨15, 47, 1594⟩, ⟨15, 49, 384⟩, ⟨16, 17, 484⟩, ⟨16, 25, 428⟩, ⟨16, 28, 598⟩, ⟨17, 17, 1844⟩, ⟨17, 19, 726⟩, ⟨17, 25, 1592⟩, ⟨17, 45, 216⟩, ⟨17, 47, 968⟩, ⟨19, 20, 1202⟩, ⟨19, 27, 2182⟩, ⟨20, 46, 534⟩, ⟨20, 47, 534⟩, ⟨21, 22, 560⟩, ⟨22, 22, 3110⟩, ⟨22, 25, 1152⟩, ⟨22, 28, 560⟩, ⟨22, 44, 408⟩, ⟨22, 46, 726⟩, ⟨22, 47, 242⟩, ⟨25, 28, 484⟩, ⟨25, 42, 2076⟩, ⟨25, 46, 1066⟩, ⟨25, 47, 1978⟩, ⟨26, 28, 916⟩, ⟨27, 27, 328⟩, ⟨27, 41, 1968⟩, ⟨27, 45, 2026⟩, ⟨27, 47, 1082⟩, ⟨28, 40, 484⟩, ⟨28, 49, 916⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨11576, 2⟩, 868, leaf89_low0, leaf89_high0⟩, ⟨⟨3384, 6⟩, 818, leaf89_low1, leaf89_high1⟩, ⟨⟨13959, 6⟩, 631, leaf89_low2, leaf89_high2⟩, ⟨⟨2544, 3⟩, 547, leaf89_low3, leaf89_high3⟩, ⟨⟨2360, 6⟩, 1859, leaf89_low4, leaf89_high4⟩, ⟨⟨4801, 8⟩, 1664, leaf89_low5, leaf89_high5⟩, ⟨⟨6624, 0⟩, 263, leaf89_low6, leaf89_high6⟩, ⟨⟨9246, 0⟩, 1722, leaf89_low7, leaf89_high7⟩, ⟨⟨13831, 3⟩, 379, leaf89_low8, leaf89_high8⟩, ⟨⟨6849, 8⟩, 726, leaf89_low9, leaf89_high9⟩, ⟨⟨4803, 2⟩, 1638, leaf89_low10, leaf89_high10⟩, ⟨⟨12935, 6⟩, 242, leaf89_low11, leaf89_high11⟩] }

def tree89 : ProofTree 36 := .leaf leaf89_data

theorem checked89 : CheckTree leSystem85 graph tree89 := by decide +kernel

def tree85 : ProofTree 35 := .split normal85 beta85 tree86 tree89

theorem checked85 : CheckTree geSystem84 graph tree85 := ⟨checked86, checked89⟩

def normal90 : IVec := tab [1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta90 : ℤ := 20

def geSystem90 : LinearSystem 36 := leSystem84.append normal90 beta90

def leSystem90 : LinearSystem 36 := leSystem84.append (fun i => -normal90 i) (-beta90)

def normal91 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1]

def beta91 : ℤ := 20

def geSystem91 : LinearSystem 37 := geSystem90.append normal91 beta91

def leSystem91 : LinearSystem 37 := geSystem90.append (fun i => -normal91 i) (-beta91)

def leaf92_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf92_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf92_low1 : Dual 37 := { den := 4, massCoeff := 2, terms := 7, row := tab [1, 2, 8, 27, 32, 33, 35], coeff := tab [1, 1, 5, 1, 1, 3, 1] }

def leaf92_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf92_low2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf92_high2 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf92_low3 : Dual 37 := { den := 4, massCoeff := 2, terms := 8, row := tab [0, 1, 2, 8, 27, 32, 33, 35], coeff := tab [4, 1, 1, 1, 1, 1, 3, 1] }

def leaf92_high3 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf92_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf92_high4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf92_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf92_high5 : Dual 37 := { den := 4, massCoeff := 6, terms := 8, row := tab [1, 2, 8, 27, 29, 33, 35, 36], coeff := tab [1, 1, 5, 5, 1, 2, 1, 3] }

def leaf92_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 29, 34], coeff := tab [1, 1, 1] }

def leaf92_high6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf92_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [33, 34, 36], coeff := tab [1, 1, 1] }

def leaf92_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf92_low8 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf92_high8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf92_low9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf92_high9 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf92_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf92_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf92_low11 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf92_high11 : Dual 37 := { den := 4, massCoeff := 6, terms := 8, row := tab [0, 1, 2, 8, 27, 32, 33, 35], coeff := tab [4, 1, 1, 1, 1, 1, 3, 1] }

def leaf92_data : Leaf 37 := {
  den := 3910284
  productCount := 77
  products := tab [⟨1, 42, 343660⟩, ⟨4, 14, 380316⟩, ⟨5, 27, 1033652⟩, ⟨5, 49, 23944⟩, ⟨7, 49, 596824⟩, ⟨10, 25, 977592⟩, ⟨10, 33, 510604⟩, ⟨10, 41, 829608⟩, ⟨10, 43, 180908⟩, ⟨10, 45, 196⟩, ⟨11, 20, 144920⟩, ⟨11, 48, 778892⟩, ⟨11, 49, 136260⟩, ⟨12, 22, 606036⟩, ⟨12, 27, 302884⟩, ⟨12, 36, 328500⟩, ⟨12, 41, 91232⟩, ⟨12, 46, 837468⟩, ⟨12, 47, 240644⟩, ⟨14, 14, 796488⟩, ⟨14, 22, 1181668⟩, ⟨14, 42, 661228⟩, ⟨14, 47, 919534⟩, ⟨14, 49, 541020⟩, ⟨15, 15, 568268⟩, ⟨15, 27, 849056⟩, ⟨15, 33, 150624⟩, ⟨15, 43, 855480⟩, ⟨15, 46, 454448⟩, ⟨15, 47, 614652⟩, ⟨16, 22, 63368⟩, ⟨16, 25, 977592⟩, ⟨16, 28, 942016⟩, ⟨17, 17, 800856⟩, ⟨17, 19, 498076⟩, ⟨17, 27, 293940⟩, ⟨17, 36, 1159304⟩, ⟨17, 45, 941820⟩, ⟨17, 48, 592482⟩, ⟨18, 50, 290710⟩, ⟨19, 20, 1159304⟩, ⟨19, 48, 808584⟩, ⟨19, 50, 1064336⟩, ⟨20, 44, 85008⟩, ⟨20, 46, 85008⟩, ⟨21, 27, 196⟩, ⟨22, 22, 1265108⟩, ⟨22, 25, 1724784⟩, ⟨22, 33, 292648⟩, ⟨22, 42, 122748⟩, ⟨22, 45, 196⟩, ⟨22, 46, 913472⟩, ⟨22, 47, 1297248⟩, ⟨25, 28, 196⟩, ⟨25, 41, 85008⟩, ⟨25, 42, 661228⟩, ⟨25, 47, 1852454⟩, ⟨25, 48, 457508⟩, ⟨25, 49, 496348⟩, ⟨27, 41, 879236⟩, ⟨27, 44, 849056⟩, ⟨27, 48, 178360⟩, ⟨28, 33, 196⟩, ⟨28, 46, 343856⟩, ⟨33, 47, 396670⟩, ⟨33, 49, 178360⟩, ⟨33, 50, 422550⟩, ⟨41, 50, 471008⟩, ⟨42, 48, 301772⟩, ⟨43, 47, 23944⟩, ⟨45, 47, 392⟩, ⟨45, 49, 392⟩, ⟨45, 50, 196⟩, ⟨46, 47, 218310⟩, ⟨46, 50, 336034⟩, ⟨47, 50, 93780⟩, ⟨48, 48, 169432⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨11576, 2⟩, 622156, leaf92_low0, leaf92_high0⟩, ⟨⟨6849, 8⟩, 754271, leaf92_low1, leaf92_high1⟩, ⟨⟨4801, 8⟩, 317901, leaf92_low2, leaf92_high2⟩, ⟨⟨3384, 6⟩, 701290, leaf92_low3, leaf92_high3⟩, ⟨⟨2544, 3⟩, 126214, leaf92_low4, leaf92_high4⟩, ⟨⟨9247, 8⟩, 441346, leaf92_low5, leaf92_high5⟩, ⟨⟨11294, 0⟩, 29956, leaf92_low6, leaf92_high6⟩, ⟨⟨13959, 6⟩, 94877, leaf92_low7, leaf92_high7⟩, ⟨⟨4803, 2⟩, 173052, leaf92_low8, leaf92_high8⟩, ⟨⟨13959, 3⟩, 189257, leaf92_low9, leaf92_high9⟩, ⟨⟨13831, 3⟩, 274214, leaf92_low10, leaf92_high10⟩, ⟨⟨12935, 6⟩, 185750, leaf92_low11, leaf92_high11⟩] }

def tree92 : ProofTree 37 := .leaf leaf92_data

theorem checked92 : CheckTree geSystem91 graph tree92 := by decide +kernel

def leaf93_low0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf93_high0 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf93_low1 : Dual 37 := { den := 4, massCoeff := 2, terms := 7, row := tab [1, 2, 8, 27, 32, 33, 35], coeff := tab [1, 1, 5, 1, 1, 3, 1] }

def leaf93_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf93_low2 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf93_high2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf93_low3 : Dual 37 := { den := 4, massCoeff := 2, terms := 9, row := tab [0, 1, 2, 8, 27, 29, 33, 35, 36], coeff := tab [4, 1, 1, 1, 1, 1, 2, 1, 1] }

def leaf93_high3 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf93_low4 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf93_high4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf93_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf93_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf93_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf93_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf93_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf93_high7 : Dual 37 := { den := 4, massCoeff := 6, terms := 7, row := tab [1, 2, 8, 27, 32, 33, 35], coeff := tab [1, 1, 5, 1, 1, 3, 1] }

def leaf93_low8 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 34], coeff := tab [1, 1, 1] }

def leaf93_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf93_low9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf93_high9 : Dual 37 := { den := 3, massCoeff := 4, terms := 5, row := tab [1, 3, 5, 21, 28], coeff := tab [1, 2, 2, 1, 1] }

def leaf93_data : Leaf 37 := {
  den := 15932
  productCount := 65
  products := tab [⟨1, 42, 1668⟩, ⟨2, 17, 4818⟩, ⟨4, 45, 1458⟩, ⟨10, 25, 1890⟩, ⟨10, 33, 3228⟩, ⟨10, 41, 1590⟩, ⟨10, 50, 78⟩, ⟨11, 17, 4704⟩, ⟨11, 19, 3894⟩, ⟨11, 20, 666⟩, ⟨11, 23, 302⟩, ⟨11, 48, 4762⟩, ⟨12, 22, 796⟩, ⟨12, 27, 74⟩, ⟨12, 30, 300⟩, ⟨12, 46, 3822⟩, ⟨12, 47, 3424⟩, ⟨14, 14, 4162⟩, ⟨14, 22, 8304⟩, ⟨14, 27, 2616⟩, ⟨14, 42, 3522⟩, ⟨14, 47, 3158⟩, ⟨14, 49, 3408⟩, ⟨14, 50, 5902⟩, ⟨15, 15, 3568⟩, ⟨15, 25, 152⟩, ⟨15, 27, 5364⟩, ⟨15, 33, 542⟩, ⟨15, 43, 5360⟩, ⟨15, 47, 2700⟩, ⟨16, 25, 2290⟩, ⟨16, 28, 5442⟩, ⟨16, 49, 3598⟩, ⟨17, 17, 2794⟩, ⟨17, 19, 1296⟩, ⟨17, 27, 324⟩, ⟨17, 45, 624⟩, ⟨19, 20, 4818⟩, ⟨22, 22, 4388⟩, ⟨22, 25, 4932⟩, ⟨22, 33, 1998⟩, ⟨22, 42, 156⟩, ⟨22, 43, 3450⟩, ⟨22, 47, 4110⟩, ⟨22, 49, 2308⟩, ⟨22, 50, 5448⟩, ⟨25, 41, 620⟩, ⟨25, 42, 3522⟩, ⟨25, 46, 620⟩, ⟨25, 47, 4798⟩, ⟨25, 49, 2138⟩, ⟨27, 27, 3598⟩, ⟨27, 41, 2012⟩, ⟨27, 43, 1640⟩, ⟨27, 47, 2216⟩, ⟨27, 50, 1640⟩, ⟨28, 46, 1668⟩, ⟨33, 47, 726⟩, ⟨33, 49, 78⟩, ⟨42, 49, 398⟩, ⟨46, 47, 1098⟩, ⟨46, 49, 848⟩, ⟨47, 48, 448⟩, ⟨47, 50, 278⟩, ⟨49, 50, 78⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨2544, 3⟩, 684, leaf93_low0, leaf93_high0⟩, ⟨⟨6849, 8⟩, 3516, leaf93_low1, leaf93_high1⟩, ⟨⟨11576, 2⟩, 926, leaf93_low2, leaf93_high2⟩, ⟨⟨3384, 6⟩, 3088, leaf93_low3, leaf93_high3⟩, ⟨⟨4803, 2⟩, 1709, leaf93_low4, leaf93_high4⟩, ⟨⟨13959, 6⟩, 172, leaf93_low5, leaf93_high5⟩, ⟨⟨13959, 3⟩, 1674, leaf93_low6, leaf93_high6⟩, ⟨⟨9278, 8⟩, 1483, leaf93_low7, leaf93_high7⟩, ⟨⟨13831, 3⟩, 713, leaf93_low8, leaf93_high8⟩, ⟨⟨11295, 9⟩, 1967, leaf93_low9, leaf93_high9⟩] }

def tree93 : ProofTree 37 := .leaf leaf93_data

theorem checked93 : CheckTree leSystem91 graph tree93 := by decide +kernel

def tree91 : ProofTree 36 := .split normal91 beta91 tree92 tree93

theorem checked91 : CheckTree geSystem90 graph tree91 := ⟨checked92, checked93⟩

def normal94 : IVec := tab [1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1]

def beta94 : ℤ := 20

def geSystem94 : LinearSystem 37 := leSystem90.append normal94 beta94

def leSystem94 : LinearSystem 37 := leSystem90.append (fun i => -normal94 i) (-beta94)

def normal95 : IVec := tab [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1]

def beta95 : ℤ := 20

def geSystem95 : LinearSystem 38 := geSystem94.append normal95 beta95

def leSystem95 : LinearSystem 38 := geSystem94.append (fun i => -normal95 i) (-beta95)

def leaf96_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [33, 35, 37], coeff := tab [1, 1, 1] }

def leaf96_high0 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf96_low1 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [33, 35, 37], coeff := tab [1, 1, 1] }

def leaf96_high1 : Dual 38 := { den := 4, massCoeff := 6, terms := 8, row := tab [1, 2, 8, 27, 32, 33, 35, 37], coeff := tab [1, 5, 1, 1, 1, 3, 3, 4] }

def leaf96_low2 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf96_high2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf96_low3 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf96_high3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf96_low4 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf96_high4 : Dual 38 := { den := 2, massCoeff := 2, terms := 4, row := tab [6, 33, 35, 37], coeff := tab [1, 1, 1, 1] }

def leaf96_low5 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf96_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf96_low6 : Dual 38 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 1, 2, 8, 27, 32, 33, 36], coeff := tab [3, 1, 1, 1, 1, 1, 3, 1] }

def leaf96_high6 : Dual 38 := { den := 4, massCoeff := 6, terms := 9, row := tab [1, 5, 8, 11, 13, 28, 33, 35, 37], coeff := tab [1, 1, 1, 1, 1, 1, 2, 2, 1] }

def leaf96_low7 : Dual 38 := { den := 3, massCoeff := 2, terms := 7, row := tab [1, 2, 8, 27, 32, 33, 37], coeff := tab [1, 1, 4, 1, 1, 3, 1] }

def leaf96_high7 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf96_low8 : Dual 38 := { den := 4, massCoeff := 2, terms := 8, row := tab [1, 2, 3, 8, 27, 32, 35, 37], coeff := tab [1, 2, 3, 1, 1, 1, 3, 1] }

def leaf96_high8 : Dual 38 := { den := 1, massCoeff := 1, terms := 5, row := tab [28, 32, 33, 35, 37], coeff := tab [2, 2, 1, 1, 1] }

def leaf96_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf96_high9 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf96_low10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf96_high10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf96_low11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf96_high11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf96_data : Leaf 38 := {
  den := 13862922015184532581946388931034224621221071336130767287956256765398038757249937519396877949696162598023905325
  productCount := 78
  products := tab [⟨1, 42, 13863014088311771221136665827156365498726304667901862113690486876148654397795825540249431304218254941130544⟩, ⟨2, 51, 1765572548983102938540990459118971077667972764308256023913411064415158814813619290503465307612702280238324000⟩, ⟨4, 25, 1124028169322576044957026958958624229626457135235286117326255692660701707929391260020224159801480130361936000⟩, ⟨4, 47, 1431934485852861726587328706323756254692501390214607777918086612632834903745085271467307887268854937165584000⟩, ⟨7, 25, 2570840640790211094999522536021955104223892180197763161928517519285783327290775158872547119796343052463176000⟩, ⟨7, 42, 2052573178762964951660657925054879028013530420864435518595771264858672684044975344384757161376615890226144000⟩, ⟨10, 16, 1937840679011322858868566190892825284768193125620690402988992789139059216896190666916587171557390475641904000⟩, ⟨10, 25, 2862202190585015602209545009197454277115843872187996666201806087535179992363590551397997486508257303824080000⟩, ⟨10, 33, 4836589093690922211025368199332443946817290878050953922017776354356122832496718038383168730883447971347776000⟩, ⟨10, 43, 83012060409052522282255483994948296399558710586238695291559801653584756873028895450595397031247035575632000⟩, ⟨10, 51, 987149610003624576118090755494106521581130053751525785185390706351142573217659403794851145501609484972144000⟩, ⟨12, 22, 3655597345580301455764700415568621220683242122618707589215198450143657911265905588320550675125068500400028800⟩, ⟨12, 36, 78655399082619978559640657175355265241000310172492834687605599297297329916572059802833652789890808176627200⟩, ⟨12, 46, 535941266300712804940850483008622377528078788707546215735456966861417051461178822432323375163076866280820000⟩, ⟨13, 19, 2622349290733821754509492002069455641374607733703317475493599255713191271566695015282356637300999145305880000⟩, ⟨13, 48, 93040363008803833698903797497693728179371172267797732306647562927172177166414936511741149692739966047856000⟩, ⟨14, 15, 4437460117053066956298418734393509517115662942762979227980366126243844982472028268724701141770796558259076000⟩, ⟨14, 22, 4922482007828350850713767972851244219868591604003655852133948281156527550875095272045787372193006032572556800⟩, ⟨14, 27, 1599578548651358217823461441594965249853035153988676397733517716478690892053364485413395919717490954745832000⟩, ⟨14, 42, 5341161272120119647970403716956348612063381452135349472374256848386278101315274775247616389936903418877136000⟩, ⟨14, 46, 2366514526186554885224339924029722999277520695833752219407769981888002619421711632628438273144328368738446400⟩, ⟨14, 47, 3323024496353507990705409865643606091035766800014490707294340571157069216789495668042894304179032599405104000⟩, ⟨14, 48, 1551106471419498877889417155486026908948397725079928628105229300827821471082050410097838467604839713692928000⟩, ⟨15, 15, 1814382211967184781498459331161569308626755621156889928990165971520478285192091686249414322024475084319744000⟩, ⟨15, 25, 1284388012210154030558482634540166793436878176683757617784012882785172411477558861735093333321328755875136000⟩, ⟨15, 27, 2017929861375559597869597510935186930583828963493407147909976196173117740744244427752284083335911665987049600⟩, ⟨15, 43, 1722323309388307752199683208733190354287555512942740481847051962688383372198750554330623621230526192442528000⟩, ⟨15, 47, 1948127450302281526684198961909050107725653855464251639565037051604327845110580251578339154419629301639424000⟩, ⟨15, 51, 1951728691522154126371207611276672575390038752416825307931579932873930639855312912498884738482073159413824000⟩, ⟨16, 16, 1099554772167807670727791535279898352154030385790038830168296781778509135750524265245289263631618976668208000⟩, ⟨16, 17, 3305346977577841665628658051355655167999259177480107376335740208899398664271094448586820928074478737716960000⟩, ⟨16, 19, 119123644153054962157994980254834504822567601872411274875965515584521197832832013235226047726902298097792000⟩, ⟨16, 22, 2656472856713145689495298268449858519651218590812608132780480731241051052143074422895964323216691784530774400⟩, ⟨16, 25, 1528700949315346373327759222632046346536284351596428903775537072445395424530355384347746956507451073568776000⟩, ⟨16, 27, 3031673061062216370427501473135586888389450324988478792258356970927141120790339581366674837900612412573280000⟩, ⟨16, 36, 1765572548983102938540990459118971077667972764308256023913411064415158814813619290503465307612702280238324000⟩, ⟨16, 46, 3411431366559479751909806480977350130564310082853593027977126080807740972498345783415612405583489068585416000⟩, ⟨16, 48, 1992289449817260534774131615878759113589409054069728686997435239686034164952693490814289528749928853815168000⟩, ⟨16, 49, 2131699653780604016918502383472285348045351371044205933059944213116325751620865635837349738236575885420073600⟩, ⟨16, 51, 3064952094354643297190079179473346113663978923175581759829529411393409985907240340531336852973423711474440000⟩, ⟨17, 36, 4626473340714697614627857707997745645728778599228787119598482010738367503169731127041822044721358453726406400⟩, ⟨17, 46, 333739228051950047916253066209319910154522149412452236070326535907282420687677281524523346212661693027216800⟩, ⟨17, 51, 3083701952715019976355203225332026183771796117072658304816978379930704619982142295370444364914690567613684000⟩, ⟨19, 20, 3816145019305042127940523626094094606756490273946959040305189080020900860254106129698291900560580689500400000⟩, ⟨19, 47, 1039726056623382841585249937036727412404472850092639658526786515711149079834686915518707347816369120584790800⟩, ⟨19, 49, 1437956144104846360299170775626491083956504915200293854692970944857312591110745247377332753609748498425424000⟩, ⟨19, 51, 1245290565396565974950189268489607468841993021687353532009185082665929325033178516165074410418548660497856000⟩, ⟨20, 20, 46520181504401916849451898748846864089685586133898866153323781463586088583207468255870574846369983023928000⟩, ⟨20, 22, 46520181504401916849451898748846864089685586133898866153323781463586088583207468255870574846369983023928000⟩, ⟨20, 27, 46520181504401916849451898748846864089685586133898866153323781463586088583207468255870574846369983023928000⟩, ⟨20, 46, 1858650074340187068962879591745762713034877541160229497097615679967511123898029029085861253488939422550768500⟩, ⟨20, 48, 31614627339365498793926261863526489164712211329308693531791304164535129755520696785061416885332394392544000⟩, ⟨22, 22, 4892828501757095725107058527231658411315166353377127804831936544523054493339703131852740460312325273340192000⟩, ⟨22, 25, 4514552231900482565207856620152491801155896075096836772102347035059928290800525385358715325248039043656124800⟩, ⟨22, 42, 1298775250636133352693048122299781696418350335485714169510717711411075564762949032284060773918614515869664000⟩, ⟨22, 43, 2085326271758762196399795071457843115274507693688627563711916458064734030176914435079893268219271400042942000⟩, ⟨23, 49, 93040363008803833698903797497693728179371172267797732306647562927172177166414936511741149692739966047856000⟩, ⟨25, 41, 1191842840171600240731206564325660382243437957873915747330856337768436350941722557759000881358130515300816000⟩, ⟨25, 46, 873650114959005796337982507537797112285962125325563248544109161041472869302233952001450486472731880951152000⟩, ⟨25, 47, 7960639094379903561482408542668393288569908575672903353494755564251301542839087591889957277313102728203784000⟩, ⟨27, 46, 2860847876540724861856745206630831073145777452000281606624012178753469747389076933870775864628202508385256000⟩, ⟨27, 49, 375051483351120063096883744822867603672956138309970217504652450557127924589666622832399444102097077565656000⟩, ⟨27, 51, 5408098902583163498355512493011549178074547425390286868527607517618431111228041831635767157140088466045432000⟩, ⟨28, 46, 13863014088311771221136665827156365498726304667901862113690486876148654397795825540249431304218254941130544⟩, ⟨33, 36, 46520181504401916849451898748846864089685586133898866153323781463586088583207468255870574846369983023928000⟩, ⟨33, 41, 2085326271758762196399795071457843115274507693688627563711916458064734030176914435079893268219271400042942000⟩, ⟨41, 49, 862445576922621711914032205836916747616613424039977596934661625935515365761491450660678906022794662236232000⟩, ⟨42, 46, 360281722069119478063438772909148481887802268205359128378396834069400057795823714605352451974033744232771200⟩, ⟨42, 48, 186176842095096101110306462554785900292811942854053933345016869204475730548910880189300213796319539498654000⟩, ⟨43, 46, 1899232930098712657295723218320422073325503739502555109575596702032365652498028099014172088677900926934884528⟩, ⟨45, 47, 3795476373015590640882025844855706833160795886877993961359234778987845125823592827615859099146435549421576000⟩, ⟨45, 51, 2029885150274935854173246188085324800608051421293235201664100802523469259155120879332777114919585570267696000⟩, ⟨46, 47, 1401877829155122932474494297128171792006030809113671449699037998711661680675982358002751480201846005282864000⟩, ⟨47, 47, 1925418623376634891824536920438384097045320092764147515790345399465090888582753547256865458919202075157020000⟩, ⟨47, 51, 893458288435893779324816300710701310728722338263945375310613499294403921687464847708383306508868821569744000⟩, ⟨48, 48, 2038678542398789885461274386346524338047985980573803252013306893551272705558209638271975191796802197225080000⟩, ⟨48, 51, 2085326271758762196399795071457843115274507693688627563711916458064734030176914435079893268219271400042942000⟩, ⟨49, 51, 2168074121117251891890094998082673599686648104454971586273512216931924260842497829924853982509019322985028000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13959, 3⟩, 1451284287370138549712744703780432013147910019920976190026972844846812257269250486244862339660348564149603825, leaf96_low0, leaf96_high0⟩, ⟨⟨13831, 3⟩, 1830604336283260023698926986804692005333872418319915767419926740179189576600274074090708948012314270080512000, leaf96_low1, leaf96_high1⟩, ⟨⟨11576, 2⟩, 2336463048591871554124157161880286320010051348522785749498396664519436134459970596671252467003076675471440000, leaf96_low2, leaf96_high2⟩, ⟨⟨4803, 2⟩, 751424436202739811765151134436572908669899257441583234038533027578854054747782579062192626002980632871014000, leaf96_low3, leaf96_high3⟩, ⟨⟨11576, 6⟩, 23260090752200958424725949374423432044842793066949433076661890731793044291603734127935287423184991511964000, leaf96_low4, leaf96_high4⟩, ⟨⟨7104, 5⟩, 933778151026181481216459356233330318567056791102197966207131240362344596742724000120428015310037897589104000, leaf96_low5, leaf96_high5⟩, ⟨⟨3384, 6⟩, 1431114071681819969648102103116246281933163881253685452821020021625356397686951750244727527755586276508784000, leaf96_low6, leaf96_high6⟩, ⟨⟨6849, 8⟩, 1927078467017476818455420141921520635060014334223426953303957766188767691072911093418293791211373801083879500, leaf96_low7, leaf96_high7⟩, ⟨⟨2544, 3⟩, 760775163382963054818475563685410301759370378116565603800087694422792009635136767452712693524172527257164000, leaf96_low8, leaf96_high8⟩, ⟨⟨4801, 8⟩, 519415256538813133608479727374075709900597978513118864724837363576629169943254445306503240080528931902824000, leaf96_low9, leaf96_high9⟩, ⟨⟨9247, 5⟩, 85662290967940913827826977304776717808813417103410064554215160923678605959603453389800811354592718482784000, leaf96_low10, leaf96_high10⟩, ⟨⟨9278, 0⟩, 1812062415369126312645919125122457976985478718546152008484516350442385218840474539267460202357965311114832000, leaf96_low11, leaf96_high11⟩] }

def tree96 : ProofTree 38 := .leaf leaf96_data

theorem checked96 : CheckTree geSystem95 graph tree96 := by decide +kernel

def normal97 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]

def beta97 : ℤ := 20

def geSystem97 : LinearSystem 39 := leSystem95.append normal97 beta97

def leSystem97 : LinearSystem 39 := leSystem95.append (fun i => -normal97 i) (-beta97)

def leaf98_low0 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf98_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf98_low1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf98_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf98_low2 : Dual 39 := { den := 3, massCoeff := 2, terms := 7, row := tab [1, 3, 8, 27, 32, 33, 37], coeff := tab [1, 1, 4, 1, 1, 1, 1] }

def leaf98_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf98_low3 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf98_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf98_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [35, 36, 37], coeff := tab [1, 1, 1] }

def leaf98_high4 : Dual 39 := { den := 3, massCoeff := 5, terms := 7, row := tab [1, 2, 3, 8, 26, 32, 35], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf98_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf98_high5 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf98_low6 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf98_high6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf98_low7 : Dual 39 := { den := 3, massCoeff := 2, terms := 9, row := tab [0, 1, 3, 8, 27, 32, 33, 36, 37], coeff := tab [3, 1, 1, 1, 1, 1, 2, 1, 1] }

def leaf98_high7 : Dual 39 := { den := 1, massCoeff := 1, terms := 3, row := tab [33, 35, 36], coeff := tab [1, 1, 1] }

def leaf98_low8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf98_high8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf98_low9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf98_high9 : Dual 39 := { den := 1, massCoeff := 3, terms := 5, row := tab [0, 2, 8, 13, 33], coeff := tab [1, 2, 1, 1, 1] }

def leaf98_data : Leaf 39 := {
  den := 151704
  productCount := 66
  products := tab [⟨1, 16, 14148⟩, ⟨1, 42, 5832⟩, ⟨1, 51, 13202⟩, ⟨4, 42, 10078⟩, ⟨7, 25, 12017⟩, ⟨10, 25, 4360⟩, ⟨10, 27, 1558⟩, ⟨10, 33, 33270⟩, ⟨10, 41, 20286⟩, ⟨10, 43, 37646⟩, ⟨11, 49, 5232⟩, ⟨12, 22, 30418⟩, ⟨12, 27, 28984⟩, ⟨12, 30, 19034⟩, ⟨12, 36, 21708⟩, ⟨12, 46, 1578⟩, ⟨13, 22, 10206⟩, ⟨13, 46, 27534⟩, ⟨14, 14, 15943⟩, ⟨14, 22, 24714⟩, ⟨14, 23, 10206⟩, ⟨14, 47, 42350⟩, ⟨14, 50, 13238⟩, ⟨15, 15, 15995⟩, ⟨15, 33, 26⟩, ⟨15, 43, 10180⟩, ⟨15, 46, 5756⟩, ⟨15, 47, 34664⟩, ⟨15, 50, 21097⟩, ⟨16, 25, 25639⟩, ⟨16, 28, 7314⟩, ⟨16, 49, 20412⟩, ⟨16, 50, 11351⟩, ⟨17, 17, 29112⟩, ⟨17, 19, 15910⟩, ⟨17, 25, 20833⟩, ⟨17, 36, 15910⟩, ⟨17, 45, 21462⟩, ⟨19, 20, 26116⟩, ⟨20, 25, 10206⟩, ⟨20, 46, 2944⟩, ⟨20, 47, 20272⟩, ⟨20, 49, 2732⟩, ⟨22, 22, 65232⟩, ⟨22, 25, 61086⟩, ⟨22, 27, 34608⟩, ⟨22, 46, 15910⟩, ⟨22, 49, 28812⟩, ⟨22, 51, 11512⟩, ⟨24, 50, 3345⟩, ⟨25, 25, 8816⟩, ⟨25, 35, 8816⟩, ⟨25, 41, 4334⟩, ⟨25, 47, 35889⟩, ⟨27, 27, 10166⟩, ⟨27, 38, 10206⟩, ⟨27, 40, 17396⟩, ⟨27, 46, 27474⟩, ⟨27, 49, 36130⟩, ⟨28, 46, 5832⟩, ⟨32, 50, 7474⟩, ⟨42, 50, 10819⟩, ⟨45, 47, 13202⟩, ⟨47, 47, 9824⟩, ⟨48, 50, 7474⟩, ⟨49, 49, 9431⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨6624, 9⟩, 15303, leaf98_low0, leaf98_high0⟩, ⟨⟨13959, 6⟩, 8673, leaf98_low1, leaf98_high1⟩, ⟨⟨6849, 8⟩, 5103, leaf98_low2, leaf98_high2⟩, ⟨⟨11576, 2⟩, 29737, leaf98_low3, leaf98_high3⟩, ⟨⟨13831, 3⟩, 14556, leaf98_low4, leaf98_high4⟩, ⟨⟨4801, 8⟩, 23990, leaf98_low5, leaf98_high5⟩, ⟨⟨4803, 2⟩, 6478, leaf98_low6, leaf98_high6⟩, ⟨⟨3384, 6⟩, 25435, leaf98_low7, leaf98_high7⟩, ⟨⟨9247, 9⟩, 17332, leaf98_low8, leaf98_high8⟩, ⟨⟨12935, 3⟩, 5097, leaf98_low9, leaf98_high9⟩] }

def tree98 : ProofTree 39 := .leaf leaf98_data

theorem checked98 : CheckTree geSystem97 graph tree98 := by decide +kernel

def leaf99_low0 : Dual 39 := { den := 5, massCoeff := 1, terms := 6, row := tab [1, 3, 5, 21, 32, 33], coeff := tab [1, 2, 4, 1, 2, 3] }

def leaf99_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf99_low1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [3], coeff := tab [1] }

def leaf99_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf99_low2 : Dual 39 := { den := 2, massCoeff := 3, terms := 7, row := tab [1, 2, 3, 5, 21, 35, 38], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf99_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf99_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf99_high3 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf99_low4 : Dual 39 := { den := 2, massCoeff := 7, terms := 8, row := tab [1, 3, 5, 8, 28, 32, 33, 38], coeff := tab [2, 4, 3, 2, 2, 1, 1, 5] }

def leaf99_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf99_data : Leaf 39 := {
  den := 14658483817130507723524984860656454291807370759944368972436998919702632443200
  productCount := 58
  products := tab [⟨1, 15, 950666829913205290094936687622297256929114758953977802386895763458451421000⟩, ⟨3, 47, 823692128955713300927478291460734342447528117824848948850678172816942972000⟩, ⟨4, 15, 209196094366484818036740531832837237952373679488343673459376753446580412000⟩, ⟨4, 48, 176610472094252673402790414567997702608673476401088763910196725586140606000⟩, ⟨5, 42, 7634413493706786376464378743036318963832190813890313176174889724601300368400⟩, ⟨6, 50, 1858141164146573901857527319468933575333508265797370516069252873420380742000⟩, ⟨7, 43, 176610472094252673402790414567997702608673476401088763910196725586140606000⟩, ⟨7, 50, 3553166262610233552019425409518631264349143764065312180209505522771066127000⟩, ⟨9, 47, 1353655963512206395898908791123851164101473012318430039787996287967648776000⟩, ⟨11, 42, 133018776622712993579234159792593550966605249920965221456863232519506990000⟩, ⟨13, 15, 627204671679467012512354711882681327723956539052766331490368567026575135000⟩, ⟨13, 52, 6691621331828603378785821798214635242225412564140894774661792264192876906000⟩, ⟨14, 35, 1279141643924371669650501086856079649485688237805679001199127939275347358000⟩, ⟨15, 19, 3373460503604254625399636515210598016082494710740714067300135390994712566000⟩, ⟨15, 21, 950666829913205290094936687622297256929114758953977802386895763458451421000⟩, ⟨15, 22, 2937886478604604020413889236250228310026548395998384233230166517016880406000⟩, ⟨15, 30, 627204671679467012512354711882681327723956539052766331490368567026575135000⟩, ⟨15, 34, 6067278047208010826065273696618881503201284209068847257282811788826120219600⟩, ⟨15, 37, 3103180259967202236877333798894771328994270919267317544120333811088409735600⟩, ⟨15, 39, 12117553179177442380992887885495670452194815842871836665362795680581460977000⟩, ⟨15, 42, 4870461051399245499743404045618749547101772741138412395704102603341664647400⟩, ⟨15, 46, 4960538240913477180328565750622809996845136768725637638800848714466998694000⟩, ⟨16, 16, 6219274889425393290369677698162318295775242811400025488588863428890481982000⟩, ⟨16, 22, 10520575969250936764903065365414217212813324311930885697042819299270098300000⟩, ⟨16, 35, 553439550817806081653029962386041780317588006150758769355320555382691633700⟩, ⟨16, 41, 8609301547671495965929164751732070960326135837660143018262656389149754385000⟩, ⟨17, 17, 12065778956332677366735159810139477216311353673685237089772304336853346707600⟩, ⟨17, 41, 2043235831324849302852134933481502460169616269746914991974778590836068088000⟩, ⟨17, 52, 11512418237051212071617016145717820975413188610476825132351018751256570331600⟩, ⟨18, 47, 1508980651275894165397371042117745076700577791015184879879769081846289589500⟩, ⟨19, 46, 9520216120586107795684871531028572437259621981798425889387231175263471346000⟩, ⟨19, 51, 470331631566512467136842922218517945984595675121616066456031921614427924000⟩, ⟨22, 22, 10284336157539291391198046268002482091907611357540226020332503293417705193200⟩, ⟨22, 41, 4881336838213049640179724268244888502401126214249692345713927298475340209234⟩, ⟨22, 42, 1977284991327033733968968951740493548780067450295759497773490521039965669000⟩, ⟨22, 47, 1977284991327033733968968951740493548780067450295759497773490521039965669000⟩, ⟨25, 35, 1279141643924371669650501086856079649485688237805679001199127939275347358000⟩, ⟨25, 47, 3664667295955742973107901102285952329129974635322591851136582055912417574500⟩, ⟨25, 52, 6691621331828603378785821798214635242225412564140894774661792264192876906000⟩, ⟨26, 35, 2349725023300846295950812050787540334337345018949134109236772711559133340000⟩, ⟨26, 51, 176610472094252673402790414567997702608673476401088763910196725586140606000⟩, ⟨27, 35, 5866408229032463174604022225926158392468846056143286453775310893917972366000⟩, ⟨29, 47, 3664667295955742973107901102285952329129974635322591851136582055912417574500⟩, ⟨29, 52, 6691621331828603378785821798214635242225412564140894774661792264192876906000⟩, ⟨30, 50, 3684180966328244266894418147559040467197759377789698304018033504559448552000⟩, ⟨31, 47, 21275281834285880830815100738960536018171115444543348918064337044484282000⟩, ⟨34, 47, 1719732138884259272296445210011284891882222733894400645226105545791302102000⟩, ⟨35, 39, 4842070443250760795793170532739270346521131144663183610537893559820021614500⟩, ⟨35, 43, 2349725023300846295950812050787540334337345018949134109236772711559133340000⟩, ⟨39, 41, 1845292160339808342894501828025175430226691612694261243288010200714032046000⟩, ⟨39, 42, 4023655112702427999045001618428249700146788477150111052880573767512001336900⟩, ⟨39, 51, 3200018190073813048182423013241978219041830111549606114774170880135209172000⟩, ⟨41, 41, 463990701011981525317295801930695019397464549372614208584702065695827782000⟩, ⟨41, 49, 65955766856346330224664136824044136407288632356762058063200576934306728000⟩, ⟨42, 44, 5615715518309645570058304787728332583230158314409830893009297573003817353600⟩, ⟨46, 47, 7914381255567391698020167790746158688631031695796462223962374550906196713000⟩, ⟨46, 52, 13913313123628583491121522829017852910595157937495941943298209839396297232000⟩, ⟨52, 52, 449101384308301834939693762535043177589457675897376452345169369597109996875⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 5
  halves := tab [⟨⟨6592, 5⟩, 2931733836764594378486320881828761863303979708258073480909265644729934059600, leaf99_low0, leaf99_high0⟩, ⟨⟨2528, 12⟩, 3802338160383418469414280213463063239526628423053852010123823957833993190000, leaf99_low1, leaf99_high1⟩, ⟨⟨2544, 12⟩, 4959700099789727332025730815123845257469138604195988971463043383941617770000, leaf99_low2, leaf99_high2⟩, ⟨⟨4801, 8⟩, 2931733836764594378486320881828761863303979708258073480909265644729934059600, leaf99_low3, leaf99_high3⟩, ⟨⟨961, 12⟩, 32977883428173165112332068412022068203644316178381029031600288467153364000, leaf99_low4, leaf99_high4⟩] }

def tree99 : ProofTree 39 := .leaf leaf99_data

theorem checked99 : CheckTree leSystem97 graph tree99 := by decide +kernel

def tree97 : ProofTree 38 := .split normal97 beta97 tree98 tree99

theorem checked97 : CheckTree leSystem95 graph tree97 := ⟨checked98, checked99⟩

def tree95 : ProofTree 37 := .split normal95 beta95 tree96 tree97

theorem checked95 : CheckTree geSystem94 graph tree95 := ⟨checked96, checked97⟩

def normal100 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0]

def beta100 : ℤ := 20

def geSystem100 : LinearSystem 38 := leSystem94.append normal100 beta100

def leSystem100 : LinearSystem 38 := leSystem94.append (fun i => -normal100 i) (-beta100)

def leaf101_low0 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf101_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 31, 37], coeff := tab [1, 1, 1] }

def leaf101_low1 : Dual 38 := { den := 3, massCoeff := 2, terms := 7, row := tab [1, 3, 8, 27, 28, 32, 36], coeff := tab [1, 1, 4, 1, 1, 2, 2] }

def leaf101_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf101_low2 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf101_high2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf101_low3 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf101_high3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf101_low4 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf101_high4 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf101_low5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf101_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf101_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf101_high6 : Dual 38 := { den := 1, massCoeff := 3, terms := 6, row := tab [1, 3, 6, 8, 13, 35], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf101_low7 : Dual 38 := { den := 3, massCoeff := -1, terms := 8, row := tab [1, 2, 8, 27, 31, 32, 36, 37], coeff := tab [1, 1, 4, 1, 3, 1, 2, 3] }

def leaf101_high7 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf101_low8 : Dual 38 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 1, 2, 8, 27, 32, 33], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf101_high8 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf101_low9 : Dual 38 := { den := 3, massCoeff := 2, terms := 7, row := tab [1, 2, 3, 8, 27, 32, 36], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf101_high9 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 34], coeff := tab [1, 1, 1] }

def leaf101_low10 : Dual 38 := { den := 3, massCoeff := 2, terms := 6, row := tab [1, 2, 8, 27, 32, 33], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf101_high10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf101_low11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf101_high11 : Dual 38 := { den := 3, massCoeff := 5, terms := 7, row := tab [1, 2, 3, 8, 27, 32, 36], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf101_low12 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf101_high12 : Dual 38 := { den := 3, massCoeff := 5, terms := 6, row := tab [1, 2, 8, 27, 32, 36], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf101_low13 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf101_high13 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf101_low14 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf101_high14 : Dual 38 := { den := 2, massCoeff := 4, terms := 6, row := tab [1, 3, 8, 27, 28, 29], coeff := tab [1, 1, 3, 3, 1, 2] }

def leaf101_data : Leaf 38 := {
  den := 504753900
  productCount := 71
  products := tab [⟨0, 46, 26296940⟩, ⟨4, 14, 152232820⟩, ⟨4, 47, 22119752⟩, ⟨7, 48, 27562198⟩, ⟨7, 50, 39705244⟩, ⟨7, 51, 90453784⟩, ⟨9, 27, 15093158⟩, ⟨10, 16, 20060624⟩, ⟨10, 17, 157152178⟩, ⟨10, 25, 79850192⟩, ⟨10, 27, 110974636⟩, ⟨10, 33, 27969388⟩, ⟨10, 42, 21688944⟩, ⟨10, 43, 74700668⟩, ⟨11, 42, 44695666⟩, ⟨11, 48, 98306646⟩, ⟨11, 50, 83476526⟩, ⟨12, 48, 15093158⟩, ⟨13, 19, 164596980⟩, ⟨13, 27, 17996704⟩, ⟨13, 46, 14283672⟩, ⟨14, 15, 37565944⟩, ⟨14, 19, 42120676⟩, ⟨14, 36, 24658652⟩, ⟨15, 15, 46263764⟩, ⟨15, 50, 52574092⟩, ⟨16, 16, 50321465⟩, ⟨16, 17, 149125274⟩, ⟨16, 22, 193243194⟩, ⟨16, 25, 25193332⟩, ⟨16, 27, 46270824⟩, ⟨16, 41, 61832460⟩, ⟨16, 46, 44219440⟩, ⟨16, 48, 15093158⟩, ⟨16, 51, 62856710⟩, ⟨17, 17, 56128387⟩, ⟨17, 22, 110870702⟩, ⟨17, 27, 141389836⟩, ⟨17, 30, 14477022⟩, ⟨17, 36, 132123254⟩, ⟨17, 45, 134228648⟩, ⟨17, 46, 26946062⟩, ⟨17, 50, 108934250⟩, ⟨17, 51, 71371938⟩, ⟨19, 27, 37249040⟩, ⟨20, 20, 42655356⟩, ⟨20, 22, 17996704⟩, ⟨20, 43, 12469040⟩, ⟨20, 50, 14283672⟩, ⟨22, 22, 159795272⟩, ⟨22, 25, 139969516⟩, ⟨22, 42, 19315352⟩, ⟨22, 47, 45612292⟩, ⟨22, 48, 15093158⟩, ⟨25, 30, 24658652⟩, ⟨25, 41, 39444790⟩, ⟨25, 46, 68712742⟩, ⟨25, 47, 99683026⟩, ⟨26, 48, 14218452⟩, ⟨27, 35, 12047322⟩, ⟨27, 39, 46728822⟩, ⟨27, 41, 70814010⟩, ⟨28, 46, 50854564⟩, ⟨30, 33, 42655356⟩, ⟨33, 43, 15093158⟩, ⟨33, 46, 5776952⟩, ⟨34, 46, 15190764⟩, ⟨42, 50, 27999272⟩, ⟨42, 51, 50854564⟩, ⟨43, 46, 10581464⟩, ⟨48, 48, 14218452⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨7104, 0⟩, 6430775, leaf101_low0, leaf101_high0⟩, ⟨⟨6849, 8⟩, 37665697, leaf101_low1, leaf101_high1⟩, ⟨⟨4803, 2⟩, 37383380, leaf101_low2, leaf101_high2⟩, ⟨⟨11576, 2⟩, 62827328, leaf101_low3, leaf101_high3⟩, ⟨⟨5056, 0⟩, 2157198, leaf101_low4, leaf101_high4⟩, ⟨⟨13959, 3⟩, 64699149, leaf101_low5, leaf101_high5⟩, ⟨⟨11576, 6⟩, 21327678, leaf101_low6, leaf101_high6⟩, ⟨⟨4817, 8⟩, 44791426, leaf101_low7, leaf101_high7⟩, ⟨⟨3384, 6⟩, 52254422, leaf101_low8, leaf101_high8⟩, ⟨⟨2544, 3⟩, 35416845, leaf101_low9, leaf101_high9⟩, ⟨⟨6849, 1⟩, 33931108, leaf101_low10, leaf101_high10⟩, ⟨⟨13831, 3⟩, 51256345, leaf101_low11, leaf101_high11⟩, ⟨⟨9278, 8⟩, 32847518, leaf101_low12, leaf101_high12⟩, ⟨⟨9247, 5⟩, 15093158, leaf101_low13, leaf101_high13⟩, ⟨⟨9247, 8⟩, 6671873, leaf101_low14, leaf101_high14⟩] }

def tree101 : ProofTree 38 := .leaf leaf101_data

theorem checked101 : CheckTree geSystem100 graph tree101 := by decide +kernel

def normal102 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 630439]

def beta102 : ℤ := 1134240

def geSystem102 : LinearSystem 39 := leSystem100.append normal102 beta102

def leSystem102 : LinearSystem 39 := leSystem100.append (fun i => -normal102 i) (-beta102)

def leaf103_low0 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf103_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf103_low1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf103_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf103_low2 : Dual 39 := { den := 3, massCoeff := 2, terms := 6, row := tab [1, 3, 8, 27, 32, 36], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf103_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf103_low3 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf103_high3 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf103_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf103_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf103_low5 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf103_high5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf103_low6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf103_high6 : Dual 39 := { den := 3, massCoeff := 5, terms := 6, row := tab [1, 3, 8, 27, 32, 36], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf103_low7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf103_high7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf103_low8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf103_high8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf103_low9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf103_high9 : Dual 39 := { den := 3, massCoeff := 5, terms := 7, row := tab [1, 2, 3, 8, 26, 32, 36], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf103_low10 : Dual 39 := { den := 1, massCoeff := 2, terms := 6, row := tab [0, 2, 3, 8, 13, 36], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf103_high10 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf103_low11 : Dual 39 := { den := 630439, massCoeff := -630439, terms := 2, row := tab [22, 38], coeff := tab [630439, 1] }

def leaf103_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf103_low12 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf103_high12 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf103_low13 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf103_high13 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf103_low14 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf103_high14 : Dual 39 := { den := 630439, massCoeff := 0, terms := 2, row := tab [22, 38], coeff := tab [630439, 1] }

def leaf103_low15 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 32, 33], coeff := tab [1, 1, 1] }

def leaf103_high15 : Dual 39 := { den := 1, massCoeff := 3, terms := 6, row := tab [0, 2, 3, 8, 13, 36], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf103_data : Leaf 39 := {
  den := 60303928768318856438292
  productCount := 65
  products := tab [⟨0, 17, 347395009885621694126⟩, ⟨1, 25, 1571916519115547433264⟩, ⟨2, 17, 13622795721689948183980⟩, ⟨4, 14, 2520586873902852562812⟩, ⟨4, 15, 5418763327352658380716⟩, ⟨4, 25, 3208833934428160694554⟩, ⟨7, 19, 1650488242018306280288⟩, ⟨7, 43, 877368578293208881720⟩, ⟨10, 18, 1741905184199304627134⟩, ⟨10, 25, 9816898931143919575176⟩, ⟨10, 27, 16717635244486888935868⟩, ⟨10, 41, 11974164392249820654864⟩, ⟨10, 43, 11598893295112382753490⟩, ⟨10, 50, 6189679045593881503776⟩, ⟨11, 16, 12799947987793514659906⟩, ⟨11, 27, 7417017700860780615460⟩, ⟨11, 48, 3150267252461350712918⟩, ⟨12, 14, 3186256464977939098734⟩, ⟨12, 22, 19802706440360744474144⟩, ⟨12, 27, 8258553238734065160910⟩, ⟨12, 46, 2861438924542539000428⟩, ⟨14, 14, 15108708211558229276808⟩, ⟨14, 22, 8980677031564248043844⟩, ⟨14, 42, 4836744706996245379022⟩, ⟨14, 47, 19908563758925445343862⟩, ⟨14, 48, 529973568407587187594⟩, ⟨15, 15, 4836744706996245379022⟩, ⟨16, 19, 3186256464977939098734⟩, ⟨16, 25, 14653643638140164954198⟩, ⟨16, 28, 13622795721689948183980⟩, ⟨17, 17, 17945999621528461600972⟩, ⟨17, 27, 14839060042507793918238⟩, ⟨17, 29, 7636702658946168689048⟩, ⟨17, 36, 18293394631414083295098⟩, ⟨17, 46, 6773146986307557663034⟩, ⟨17, 49, 5360462183613990980834⟩, ⟨17, 50, 8045071145144110496728⟩, ⟨19, 19, 8167263959473082414176⟩, ⟨19, 25, 9703885452780184351910⟩, ⟨19, 47, 3499873387779544043012⟩, ⟨19, 48, 2670095802224949766846⟩, ⟨19, 52, 62738651974338834⟩, ⟨20, 25, 1650488242018306280288⟩, ⟨20, 47, 3770947417908004814100⟩, ⟨22, 22, 19367645649040107035026⟩, ⟨22, 25, 10869789061903426747494⟩, ⟨22, 27, 5768755483870312532216⟩, ⟨22, 47, 1563659330703467428384⟩, ⟨22, 49, 7521485235098559190274⟩, ⟨25, 25, 1536621493307101937734⟩, ⟨25, 36, 1650488242018306280288⟩, ⟨25, 47, 16525606253351624312742⟩, ⟨25, 48, 2670095802224949766846⟩, ⟨25, 51, 1571916519115547433264⟩, ⟨27, 27, 17289003128976838164280⟩, ⟨27, 49, 22707940287491974802638⟩, ⟨33, 46, 347395009885621694126⟩, ⟨36, 46, 8075974680212099667442⟩, ⟨43, 43, 1161350396169664036360⟩, ⟨43, 47, 1224763588178830575846⟩, ⟨44, 50, 712620883238488409462⟩, ⟨46, 47, 642081299445457947758⟩, ⟨46, 52, 18791543826000778⟩, ⟨48, 52, 1001487578912594⟩, ⟨50, 50, 3024299939003910290184⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨7104, 5⟩, 264986784203793593797, leaf103_low0, leaf103_high0⟩, ⟨⟨4801, 8⟩, 8470366069890261219191, leaf103_low1, leaf103_high1⟩, ⟨⟨6849, 8⟩, 3522563321432565527805, leaf103_low2, leaf103_high2⟩, ⟨⟨5056, 0⟩, 1445917481665116297147, leaf103_low3, leaf103_high3⟩, ⟨⟨11326, 8⟩, 2724762029055930853507, leaf103_low4, leaf103_high4⟩, ⟨⟨11576, 2⟩, 15166210768015166823506, leaf103_low5, leaf103_high5⟩, ⟨⟨9278, 8⟩, 726255226694558733042, leaf103_low6, leaf103_high6⟩, ⟨⟨9278, 0⟩, 3044692191213446081058, leaf103_low7, leaf103_high7⟩, ⟨⟨9247, 5⟩, 315688413881038424383, leaf103_low8, leaf103_high8⟩, ⟨⟨13831, 3⟩, 5045073944528548511502, leaf103_low9, leaf103_high9⟩, ⟨⟨3568, 3⟩, 1579900025482483729667, leaf103_low10, leaf103_high10⟩, ⟨⟨3384, 6⟩, 1718720189360924695182, leaf103_low11, leaf103_high11⟩, ⟨⟨13959, 6⟩, 870952592099652313567, leaf103_low12, leaf103_high12⟩, ⟨⟨2416, 3⟩, 1547419761398470375944, leaf103_low13, leaf103_high13⟩, ⟨⟨12935, 6⟩, 11512394128643700699677, leaf103_low14, leaf103_high14⟩, ⟨⟨12807, 3⟩, 2348025840753198559317, leaf103_low15, leaf103_high15⟩] }

def tree103 : ProofTree 39 := .leaf leaf103_data

theorem checked103 : CheckTree geSystem102 graph tree103 := by decide +kernel

def leaf104_low0 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf104_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf104_low1 : Dual 39 := { den := 3, massCoeff := 2, terms := 6, row := tab [1, 2, 8, 27, 32, 36], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf104_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf104_low2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf104_high2 : Dual 39 := { den := 3, massCoeff := 5, terms := 6, row := tab [1, 2, 8, 27, 32, 36], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf104_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf104_high3 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf104_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf104_high4 : Dual 39 := { den := 3, massCoeff := 5, terms := 7, row := tab [1, 2, 3, 8, 26, 32, 36], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf104_low5 : Dual 39 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 1, 2, 8, 27, 32, 33], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf104_high5 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf104_low6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf104_high6 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf104_low7 : Dual 39 := { den := 3, massCoeff := 2, terms := 7, row := tab [1, 2, 3, 8, 26, 32, 35], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf104_high7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf104_low8 : Dual 39 := { den := 630439, massCoeff := 0, terms := 2, row := tab [6, 38], coeff := tab [630439, 1] }

def leaf104_high8 : Dual 39 := { den := 1, massCoeff := 3, terms := 6, row := tab [0, 1, 3, 8, 13, 36], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf104_low9 : Dual 39 := { den := 630439, massCoeff := 0, terms := 2, row := tab [6, 38], coeff := tab [630439, 1] }

def leaf104_high9 : Dual 39 := { den := 1, massCoeff := 3, terms := 6, row := tab [0, 2, 3, 8, 13, 36], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf104_data : Leaf 39 := {
  den := 11653054069
  productCount := 63
  products := tab [⟨4, 14, 4104018132⟩, ⟨4, 33, 429105162⟩, ⟨4, 46, 676028726⟩, ⟨10, 17, 1352057452⟩, ⟨10, 25, 1502588576⟩, ⟨11, 16, 2920445666⟩, ⟨11, 19, 246923564⟩, ⟨11, 20, 668387166⟩, ⟨12, 17, 1569974722⟩, ⟨12, 22, 4152670443⟩, ⟨12, 27, 1950837481⟩, ⟨12, 46, 4467997982⟩, ⟨12, 52, 9448⟩, ⟨13, 14, 404593974⟩, ⟨13, 22, 1336761051⟩, ⟨13, 25, 588864354⟩, ⟨13, 27, 1336761051⟩, ⟨13, 43, 429105162⟩, ⟨13, 44, 1547552316⟩, ⟨14, 14, 2495161284⟩, ⟨14, 17, 4199736246⟩, ⟨14, 20, 493833847⟩, ⟨14, 22, 2523903160⟩, ⟨14, 23, 438333230⟩, ⟨14, 42, 246923564⟩, ⟨14, 47, 2920445666⟩, ⟨14, 48, 3389371698⟩, ⟨15, 15, 1361285520⟩, ⟨15, 27, 2037314246⟩, ⟨15, 33, 2037314246⟩, ⟨15, 43, 1361285520⟩, ⟨15, 46, 676028726⟩, ⟨15, 47, 676028726⟩, ⟨16, 28, 1361285520⟩, ⟨17, 17, 4272767536⟩, ⟨17, 27, 2246915630⟩, ⟨17, 33, 29006294⟩, ⟨17, 40, 2000666392⟩, ⟨17, 45, 1361285520⟩, ⟨17, 46, 1782749122⟩, ⟨17, 48, 458111456⟩, ⟨17, 50, 4703194788⟩, ⟨19, 20, 1336761051⟩, ⟨19, 27, 3527263882⟩, ⟨20, 25, 747896697⟩, ⟨20, 46, 2884313367⟩, ⟨20, 48, 429105162⟩, ⟨20, 49, 1336761051⟩, ⟨22, 22, 3799756306⟩, ⟨22, 25, 4346459871⟩, ⟨22, 33, 246923564⟩, ⟨22, 47, 2920445666⟩, ⟨22, 48, 676028726⟩, ⟨25, 27, 895254805⟩, ⟨25, 41, 2280152612⟩, ⟨25, 42, 2187845370⟩, ⟨25, 47, 4467997982⟩, ⟨27, 27, 934414630⟩, ⟨27, 28, 212774400⟩, ⟨27, 40, 3774187446⟩, ⟨27, 45, 212774400⟩, ⟨27, 48, 429105162⟩, ⟨27, 50, 4281731186⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨11576, 2⟩, 1670954634, leaf104_low0, leaf104_high0⟩, ⟨⟨6849, 8⟩, 1858351847, leaf104_low1, leaf104_high1⟩, ⟨⟨9278, 8⟩, 680642760, leaf104_low2, leaf104_high2⟩, ⟨⟨4801, 8⟩, 1715184584, leaf104_low3, leaf104_high3⟩, ⟨⟨13831, 3⟩, 1018657123, leaf104_low4, leaf104_high4⟩, ⟨⟨3384, 6⟩, 1488568082, leaf104_low5, leaf104_high5⟩, ⟨⟨13959, 6⟩, 680642760, leaf104_low6, leaf104_high6⟩, ⟨⟨2544, 3⟩, 1261158326, leaf104_low7, leaf104_high7⟩, ⟨⟨12807, 6⟩, 637338273, leaf104_low8, leaf104_high8⟩, ⟨⟨12807, 3⟩, 641555680, leaf104_low9, leaf104_high9⟩] }

def tree104 : ProofTree 39 := .leaf leaf104_data

theorem checked104 : CheckTree leSystem102 graph tree104 := by decide +kernel

def tree102 : ProofTree 38 := .split normal102 beta102 tree103 tree104

theorem checked102 : CheckTree leSystem100 graph tree102 := ⟨checked103, checked104⟩

def tree100 : ProofTree 37 := .split normal100 beta100 tree101 tree102

theorem checked100 : CheckTree leSystem94 graph tree100 := ⟨checked101, checked102⟩

def tree94 : ProofTree 36 := .split normal94 beta94 tree95 tree100

theorem checked94 : CheckTree leSystem90 graph tree94 := ⟨checked95, checked100⟩

def tree90 : ProofTree 35 := .split normal90 beta90 tree91 tree94

theorem checked90 : CheckTree leSystem84 graph tree90 := ⟨checked91, checked94⟩

def tree84 : ProofTree 34 := .split normal84 beta84 tree85 tree90

theorem checked84 : CheckTree leSystem2 graph tree84 := ⟨checked85, checked90⟩

def tree2 : ProofTree 33 := .split normal2 beta2 tree3 tree84

theorem checked2 : CheckTree geSystem1 graph tree2 := ⟨checked3, checked84⟩

def normal105 : IVec := tab [1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta105 : ℤ := 20

def geSystem105 : LinearSystem 34 := leSystem1.append normal105 beta105

def leSystem105 : LinearSystem 34 := leSystem1.append (fun i => -normal105 i) (-beta105)

def normal106 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1]

def beta106 : ℤ := 20

def geSystem106 : LinearSystem 35 := geSystem105.append normal106 beta106

def leSystem106 : LinearSystem 35 := geSystem105.append (fun i => -normal106 i) (-beta106)

def normal107 : IVec := tab [1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1]

def beta107 : ℤ := 20

def geSystem107 : LinearSystem 36 := geSystem106.append normal107 beta107

def leSystem107 : LinearSystem 36 := geSystem106.append (fun i => -normal107 i) (-beta107)

def normal108 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta108 : ℤ := 20

def geSystem108 : LinearSystem 37 := geSystem107.append normal108 beta108

def leSystem108 : LinearSystem 37 := geSystem107.append (fun i => -normal108 i) (-beta108)

def normal109 : IVec := tab [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta109 : ℤ := 20

def geSystem109 : LinearSystem 38 := geSystem108.append normal109 beta109

def leSystem109 : LinearSystem 38 := geSystem108.append (fun i => -normal109 i) (-beta109)

def leaf110_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf110_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf110_low1 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf110_high1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf110_low2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf110_high2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf110_low3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf110_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf110_low4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf110_high4 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf110_low5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf110_high5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf110_low6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf110_high6 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf110_low7 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf110_high7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf110_low8 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf110_high8 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf110_data : Leaf 38 := {
  den := 623
  productCount := 34
  products := tab [⟨1, 47, 18⟩, ⟨4, 20, 6⟩, ⟨5, 22, 183⟩, ⟨8, 22, 123⟩, ⟨10, 41, 60⟩, ⟨12, 45, 36⟩, ⟨15, 15, 320⟩, ⟨15, 27, 550⟩, ⟨15, 46, 6⟩, ⟨15, 47, 12⟩, ⟨16, 17, 36⟩, ⟨16, 28, 114⟩, ⟨17, 17, 24⟩, ⟨17, 22, 205⟩, ⟨17, 39, 60⟩, ⟨17, 45, 60⟩, ⟨17, 49, 18⟩, ⟨21, 22, 58⟩, ⟨22, 27, 242⟩, ⟨22, 28, 40⟩, ⟨22, 41, 72⟩, ⟨22, 48, 195⟩, ⟨22, 49, 113⟩, ⟨27, 27, 362⟩, ⟨27, 41, 12⟩, ⟨27, 45, 18⟩, ⟨27, 48, 12⟩, ⟨27, 49, 120⟩, ⟨28, 28, 36⟩, ⟨29, 47, 6⟩, ⟨36, 46, 6⟩, ⟨37, 47, 18⟩, ⟨44, 46, 6⟩, ⟨45, 49, 18⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨9230, 0⟩, 181, leaf110_low0, leaf110_high0⟩, ⟨⟨2544, 3⟩, 51, leaf110_low1, leaf110_high1⟩, ⟨⟨9246, 0⟩, 24, leaf110_low2, leaf110_high2⟩, ⟨⟨2416, 3⟩, 3, leaf110_low3, leaf110_high3⟩, ⟨⟨2360, 6⟩, 157, leaf110_low4, leaf110_high4⟩, ⟨⟨9278, 0⟩, 3, leaf110_low5, leaf110_high5⟩, ⟨⟨11326, 8⟩, 30, leaf110_low6, leaf110_high6⟩, ⟨⟨4803, 2⟩, 156, leaf110_low7, leaf110_high7⟩, ⟨⟨4803, 8⟩, 18, leaf110_low8, leaf110_high8⟩] }

def tree110 : ProofTree 38 := .leaf leaf110_data

theorem checked110 : CheckTree geSystem109 graph tree110 := by decide +kernel

def normal111 : IVec := tab [1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta111 : ℤ := 20

def geSystem111 : LinearSystem 39 := leSystem109.append normal111 beta111

def leSystem111 : LinearSystem 39 := leSystem109.append (fun i => -normal111 i) (-beta111)

def leaf112_low0 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [32, 37, 38], coeff := tab [1, 1, 1] }

def leaf112_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf112_low1 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf112_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf112_low2 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf112_high2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf112_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf112_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf112_low4 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf112_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf112_low5 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf112_high5 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf112_low6 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf112_high6 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf112_low7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf112_high7 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf112_low8 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf112_high8 : Dual 39 := { den := 3, massCoeff := 3, terms := 5, row := tab [13, 27, 32, 33, 34], coeff := tab [2, 1, 2, 1, 1] }

def leaf112_low9 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf112_high9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf112_low10 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 37, 38], coeff := tab [1, 1, 1] }

def leaf112_high10 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf112_low11 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf112_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf112_low12 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf112_high12 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf112_low13 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf112_high13 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf112_low14 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf112_high14 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf112_low15 : Dual 39 := { den := 4, massCoeff := 2, terms := 7, row := tab [1, 2, 8, 27, 32, 33, 34], coeff := tab [1, 1, 5, 1, 3, 1, 1] }

def leaf112_high15 : Dual 39 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 37, 38], coeff := tab [1, 1, 1] }

def leaf112_data : Leaf 39 := {
  den := 444918650
  productCount := 80
  products := tab [⟨1, 16, 41587592⟩, ⟨4, 46, 61088626⟩, ⟨4, 52, 29049852⟩, ⟨5, 52, 14827476⟩, ⟨10, 22, 22191732⟩, ⟨10, 27, 22191732⟩, ⟨10, 52, 25833448⟩, ⟨12, 17, 12911190⟩, ⟨12, 19, 752754⟩, ⟨12, 22, 179603702⟩, ⟨12, 36, 47512236⟩, ⟨12, 41, 87228190⟩, ⟨12, 46, 13583562⟩, ⟨12, 51, 11660152⟩, ⟨13, 22, 12158436⟩, ⟨13, 27, 12158436⟩, ⟨13, 52, 12225672⟩, ⟨14, 14, 25530838⟩, ⟨14, 23, 12158436⟩, ⟨14, 50, 6309824⟩, ⟨14, 51, 31465504⟩, ⟨15, 15, 131202198⟩, ⟨15, 27, 226806804⟩, ⟨15, 33, 32776432⟩, ⟨15, 41, 24595068⟩, ⟨15, 52, 6110232⟩, ⟨16, 25, 24677136⟩, ⟨16, 28, 20182244⟩, ⟨16, 48, 7505252⟩, ⟨16, 51, 2997986⟩, ⟨17, 17, 67595046⟩, ⟨17, 25, 9585156⟩, ⟨17, 45, 69846942⟩, ⟨17, 48, 19221014⟩, ⟨19, 38, 12158436⟩, ⟨19, 48, 6947066⟩, ⟨19, 51, 10174292⟩, ⟨20, 25, 13644296⟩, ⟨20, 47, 31264414⟩, ⟨20, 51, 7572488⟩, ⟨21, 47, 8502568⟩, ⟨22, 22, 120595628⟩, ⟨22, 27, 62223260⟩, ⟨22, 28, 794522⟩, ⟨22, 41, 104794362⟩, ⟨22, 44, 27887182⟩, ⟨22, 45, 27969028⟩, ⟨22, 48, 98484538⟩, ⟨22, 52, 23191276⟩, ⟨23, 48, 3786244⟩, ⟨25, 25, 16372032⟩, ⟨25, 32, 1485860⟩, ⟨25, 34, 20705872⟩, ⟨25, 42, 6613436⟩, ⟨25, 44, 12518700⟩, ⟨26, 48, 11651988⟩, ⟨26, 51, 56144268⟩, ⟨27, 27, 78008934⟩, ⟨27, 33, 23191276⟩, ⟨27, 41, 37597296⟩, ⟨27, 45, 71974818⟩, ⟨27, 48, 22000844⟩, ⟨27, 49, 37598134⟩, ⟨28, 28, 9548700⟩, ⟨28, 41, 44800312⟩, ⟨28, 46, 9123238⟩, ⟨28, 48, 44800312⟩, ⟨28, 52, 53923550⟩, ⟨30, 46, 14972290⟩, ⟨30, 52, 4653184⟩, ⟨32, 47, 905154⟩, ⟨36, 47, 42517696⟩, ⟨37, 46, 35746926⟩, ⟨37, 47, 5428566⟩, ⟨38, 46, 6600098⟩, ⟨41, 46, 20814514⟩, ⟨41, 48, 32477904⟩, ⟨45, 49, 27174506⟩, ⟨46, 48, 5602782⟩, ⟨50, 50, 19398010⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨13959, 6⟩, 291206, leaf112_low0, leaf112_high0⟩, ⟨⟨13831, 3⟩, 28239262, leaf112_low1, leaf112_high1⟩, ⟨⟨11576, 2⟩, 14051558, leaf112_low2, leaf112_high2⟩, ⟨⟨9231, 4⟩, 26961775, leaf112_low3, leaf112_high3⟩, ⟨⟨7136, 4⟩, 8765532, leaf112_low4, leaf112_high4⟩, ⟨⟨7120, 5⟩, 2043832, leaf112_low5, leaf112_high5⟩, ⟨⟨3384, 6⟩, 32185152, leaf112_low6, leaf112_high6⟩, ⟨⟨2360, 6⟩, 70464392, leaf112_low7, leaf112_high7⟩, ⟨⟨7120, 0⟩, 22980548, leaf112_low8, leaf112_high8⟩, ⟨⟨4803, 2⟩, 108621819, leaf112_low9, leaf112_high9⟩, ⟨⟨9246, 0⟩, 71123611, leaf112_low10, leaf112_high10⟩, ⟨⟨2544, 3⟩, 12013856, leaf112_low11, leaf112_high11⟩, ⟨⟨6608, 3⟩, 7809639, leaf112_low12, leaf112_high12⟩, ⟨⟨4803, 8⟩, 4774350, leaf112_low13, leaf112_high13⟩, ⟨⟨4801, 8⟩, 13245446, leaf112_low14, leaf112_high14⟩, ⟨⟨4833, 8⟩, 21346672, leaf112_low15, leaf112_high15⟩] }

def tree112 : ProofTree 39 := .leaf leaf112_data

theorem checked112 : CheckTree geSystem111 graph tree112 := by decide +kernel

def normal113 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0]

def beta113 : ℤ := 20

def geSystem113 : LinearSystem 40 := leSystem111.append normal113 beta113

def leSystem113 : LinearSystem 40 := leSystem111.append (fun i => -normal113 i) (-beta113)

def leaf114_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf114_high0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf114_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf114_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf114_low2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf114_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf114_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf114_high3 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf114_low4 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf114_high4 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf114_low5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf114_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf114_low6 : Dual 40 := { den := 4, massCoeff := 2, terms := 7, row := tab [1, 2, 8, 27, 32, 33, 34], coeff := tab [1, 1, 5, 1, 3, 1, 1] }

def leaf114_high6 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf114_low7 : Dual 40 := { den := 1, massCoeff := -1, terms := 3, row := tab [29, 30, 34], coeff := tab [1, 1, 1] }

def leaf114_high7 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf114_low8 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf114_high8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf114_low9 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf114_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf114_low10 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf114_high10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf114_data : Leaf 40 := {
  den := 12267440199450167496851052004936124697489329972508
  productCount := 45
  products := tab [⟨5, 37, 1016245112417702834818825120490795883284748302400⟩, ⟨5, 41, 1261649723028104660357287891850326930436191898400⟩, ⟨5, 50, 630824861514052330178643945925163465218095949200⟩, ⟨5, 52, 630824861514052330178643945925163465218095949200⟩, ⟨7, 28, 4381260816290606609295445034768992455998022018000⟩, ⟨7, 48, 490701211424547940241089843894127155071778466016⟩, ⟨10, 34, 876252163258121321859089006953798491199604403600⟩, ⟨12, 22, 2756543263582839991681717501042157753565422186325⟩, ⟨15, 15, 3797092707451859061389385696799793461864952415600⟩, ⟨15, 19, 1414795463596324353249857579110804571192353971360⟩, ⟨15, 27, 5595224759686977653832267319203274288161670080000⟩, ⟨15, 41, 189628886697952533386865873086315487988499407200⟩, ⟨15, 50, 876252163258121321859089006953798491199604403600⟩, ⟨15, 51, 876252163258121321859089006953798491199604403600⟩, ⟨16, 16, 2920840544193737739530296689845994970665348012000⟩, ⟨16, 44, 1425930642054728793136008310208948836232566575600⟩, ⟨16, 46, 385367443527131890241693594681251692464747486400⟩, ⟨17, 46, 1892450225548392691492406385254120153407494084000⟩, ⟨18, 53, 1378234677837166532559741211342310582311928383800⟩, ⟨19, 27, 4089176761871232835342415365784392958931487216800⟩, ⟨19, 44, 1052730269693644880552250540753600288901801437600⟩, ⟨20, 44, 3259566293166990571627658321678920565430989155800⟩, ⟨20, 48, 876252163258121321859089006953798491199604403600⟩, ⟨22, 22, 1460420272096868869765148344922997485332674006000⟩, ⟨22, 39, 1624717552707766617613727533726834702432599831675⟩, ⟨22, 41, 277905216826200289780552500587288841869130199200⟩, ⟨23, 53, 1378234677837166532559741211342310582311928383800⟩, ⟨25, 41, 70992652115820014502472488989312377759227208625⟩, ⟨26, 41, 70992652115820014502472488989312377759227208625⟩, ⟨27, 44, 4310213343594002177793356736907873659414270309600⟩, ⟨27, 53, 4089176761871232835342415365784392958931487216800⟩, ⟨30, 53, 2793053770385261713425846209665232690698739036475⟩, ⟨32, 41, 70992652115820014502472488989312377759227208625⟩, ⟨34, 41, 1432007426336229397590729116422550063439042216000⟩, ⟨34, 44, 245350605712273970120544921947063577535889233008⟩, ⟨36, 44, 1507067602655245516710963894023732048746248360000⟩, ⟨36, 46, 876252163258121321859089006953798491199604403600⟩, ⟨38, 41, 70992652115820014502472488989312377759227208625⟩, ⟨38, 53, 1414795463596324353249857579110804571192353971360⟩, ⟨39, 41, 5713894314578999452956142899511227661364087048475⟩, ⟨40, 41, 1503022963814980563748962474004765206608422956000⟩, ⟨40, 42, 1261649723028104660357287891850326930436191898400⟩, ⟨44, 44, 537494883648022872686760782615989796148210948600⟩, ⟨46, 53, 1016245112417702834818825120490795883284748302400⟩, ⟨48, 53, 1378234677837166532559741211342310582311928383800⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨2544, 12⟩, 3505008653032485287436356027815193964798417614400, leaf114_low0, leaf114_high0⟩, ⟨⟨2416, 3⟩, 946210049093343457163129942556334500645851575200, leaf114_low1, leaf114_high1⟩, ⟨⟨2360, 6⟩, 2167309993834356700951585946984253572797209532800, leaf114_low2, leaf114_high2⟩, ⟨⟨2384, 3⟩, 122675302856136985060272460973531788767944616504, leaf114_low3, leaf114_high3⟩, ⟨⟨2408, 4⟩, 122675302856136985060272460973531788767944616504, leaf114_low4, leaf114_high4⟩, ⟨⟨4801, 8⟩, 834657915002197841391094275611054891933800397100, leaf114_low5, leaf114_high5⟩, ⟨⟨4833, 8⟩, 508122556208851417409412560245397941642374151200, leaf114_low6, leaf114_high6⟩, ⟨⟨5056, 0⟩, 1116620587094513704413951328063319274321690399600, leaf114_low7, leaf114_high7⟩, ⟨⟨11576, 2⟩, 438126081629060660929544503476899245599802201800, leaf114_low8, leaf114_high8⟩, ⟨⟨5088, 0⟩, 315403349697781152387709980852111500215283858400, leaf114_low9, leaf114_high9⟩, ⟨⟨4803, 2⟩, 2190630408145303304647722517384496227999011009000, leaf114_low10, leaf114_high10⟩] }

def tree114 : ProofTree 40 := .leaf leaf114_data

theorem checked114 : CheckTree geSystem113 graph tree114 := by decide +kernel

def leaf115_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf115_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf115_low1 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf115_high1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf115_low2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf115_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf115_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf115_high3 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf115_low4 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf115_high4 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf115_low5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf115_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf115_low6 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf115_high6 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf115_low7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf115_high7 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf115_low8 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf115_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf115_low9 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf115_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf115_low10 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf115_high10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf115_low11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf115_high11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf115_low12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf115_high12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf115_low13 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 34], coeff := tab [1, 1, 1] }

def leaf115_high13 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf115_low14 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 34], coeff := tab [1, 1, 1] }

def leaf115_high14 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf115_low15 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf115_high15 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf115_low16 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf115_high16 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf115_low17 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf115_high17 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf115_low18 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf115_high18 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf115_data : Leaf 40 := {
  den := 10374604
  productCount := 72
  products := tab [⟨2, 46, 197948⟩, ⟨4, 44, 1031864⟩, ⟨5, 20, 3034090⟩, ⟨5, 21, 431280⟩, ⟨5, 32, 161640⟩, ⟨5, 47, 1956128⟩, ⟨5, 52, 161640⟩, ⟨7, 14, 104648⟩, ⟨10, 33, 1106692⟩, ⟨10, 44, 265032⟩, ⟨10, 50, 414992⟩, ⟨11, 19, 308896⟩, ⟨11, 48, 230712⟩, ⟨12, 15, 437484⟩, ⟨12, 22, 1429476⟩, ⟨12, 30, 477480⟩, ⟨12, 34, 894416⟩, ⟨13, 22, 807492⟩, ⟨13, 27, 807492⟩, ⟨13, 46, 414992⟩, ⟨13, 48, 217044⟩, ⟨14, 14, 132508⟩, ⟨14, 23, 1140328⟩, ⟨14, 36, 332836⟩, ⟨14, 41, 1035336⟩, ⟨15, 15, 2641780⟩, ⟨15, 27, 6084252⟩, ⟨15, 47, 207788⟩, ⟨15, 50, 1807526⟩, ⟨16, 19, 138284⟩, ⟨16, 22, 237816⟩, ⟨16, 25, 1244976⟩, ⟨16, 28, 1517740⟩, ⟨16, 48, 1504744⟩, ⟨17, 17, 1173980⟩, ⟨19, 19, 363220⟩, ⟨19, 20, 807492⟩, ⟨19, 44, 846144⟩, ⟨20, 25, 807492⟩, ⟨20, 48, 816988⟩, ⟨22, 22, 1780708⟩, ⟨22, 27, 6062976⟩, ⟨22, 33, 1200056⟩, ⟨22, 41, 179400⟩, ⟨22, 45, 565620⟩, ⟨22, 46, 68400⟩, ⟨22, 48, 941972⟩, ⟨23, 46, 816988⟩, ⟨25, 25, 72844⟩, ⟨25, 34, 1957316⟩, ⟨25, 41, 1035336⟩, ⟨25, 44, 1028464⟩, ⟨25, 46, 861768⟩, ⟨27, 27, 4146980⟩, ⟨27, 33, 1106692⟩, ⟨27, 41, 366128⟩, ⟨27, 43, 93364⟩, ⟨27, 44, 703032⟩, ⟨27, 45, 565620⟩, ⟨28, 28, 996900⟩, ⟨28, 33, 44780⟩, ⟨28, 48, 44780⟩, ⟨36, 50, 807492⟩, ⟨36, 52, 852272⟩, ⟨38, 52, 44780⟩, ⟨43, 46, 1439406⟩, ⟨43, 50, 22390⟩, ⟨44, 48, 1132244⟩, ⟨45, 46, 278112⟩, ⟨45, 49, 520840⟩, ⟨48, 53, 879592⟩, ⟨51, 52, 600028⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 19
  halves := tab [⟨⟨13959, 3⟩, 186250, leaf115_low0, leaf115_high0⟩, ⟨⟨11576, 2⟩, 1324508, leaf115_low1, leaf115_high1⟩, ⟨⟨6640, 9⟩, 1997720, leaf115_low2, leaf115_high2⟩, ⟨⟨13831, 3⟩, 468504, leaf115_low3, leaf115_high3⟩, ⟨⟨7104, 4⟩, 288819, leaf115_low4, leaf115_high4⟩, ⟨⟨13863, 3⟩, 34200, leaf115_low5, leaf115_high5⟩, ⟨⟨3384, 6⟩, 672840, leaf115_low6, leaf115_high6⟩, ⟨⟨2544, 3⟩, 84286, leaf115_low7, leaf115_high7⟩, ⟨⟨7136, 0⟩, 281345, leaf115_low8, leaf115_high8⟩, ⟨⟨2360, 6⟩, 1064014, leaf115_low9, leaf115_high9⟩, ⟨⟨4803, 2⟩, 1741826, leaf115_low10, leaf115_high10⟩, ⟨⟨13831, 6⟩, 70626, leaf115_low11, leaf115_high11⟩, ⟨⟨9231, 4⟩, 22390, leaf115_low12, leaf115_high12⟩, ⟨⟨9246, 0⟩, 651297, leaf115_low13, leaf115_high13⟩, ⟨⟨9278, 0⟩, 367993, leaf115_low14, leaf115_high14⟩, ⟨⟨9231, 9⟩, 375784, leaf115_low15, leaf115_high15⟩, ⟨⟨9735, 3⟩, 218032, leaf115_low16, leaf115_high16⟩, ⟨⟨4803, 8⟩, 498450, leaf115_low17, leaf115_high17⟩, ⟨⟨4801, 8⟩, 25720, leaf115_low18, leaf115_high18⟩] }

def tree115 : ProofTree 40 := .leaf leaf115_data

theorem checked115 : CheckTree leSystem113 graph tree115 := by decide +kernel

def tree113 : ProofTree 39 := .split normal113 beta113 tree114 tree115

theorem checked113 : CheckTree leSystem111 graph tree113 := ⟨checked114, checked115⟩

def tree111 : ProofTree 38 := .split normal111 beta111 tree112 tree113

theorem checked111 : CheckTree leSystem109 graph tree111 := ⟨checked112, checked113⟩

def tree109 : ProofTree 37 := .split normal109 beta109 tree110 tree111

theorem checked109 : CheckTree geSystem108 graph tree109 := ⟨checked110, checked111⟩

def normal116 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]

def beta116 : ℤ := 20

def geSystem116 : LinearSystem 38 := leSystem108.append normal116 beta116

def leSystem116 : LinearSystem 38 := leSystem108.append (fun i => -normal116 i) (-beta116)

def normal117 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 356757]

def beta117 : ℤ := 824360

def geSystem117 : LinearSystem 39 := geSystem116.append normal117 beta117

def leSystem117 : LinearSystem 39 := geSystem116.append (fun i => -normal117 i) (-beta117)

def normal118 : IVec := tab [0, 0, 14611, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta118 : ℤ := 50440

def geSystem118 : LinearSystem 40 := geSystem117.append normal118 beta118

def leSystem118 : LinearSystem 40 := geSystem117.append (fun i => -normal118 i) (-beta118)

def leaf119_low0 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf119_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf119_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [29, 32, 36], coeff := tab [1, 1, 1] }

def leaf119_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf119_low2 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [29, 32, 36], coeff := tab [1, 1, 1] }

def leaf119_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf119_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [29, 32, 36], coeff := tab [1, 1, 1] }

def leaf119_high3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf119_low4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf119_high4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf119_low5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf119_high5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf119_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf119_high6 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf119_low7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf119_high7 : Dual 40 := { den := 4, massCoeff := 6, terms := 8, row := tab [1, 2, 8, 27, 29, 32, 33, 34], coeff := tab [1, 1, 5, 5, 4, 3, 1, 1] }

def leaf119_low8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf119_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf119_low9 : Dual 40 := { den := 356757, massCoeff := -356757, terms := 2, row := tab [22, 38], coeff := tab [356757, 1] }

def leaf119_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf119_low10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf119_high10 : Dual 40 := { den := 356757, massCoeff := 0, terms := 2, row := tab [22, 38], coeff := tab [356757, 1] }

def leaf119_low11 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf119_high11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf119_low12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf119_high12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf119_data : Leaf 40 := {
  den := 6233410196147039832205932074643661208735043597362043849906664314045265318
  productCount := 83
  products := tab [⟨1, 16, 830457899208839007201887773173511921488762489847130070143224240269266690⟩, ⟨1, 22, 557036380561067678080715809566882847798067830684213548218164114054100064⟩, ⟨1, 25, 335220371593984980864306007057412393651955515239346161211811398456700870⟩, ⟨1, 42, 87805563072066793492404375132153609263435554356768290903639368670114912⟩, ⟨1, 50, 289396946948252251383352328552212719199084819478397471319438142722483674⟩, ⟨4, 19, 249846627245441474873318783589082381515158812122757213248676939192153168⟩, ⟨4, 20, 272639024452642870822279199903139550379217943558525765634197093485350134⟩, ⟨4, 25, 181765244686415106318309985820570806855009640453748961852887343900194936⟩, ⟨4, 50, 262335090580561428431983889168639439944205335302403573238053130450242234⟩, ⟨4, 52, 504586191690942818393419685169461559402523921995737869082552676072⟩, ⟨5, 28, 298006591106884966094640568273328809376251157615011235577821945457687776⟩, ⟨7, 47, 739294294092545360989171770873692177684325563798536256712496524961394074⟩, ⟨10, 22, 155099948089197892048341556074834267410411330622985060069562269734901470⟩, ⟨10, 27, 148920073633851623904784603922784999003069318757349716040531194358828610⟩, ⟨10, 33, 966285798918548096657307735430949820012445418668134324277878282826592530⟩, ⟨10, 52, 3095938837367883615299883448649294791233095948958864809571551192680⟩, ⟨12, 18, 56453139091336443032397552792075120160848386838771150418697101490464360⟩, ⟨12, 28, 458743846606695462221851794147622413798797778935604306271221187437688448⟩, ⟨12, 41, 311129513960003460487720302351655857158051525295865271790843123257559682⟩, ⟨12, 53, 86926975971054680310785180707295827874217753113561719648010650531846⟩, ⟨14, 15, 17453838367836120752862662491552749170863793004391100132174171779310102⟩, ⟨14, 19, 27655855932443387490346363020356692547383149714469136509902949671822832⟩, ⟨14, 23, 783387763338588795804682678263293403900130103995416093705119920157982622⟩, ⟨14, 42, 558015954503608893972835787002244660077898241803899908431475924753230302⟩, ⟨14, 47, 350464832485695513393228285948356079311989867187914408854336319210561656⟩, ⟨14, 52, 1721793099955249209639524605122205289595896666704152665611756545920⟩, ⟨14, 53, 20063763773627375480426393698110980395903620536313171813185645155282⟩, ⟨15, 15, 1695890086562310177128859583886249920701728839286154450427534852749174240⟩, ⟨15, 17, 843809205513249776171540191551919044320170157408366056898855293652990596⟩, ⟨15, 43, 2017127580069026951954329706469974416446219503807149379376018251316898992⟩, ⟨15, 46, 555862048011225439654317560751470341632237175093819180725359230472281070⟩, ⟨15, 53, 75593583724786397573303710867823999851888687390508365811259865091160⟩, ⟨16, 22, 367184656585372526131824157572034292071770265772496262127613720403971138⟩, ⟨16, 28, 262335090580561428431983889168639439944205335302403573238053130450242234⟩, ⟨16, 48, 88129741905134084961244396779716639367784531885510835616283188760319422⟩, ⟨17, 17, 1848144542815644470411405378868327999746764773044116572987602084937385812⟩, ⟨17, 22, 39550319702810776510033544963130337683926007355640258070761203530330506⟩, ⟨17, 48, 368567819027867102782477813236597627816016982677266120279323017792506040⟩, ⟨17, 53, 94856248188752995604570645449678385873486799315967791167184507020966⟩, ⟨18, 22, 551732037528813679815336217720852159143290154780801044557491273172725908⟩, ⟨19, 23, 304263747358859122226318443988225826807996078238035701345260246016953184⟩, ⟨19, 43, 1042724665651820041593026807266129800371643710107739092877364405493608006⟩, ⟨19, 48, 529635556193839024058165335249274570630227940429551886618904241421705504⟩, ⟨19, 52, 3031982259428717296512929687930510317077224964240560648840730766506⟩, ⟨20, 43, 651844171361125497059680092964635313908961441064758512273836550304170122⟩, ⟨20, 50, 341782428757615649220638828947032030870006197705207742204555063507464968⟩, ⟨21, 27, 617031283830814001005142941161116673586929077895253475376290659596124306⟩, ⟨21, 43, 186728880764147239551372145557051814420357477088902346974612886303928914⟩, ⟨22, 22, 25536140653460916424089996201739755591486000477133901202153852747240310⟩, ⟨22, 25, 1215384750527217230182011399248759232088376320426652467898644943184353084⟩, ⟨22, 46, 162041064173374681380914408456928772251723257765988922345037570522038256⟩, ⟨22, 48, 478144894093640374864506227691203056363700406429065502541380711501211584⟩, ⟨22, 49, 448647754811005360736758466561189893122452200294418267045341814903788852⟩, ⟨22, 52, 6813634245642806748300638365859740321333578705870670660261714537602⟩, ⟨22, 53, 166368606705413100205563674046199669962220487192546906628087638990574⟩, ⟨24, 46, 410938718458386210864126319707716026132391249358956107960716558299058246⟩, ⟨25, 25, 777711206474360900813666411073162368427416877324775583002081205685152486⟩, ⟨25, 27, 68081382559026368555008797768511574660149171669008251395789595291958232⟩, ⟨25, 34, 662340844372325667341734978176054568356713682327392286290074690402930042⟩, ⟨25, 35, 70854171564790470893892285846362417157586848893145976513457316067667210⟩, ⟨25, 42, 346315853976741537397221263726013649972106003022432025669197132930214694⟩, ⟨25, 51, 1067573921359765995178490122007100898238674493508436458252581237124902820⟩, ⟨27, 41, 512181717826002903305302672757721821459364147425160786486730069642395402⟩, ⟨27, 43, 262335090580561428431983889168639439944205335302403573238053130450242234⟩, ⟨27, 49, 1011933318545188231811450970776831728063543507357062022346693618446744208⟩, ⟨28, 33, 476125827712399490934724474109264533619442296567299818294051029026412588⟩, ⟨28, 48, 769277480208869074079234512432364068183990096223371571656506490390237890⟩, ⟨33, 43, 682007779201624476334310810485828853402799245030932241113407057986190462⟩, ⟨33, 48, 118696837735452813194039015541558544497836691070595778658187683122647258⟩, ⟨36, 47, 513127566414419255354758460284501094747385552569000919700861577631265228⟩, ⟨37, 50, 257575771699971983997355897208513355245703795093609559247041174676741438⟩, ⟨38, 50, 194288006622057226955083197380752311877126453229130855623837437742564830⟩, ⟨41, 48, 438594574390829598354472682728072718679774399073425244470619507970881078⟩, ⟨42, 43, 788383585002927743831884431564096268546289558255018627962849936604059368⟩, ⟨42, 50, 784416416815129164641172245581111076178692619682188688366393147233558724⟩, ⟨43, 46, 734493750105162340175996177294918781196050693296873451935647370106154178⟩, ⟨43, 48, 608237786511799539578246109929659739241445026086049164628235135544871004⟩, ⟨44, 46, 751579418748339638503594895650383575054737543373151878752644628836093166⟩, ⟨44, 47, 1072723650273905770754991177919900087698828294228900902770941624045253396⟩, ⟨46, 53, 30980335393999627532945070599215738000614890862908714023303082509258⟩, ⟨47, 52, 169510019348438005339483272253550587151482331589966557366443374870⟩, ⟨49, 49, 20106121696853976328716181035310738132041334118842985763771525565085106⟩, ⟨50, 52, 324517068989403490005684728363706868153473625269917379183713421332⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨6624, 9⟩, 822341149612264806370738475580448620144453676747361002706036648941842055, leaf119_low0, leaf119_high0⟩, ⟨⟨13959, 6⟩, 656680280166687902037020615914596114595138513829748883837456692627250804, leaf119_low1, leaf119_high1⟩, ⟨⟨13831, 3⟩, 185469141767314334364723709507734402267681112289418007683790909383786768, leaf119_low2, leaf119_high2⟩, ⟨⟨13959, 4⟩, 14813872887838391763575022167787572505796550400922384239515285707976428, leaf119_low3, leaf119_high3⟩, ⟨⟨2544, 3⟩, 776882760034603110521535846840122526752146134711447346901244446612680871, leaf119_low4, leaf119_high4⟩, ⟨⟨9247, 9⟩, 513908247209294980152351896508719590808548829006927438822080486164721384, leaf119_low5, leaf119_high5⟩, ⟨⟨2416, 3⟩, 248379090196645253250293011041813948764233789072648142797611836330842758, leaf119_low6, leaf119_high6⟩, ⟨⟨9247, 8⟩, 341003889600812238167155405242914426701399622515466120556703528993095231, leaf119_low7, leaf119_high7⟩, ⟨⟨4801, 8⟩, 861563131565493030909462261953428176532710646740963075240657448132130974, leaf119_low8, leaf119_high8⟩, ⟨⟨3384, 6⟩, 96093336784089399573802079408925121580964672659141316815896334902747486, leaf119_low9, leaf119_high9⟩, ⟨⟨12935, 6⟩, 471054049277634348234312640399657029165239431253838565499645335783054066, leaf119_low10, leaf119_high10⟩, ⟨⟨11576, 2⟩, 931035234999134754856553087387257714808478960686452607518891930554873407, leaf119_low11, leaf119_high11⟩, ⟨⟨11324, 8⟩, 314186012045227282004408022690255964108251657447708957287133429910263086, leaf119_low12, leaf119_high12⟩] }

def tree119 : ProofTree 40 := .leaf leaf119_data

theorem checked119 : CheckTree geSystem118 graph tree119 := by decide +kernel

def leaf120_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf120_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf120_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf120_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf120_low2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf120_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf120_low3 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf120_high3 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf120_low4 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf120_high4 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf120_low5 : Dual 40 := { den := 356757, massCoeff := -356757, terms := 2, row := tab [22, 38], coeff := tab [356757, 1] }

def leaf120_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf120_low6 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf120_high6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf120_low7 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf120_high7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf120_low8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf120_high8 : Dual 40 := { den := 356757, massCoeff := 0, terms := 2, row := tab [22, 38], coeff := tab [356757, 1] }

def leaf120_low9 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf120_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf120_low10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf120_high10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf120_low11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf120_high11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf120_low12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf120_high12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf120_low13 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf120_high13 : Dual 40 := { den := 1, massCoeff := 0, terms := 4, row := tab [29, 32, 34, 36], coeff := tab [2, 1, 1, 1] }

def leaf120_data : Leaf 40 := {
  den := 229302175315855473559882902917318723670904508420094757346299782673774163027122136817708568010580405213972386053660695676800
  productCount := 75
  products := tab [⟨4, 36, 46383499849893644796891067781266608442772267879678847529556209615703368320851962805582474281167672620638560643840494480000⟩, ⟨5, 33, 12387524970226827341335340401023445301061750150854637334919733246497425357389688952521843470269053410526919573540377977600⟩, ⟨5, 53, 1928181840876753002727682817602521801661856188113442968685552958583959732847747785359326908437746568656453448621240000⟩, ⟨7, 14, 25394898372673750970732508771382182549407898639010338371815490292563160445740314589756471678602716742905695542679629952000⟩, ⟨7, 19, 3698403131124687641373282823915716339026672145244864269519618368034577920703167257616336245413204003829245033967099808000⟩, ⟨7, 47, 2063451015790601878651460383197070083416456000046628433837717334696457422574545511560970503627614382338926363158246912000⟩, ⟨7, 53, 6288362651491538922200316876139755608046566874683616514562889010185776177840000991087724723820791078693310859369312000⟩, ⟨9, 43, 447853504159630144072545966958543775429011080088245282637141286754187170085149160101978217218005172338697640831953492375⟩, ⟨10, 27, 20866390465805487672628061692532471584788484243471524208629686832451088628607269667471369096621296989604600481642377116736⟩, ⟨10, 33, 32240311943635010199403251704608167110367374396711327548925683219767712261395185448029926868193152836824236479747630464000⟩, ⟨10, 41, 9787237554317770953390272838898907872790095799001653005923868120286626936494967011009084942130064254035928931351959248000⟩, ⟨10, 43, 47094396811346943195390669386688795875141335107296501109038766471148520548330699215256179668930175629497043704481908320000⟩, ⟨11, 53, 964065592948019523129206866796563639280925968006700291081661471371861858283418779744088000036442734655710548644672000⟩, ⟨12, 22, 9894325528790965858258620715545821489521194088680974529027673735410737047835873569459022533575777701722252086557073920000⟩, ⟨12, 30, 30880076573344813143156865756132943873706941636800958399370108666053753756243637216888263092074717670941031601662260288000⟩, ⟨12, 45, 22419280366644455529017746623192052758109703177486813356568181641872973583668456965104968972814199518261933386597592648000⟩, ⟨14, 19, 47080812482910472332006657393421362369054366320455534503238335726919265697772638701518987641229684428974571763200951168000⟩, ⟨14, 36, 13593506672277323062520209568089590787436567198435101745691452223228495446453450949990777214030434684901250078044441728000⟩, ⟨14, 47, 19031982512767642602506913411870276280631254859430071530947956121905937979938498707693666318896347803705294944794695611968⟩, ⟨14, 52, 38102985147529895874559460832133891661373335907732999620726298918391217121047242100339382868536383826809985727104000⟩, ⟨15, 15, 62257141422932451402156289413535399289135019598054888362662089757328436819345159668433208797089755890157995175137794086400⟩, ⟨15, 27, 37949581779046328665093685293419541548707251243281800732926247216988839177005459832231030658062759964700085406813923904000⟩, ⟨15, 43, 3047189290760539983589947310070091867370812930301416408109187226819187124034503255444688999543104959965623815361597184000⟩, ⟨15, 46, 20462555906590135296626982133370944993879855333795731968890696902406536107197576322979624160973842624861019767985948544000⟩, ⟨16, 19, 15792079485518638689059472113138733679039509160136472776185698265712385060853744488444410965262992302852148216663924800000⟩, ⟨16, 22, 57941649054286773048181430908012889311417863608836206889140687765875054091016287035989267844806862726658172198817896992000⟩, ⟨16, 25, 12875189509958137190021428440476638164205152762323030157525516350751391584907817565284678586973239606913574957821293984000⟩, ⟨16, 28, 15792079485518638689059472113138733679039509160136472776185698265712385060853744488444410965262992302852148216663924800000⟩, ⟨16, 36, 66879456621171434848166864399142537130732321293177962207146432155291950732715607908562080437888772402578847697571721528000⟩, ⟨16, 53, 866524610698627222991624436142098888087462071414651564054793178080089452627870223732567077977037988496237068614848000⟩, ⟨17, 17, 53346375240978463639448560218486078093261330095035818550834392449979477411479361137494248516744184230040858317710532192000⟩, ⟨17, 25, 13458971394571145894910598798336759025066628632912832146034437278456268346211091280977710597438485874804687362741141475200⟩, ⟨17, 27, 3240122743137498085811810821821812357886410596812348479600883048517249787050818271346485884568524377267795105845089614400⟩, ⟨17, 45, 14366524202231280493884914360222966909093780495410639828281367665510240031036136202190239813263576240919008350619127264000⟩, ⟨19, 19, 20990473390786465895071076792050033173293905176604107986219108651950594038938717529321917647779690858349527434960434368000⟩, ⟨19, 27, 9530142073401902914672212415279037316937747114824927324228134988663408596673400767107083070674326689968054583748975072000⟩, ⟨19, 52, 151964996149894579619660289473405477137021502175465934125868932477357709164633640694142208235683511221144150542176000⟩, ⟨20, 43, 34211369037851302941531896109760424137334271804718830764409589392102840395949643362068747858310550476852029894970632256000⟩, ⟨20, 46, 14913885797055650976594701468798335806156336455621566485217322849960574379420902112013843721341050291864272657298223616000⟩, ⟨22, 22, 25824189630144420890055000067574594087650316571457343520762228449422023694851630016288048812632779801495077945913962931200⟩, ⟨22, 25, 19169858030138252340494314830071172792639856907185598721754420608590802598628635431760559574296092778690491944549726336000⟩, ⟨22, 45, 42258997315575357184281260471985669066122071146788272823196921416805353484957664337827688188775872671959162006707406460000⟩, ⟨22, 46, 9805634617389796838641006434460747925182558385090001977739514488933782250285371084338049387510007983836748346636455412000⟩, ⟨22, 48, 60675014984713728890445918875265555815564367719121918776683485464558455854534871877983553838752453778367327569383070720000⟩, ⟨25, 37, 17155290393267518437645090612093765357634784808606841427213235043296324559468221567994849475562617518289079704450129984000⟩, ⟨25, 43, 950470441988520761720802217959686686091828696394535066156337155722875983766202569833006620582875225854562454325223577600⟩, ⟨25, 47, 6612181087160100664700328509081033537126985421364659497307989172922788125994540019796045027844821988308516353209974528000⟩, ⟨25, 50, 502302287250231399266469956369713938706798845575425158182292089415430079044022716258954758413184333488309292674611584000⟩, ⟨25, 51, 20990473390786465895071076792050033173293905176604107986219108651950594038938717529321917647779690858349527434960434368000⟩, ⟨27, 41, 12769789019331245948179906312115766342498872830797037405169432912390576549449676778113548392153096633076279463528049216000⟩, ⟨27, 44, 51067033627145250314507948861229236087346451193293715372144250129804958014250719950143472524002406376017785141502050624000⟩, ⟨27, 45, 42258997315575357184281260471985669066122071146788272823196921416805353484957664337827688188775872671959162006707406460000⟩, ⟨27, 46, 6565351899790802875566145755286223914666648113616015680992408428515252851810288429745224681677310182831554811093239744000⟩, ⟨27, 49, 6653823490371647854792111509098364663516736047025358484894670546062209384122216092943676370096076846174936378074737601000⟩, ⟨28, 33, 28172664877050238122854173647990446044081380764525515215464614277870235656638442891885125459183915114639441337804937640000⟩, ⟨28, 48, 4067423399196995720889464036945000674406273578805881768695633504534702103478427848731048287638468261417528906535879168000⟩, ⟨30, 43, 4446279664565413951124666885261553715062536595668340977760427622512484259238710775084459641300084591861197630863493952000⟩, ⟨32, 47, 7830983790983330075223685296316735556701085951084109616570888839040130837433387234910150598612376460616032174376441856000⟩, ⟨32, 50, 7493496540187275613239984806626614804563845523045149827131252902553719970052168953340289124693419877039646800848372160000⟩, ⟨36, 37, 10583122805987567712237393926897280600907092600239150063548446406991253742319832460255977563797783764803685789505854835200⟩, ⟨36, 42, 27082794582251649657300417529461544844840985000611998194120040017891003671290909839237737860112438768198408516451990720000⟩, ⟨37, 50, 22272061239973836392199372061020031286677177951938167168321233792490791540128565736815375888492760535201281352455294208000⟩, ⟨41, 48, 63915027865255537794149876513408127332029609769501275900914828927946500220656567011583235134363692387641113567683714688000⟩, ⟨42, 42, 6362925839160048418971095012574418449671787431798461240674040234419201890295068848149791238254577083669225269127363904000⟩, ⟨43, 47, 17766089421208468525191906127281075388919447805153531873208910548926433193460462549499962335920866340708666743746915400000⟩, ⟨44, 44, 15088846431406222933844396591207377771519820985238486156767202446501373997949707193425009363703060995126434431999537728000⟩, ⟨44, 52, 23177762992507965714483100015634113381577050012346819902147036198770276098232474518003363562560309980933470403968000⟩, ⟨45, 49, 14085962378563513252440841530764591333533609318545897952994155758214273611379031790840869768532464796054586826247302592000⟩, ⟨46, 52, 46725644357643901305232023114654455614842014890679294875429389180384093948499604556767685521763965287149648767040000⟩, ⟨47, 50, 25597643292978155355685823540380222369996590993527908986451882711778688546347420854712362497630753916044950940148317120000⟩, ⟨48, 53, 685743224307902386900709863807833840551944946236730083636093089325414111144680208960229599092662189536833468781760000⟩, ⟨49, 49, 1973330414197337639975417685738161902062424036189170264287576065560618167672946385303036550908938452989786506935974080000⟩, ⟨50, 50, 24026983439561752057395450145347660589758699221499664912687816823769057471174107104149865539677580453123022407458242944000⟩, ⟨50, 52, 58092122077398296454724154500366845010835642151455586846285097680115999073553699168529867190982561400647852240768000⟩, ⟨50, 53, 1928181840876753002727682817602521801661856188113442968685552958583959732847747785359326908437746568656453448621240000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨13959, 6⟩, 29854286981879590172923501832439994692930839264350775252205409539780214331452919066404079670304834945571301816859149216000, leaf120_low0, leaf120_high0⟩, ⟨⟨13959, 3⟩, 9830696425711924277176571707728806560328131747274666011156113132610667999296736118851569012459534758302816381820372480000, leaf120_low1, leaf120_high1⟩, ⟨⟨2544, 3⟩, 31111190158305161365119977121783463073018337543416596920481613809496901704809557734923351129757304032211840134979523008000, leaf120_low2, leaf120_high2⟩, ⟨⟨6624, 9⟩, 27762900634541377182326795727510803370092597179999564068053099318788714974247094122196174326554724226054512048703699904000, leaf120_low3, leaf120_high3⟩, ⟨⟨7104, 5⟩, 2223139832282706975562333442630776857531268297834170488880213811256242129619355387542229820650042295930598815431746976000, leaf120_low4, leaf120_high4⟩, ⟨⟨3384, 6⟩, 2217611161796234369101968424398205154928952350146823836655864011780888114928398162207087497249696791464344217659189440000, leaf120_low5, leaf120_high5⟩, ⟨⟨4803, 2⟩, 28828945103351046798325589517176667014076380551908709876526232153151545494069176108692137464246058289036474829569462720000, leaf120_low6, leaf120_high6⟩, ⟨⟨11576, 2⟩, 37081678918669310410864796102494872072485247449682830530695051492043061792396772701776995094274962916281341297663528768000, leaf120_low7, leaf120_high7⟩, ⟨⟨12935, 6⟩, 5738502459972403764716835080277983224683720700859601702862556967294527576648918539450582203519131968402415652286803456000, leaf120_low8, leaf120_high8⟩, ⟨⟨4801, 8⟩, 19297608416858518683205148992114678323436200203406370990463751286675470932777912324394150508245133762554575573273877216000, leaf120_low9, leaf120_high9⟩, ⟨⟨9247, 9⟩, 12791584383270097338138172411642374280022002419710542948710415595227031899291533035639972881863023765310240055497779088000, leaf120_low10, leaf120_high10⟩, ⟨⟨9247, 5⟩, 5819822186033772430587399367583106929432834340233035144929348700968117540192801268330275310041082442573938885938075840000, leaf120_low11, leaf120_high11⟩, ⟨⟨9278, 0⟩, 14665951908805106525080246406309429462170742537387248565221958726439656201285859196192293781303527755286325992563951116800, leaf120_low12, leaf120_high12⟩, ⟨⟨11326, 0⟩, 2078256744378223266753566783227562655767253833883821009458154128261122336105103051107669310111347264991660351413536448000, leaf120_low13, leaf120_high13⟩] }

def tree120 : ProofTree 40 := .leaf leaf120_data

theorem checked120 : CheckTree leSystem118 graph tree120 := by decide +kernel

def tree118 : ProofTree 39 := .split normal118 beta118 tree119 tree120

theorem checked118 : CheckTree geSystem117 graph tree118 := ⟨checked119, checked120⟩

def normal121 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1]

def beta121 : ℤ := 20

def geSystem121 : LinearSystem 40 := leSystem117.append normal121 beta121

def leSystem121 : LinearSystem 40 := leSystem117.append (fun i => -normal121 i) (-beta121)

def normal122 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1]

def beta122 : ℤ := 20

def geSystem122 : LinearSystem 41 := geSystem121.append normal122 beta122

def leSystem122 : LinearSystem 41 := geSystem121.append (fun i => -normal122 i) (-beta122)

def normal123 : IVec := tab [0, 242201, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta123 : ℤ := 485760

def geSystem123 : LinearSystem 42 := geSystem122.append normal123 beta123

def leSystem123 : LinearSystem 42 := geSystem122.append (fun i => -normal123 i) (-beta123)

def leaf124_low0 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf124_high0 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf124_low1 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf124_high1 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf124_low2 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf124_high2 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf124_low3 : Dual 42 := { den := 1, massCoeff := -1, terms := 3, row := tab [29, 32, 34], coeff := tab [1, 1, 1] }

def leaf124_high3 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf124_low4 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf124_high4 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf124_low5 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf124_high5 : Dual 42 := { den := 1, massCoeff := 1, terms := 3, row := tab [29, 32, 36], coeff := tab [1, 1, 1] }

def leaf124_low6 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf124_high6 : Dual 42 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 36], coeff := tab [1, 1, 1] }

def leaf124_low7 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf124_high7 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf124_low8 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf124_high8 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf124_low9 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf124_high9 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf124_low10 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 34], coeff := tab [1, 1, 1] }

def leaf124_high10 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf124_data : Leaf 42 := {
  den := 502402751329231840114542772771848819888893885191623844072488330296044830934601424707188196106696996567870405299229018224670027583901840190
  productCount := 86
  products := tab [⟨5, 18, 2358703430534082324434399456013892519340788393347387560178878431931972967328820844373423759819888812800233533157098252555350104617094800⟩, ⟨5, 22, 47997043016350859013101237528606685159919095904501979885010697561930365802466846590178205604808453972620328469103320204646563499560321600⟩, ⟨5, 27, 36511906301145315051201096230447609492702611030740810342885254796621383869261543593861864886746825372561754546690547078073370078738458750⟩, ⟨10, 33, 127498253109111181114139803827796268749381830615623740866225054091017704928843693497067365289116165071364889351198797385862006259241873600⟩, ⟨10, 53, 11641064369965159959739042193278320763136793448630338361029171968327676339975290191682007263403768323661640376447288570843294967543149580⟩, ⟨11, 43, 3002413330898961365166496518710910995734589209858527193136062386463208617775132509072943789890256875257667784237820285623244455877138600⟩, ⟨13, 14, 1147040709369314007087961379294427184062986136490852854607536771692945758084563561304884157172685655539839594891465588571437379642559800⟩, ⟨13, 19, 39632784788695647780867565801514175464190230961999491208388486320304752272378934002209593662681287197910188508407669477971799205654293600⟩, ⟨13, 22, 39632784788695647780867565801514175464190230961999491208388486320304752272378934002209593662681287197910188508407669477971799205654293600⟩, ⟨13, 48, 50672957094352130231944921154660082094472583122023949724580923360545928471543892826354513393621375159125312287972789765229698557493453600⟩, ⟨14, 14, 24434824506351294115404045610165270903206530295495534475732082261046168355495364690288386351728456704845123896869441328073395567759298800⟩, ⟨14, 15, 3735344466198955651334773859709733134718125857122628626900379970271451613688021114137838370569786744434570576672579388805126931475399200⟩, ⟨14, 19, 3735344466198955651334773859709733134718125857122628626900379970271451613688021114137838370569786744434570576672579388805126931475399200⟩, ⟨14, 23, 38484973104048432354803606723123608445790161598975829063364290849697859766374841492805932237172698387123587522194158814325802890792849000⟩, ⟨14, 27, 40458616335980635344809010852544107464778232716469409250897030962405004201062251119542917030060416975524495068740562992608436503967231600⟩, ⟨14, 47, 15779014783409533137704996360896956866193088184139244670794632726178085491238657030513167740001140613267893924700437430725175008902047500⟩, ⟨15, 15, 125740669530974299664648046640117685194001427976833758422216628309610461022506939896102707107194851338655386069581683819482929659370710000⟩, ⟨15, 27, 51583708820920765101641283504355159610139509162745861850842466498550784209561207086361250311012926678223716883418550875135613838727651840⟩, ⟨15, 44, 49819374273696825408409808621924715879875339207531483341599411349311769811332063728295094301335444854717781734545805689098546972240676900⟩, ⟨15, 47, 97184451414415023193296528717640279674151058428610743330763901726536483471739413591191418103981685778985187758123291462470041697362493100⟩, ⟨15, 53, 56753025320239503039585466911089825007027525175486308461859569381652082897228461538784990576555213601321174622796625176762340572759097660⟩, ⟨16, 25, 10959440623847796977021830767495089581827980054967712349074536181433633293662156093202348973583341016535643063934301524789324768525123600⟩, ⟨16, 27, 5080488175655995298809824446268125797276731853985328036924617925857968739740842200745902637724412195660727733777704887807422641068506440⟩, ⟨16, 55, 594736824201471364730080729900877952852230058098099228368524211254055499233315876890240233470393847073859893952755446736413562058800⟩, ⟨17, 17, 83319447171168041712879491675183812236416809805595465028001916094309866873142579876369134842548597147208249385358785054993567680669702700⟩, ⟨17, 45, 128437940292850230226927355183376609392481924043085620153190118474718737441702947764921227874299222756145776076029794682523720224411557400⟩, ⟨17, 47, 46076815412609990512348892798750945689973257465180623951825847290746243192714059345500285800945651183972738820645679565664126518812838640⟩, ⟨17, 50, 57933144939374918036627886827955586963695394319021940584885004661799857777889166788173714388166002541991369180170468044332067881455411600⟩, ⟨17, 53, 37311510743111675318643634918188672857758688937251679902725988874032712275932072735088407972694925106109393661806326243790071862155390800⟩, ⟨19, 27, 1283279261056857050075420393693382136959356137376739592127972173694789890270852719927303348254498894320433569763631999474558294466005600⟩, ⟨19, 48, 58811905462208463636146383447459721073774925543712819090786430839529218869063077143268605876854064520406321047162417450390062010763975200⟩, ⟨20, 20, 1431349945024955940468738131427233921993127999381748006604276655274957954532874187611222965360787228280483597044051076337007328442852400⟩, ⟨20, 25, 23471591645781869270734302039488634569546933222342301572147103951127286057534628780605838660009705583215672066321914312970146869749199200⟩, ⟨20, 27, 40458616335980635344809010852544107464778232716469409250897030962405004201062251119542917030060416975524495068740562992608436503967231600⟩, ⟨20, 43, 121947569739528392673315500862278940623811713664477872795366567354428764868537010274897192701781332742829325677147228210850628377725946400⟩, ⟨20, 50, 66170260629275646086937713519687296969409141708004028578481609083125739195649017931666146549874051523971429508226692929003992447087376560⟩, ⟨20, 52, 4012114534613072596946207450525803059205924479076088224209410481854477850561794688292655688215752538227655230434304236040238393200⟩, ⟨21, 27, 34700564883442850772985354159195373730482049066092647619568544858963169870702382332088297295368274155880913149959832850656637124682124400⟩, ⟨22, 22, 22020947125002447155555570245999830971962457873605236783423262763053208660889689409077207861565228185737245209718298783191263720215766550⟩, ⟨22, 33, 28119617390135794875253381574493979848111264614719788264072823097099453845580532081242869076957256555584873650884063122814714866610514500⟩, ⟨22, 45, 46823530821257185891353909604144803387719781682545998392367105597118083011381453588178722043175173132691789609095947930450161648582680400⟩, ⟨22, 48, 123111569325605940133721952147406195495971095817093915032904054803973680932578886882539350404437007439994891871161841765807895190176580480⟩, ⟨22, 49, 20075562907219899456021061763429718399758124163459783260661826981617724835656265117018474562319483983536413893377064737681652990834227975⟩, ⟨22, 50, 70188770465966405639603048518295757542442431087329981294440595691387460285145132038082690852875661951489302269755710500672807892539578350⟩, ⟨22, 53, 92691559463174239809982516297029664632141028536707337190471366843689486516098638670283987659154607345810107542531735515535595506557367280⟩, ⟨23, 25, 23789132908182525901229016385005955443092100300885827636257324072224836714457306960275816184158653122109232455043293086088119544424498400⟩, ⟨23, 46, 37630773127614051906646575289703901547065061607924615464036482315487626539210530711613321771318357524582963634770472909690546150008078800⟩, ⟨25, 47, 17859796145574141124272214737267479833462940245763294679005139780579189438862277150827516227755232293521397339932958793305502569581371600⟩, ⟨25, 50, 28570174921994909185128686114743382672573133232294697603926350448583736940101994111729163974899919321568493944002663275855522887363072100⟩, ⟨25, 52, 25399338306297988644795730132687398525113257373549825050656368160677946953756932706045088815778681900322971689262459081465156481200⟩, ⟨27, 35, 5617934209147470839826980173988360617151941684474368773525092239633501109085098848180151479059831022180747920027529544025602245980971800⟩, ⟨27, 41, 51903304475914977046907010697581532579556225237360416933565109245893234634129388670720705984642468068229010515480018618667829433494927600⟩, ⟨27, 43, 19726285377325527758705357904528455720032900231970298908195380849139052448237107822391725579058113065087597253986235201738977071251678720⟩, ⟨27, 45, 12122344440573286369814326426752364502885499597981077621616380573762981711445977369071992888940286472219966978718920509781785926410109200⟩, ⟨28, 33, 31214439185736539163299020019970832068080906755748119990177879366957736931543833245213977744598706093655161520152960010887813662580665800⟩, ⟨28, 43, 31214439185736539163299020019970832068080906755748119990177879366957736931543833245213977744598706093655161520152960010887813662580665800⟩, ⟨28, 48, 31214439185736539163299020019970832068080906755748119990177879366957736931543833245213977744598706093655161520152960010887813662580665800⟩, ⟨32, 44, 2014988625817217386782862636888873422271074576669760228548533847599640008185984651810986340273942448368113940758537143559984915575298900⟩, ⟨32, 46, 23593550060673790322588288481288134841251366774339476119910825419960425731209006291370628271568556329142667468402908211334040687343923400⟩, ⟨33, 33, 23789132908182525901229016385005955443092100300885827636257324072224836714457306960275816184158653122109232455043293086088119544424498400⟩, ⟨33, 49, 8928016377611235680371240590372455852690577068841565514538145664000989761633969690415075717702745538596037428412085954341171720707355600⟩, ⟨35, 44, 2309902669902342690135756708648087846526841047278131265830349912650621802487534895869146026858098009776780425574537599054204930038810080⟩, ⟨36, 46, 1810464254788322649025322825697149933764280820839616397542706688293730601949689512978519858888779521176395468693556496555998458679067360⟩, ⟨36, 47, 40458616335980635344809010852544107464778232716469409250897030962405004201062251119542917030060416975524495068740562992608436503967231600⟩, ⟨37, 55, 64439121196313267004056589402956288512600911548152402323231281800978808781846138631165803907908526582580504457357649247707097952900⟩, ⟨38, 43, 47960303087526340596832788938949147893262697331396880390303861449283450335686023835592949783004405860271415174194331135292118793880927600⟩, ⟨40, 50, 18455650923811574758941811253790334528882821836926293685154734506177927258650406361893278969692762669951215032906764694484106736942737680⟩, ⟨41, 44, 24942034148413593941359500630614991108773868755184076966146863418514692867285616162842374651712441275781192893171868755744872382865874800⟩, ⟨41, 48, 110770332579407797186055605801078758094809877494474022065955416265745727346561332506452229924331518196113788590051689409190281872315665200⟩, ⟨41, 50, 35650206120897522858928334484982643570903742575928583071192456930461961984515239621528410099143707128552281338203605914443675300007653600⟩, ⟨41, 52, 2320020101563737201858515346185431423033409377521757770506594858535291145876754424366922811472370907607754507219836551647650207600⟩, ⟨41, 53, 53786763051814256111190546654020327885155884033238133034055530171926390618511216972341262043045770421772854791981218152094530679756645304⟩, ⟨42, 50, 30864399155862360518366851584837078222363763481549091828415767604188342514466549888490466536346258390020803297352609898625297955979322400⟩, ⟨43, 51, 39821367688788757939881082672703599113170378640780161968752856393170735796955304353053600479304507220663226066297199488581041017037141200⟩, ⟨44, 44, 46166838497102227550145732055277323310989160931410218137339020551490130349717082580952256401663877789998084451685690662177960696316217680⟩, ⟨44, 47, 148767006331351631473862474096494791922487767825328077634970967398188729136367837145499705845202221884369058023514447878861153147919851200⟩, ⟨45, 49, 15607219592868269581649510009985416034040453377874059995088939683478868465771916622606988872299353046827580760076480005443906831290332900⟩, ⟨45, 53, 31214439185736539163299020019970832068080906755748119990177879366957736931543833245213977744598706093655161520152960010887813662580665800⟩, ⟨46, 46, 47300106198572780658695934129377829376398863429951046722060409470880099123456582886786139061426319933024530470257229843228280342206931600⟩, ⟨47, 50, 19726285377325527758705357904528455720032900231970298908195380849139052448237107822391725579058113065087597253986235201738977071251678720⟩, ⟨49, 53, 1023225724447575427911460456478531785375942826441942057674340338088615564238368309269937394789483334269755076501959119743970615648556400⟩, ⟨50, 52, 614551282845298033001803862965321920764455301729785165821293614242318498588226203776305477808004182268523016383480601024772167793200⟩, ⟨50, 55, 498229007033885667914746574625772819636786056634694375980202213808151023001329328425223650040155721565607865367091795349618728195600⟩, ⟨52, 53, 503453707538229517565440261201175921643861248454457173391353064543280173785752696006753637492571847961588096664920925812481273902000⟩, ⟨54, 54, 32807420442883145058042101524556868678103693107468208791578945462326533091028144471739439568403908032585066415730548421906233273310500400⟩, ⟨54, 55, 369349413064582826394268858273676486161125676982575485875293790959978228752678227282643050765062541367987125754042764495850447362100⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨13959, 6⟩, 80581956479490072733623002037371509736038652901363940967551404890585930801999682987644595028609425660216161654862960595483433852335903200, leaf124_low0, leaf124_high0⟩, ⟨⟨13991, 6⟩, 9939644132628336126168701304749190958301200010095196139386892384921965220236379925120381059816545842429761093861656844851052689060886900, leaf124_low1, leaf124_high1⟩, ⟨⟨7104, 5⟩, 28296921389265946185483459573794721201740871596704206340977001719532457840781146134039937114353586405634257551339513467691123624890949200, leaf124_low2, leaf124_high2⟩, ⟨⟨5088, 11⟩, 22301526393755047180965443931830490552780721825139047856290554643716854147321082903397550419604078195502084749998309988402496426885182400, leaf124_low3, leaf124_high3⟩, ⟨⟨11576, 2⟩, 65381320434050898404013798619782349491590209779978612712629595986497908210820122994378396958843082365770856908813538548571930639625908600, leaf124_low4, leaf124_high4⟩, ⟨⟨3384, 6⟩, 24668930609406156813515701136969249546590544957009264147355862689894514878661787346003724185038429942735855622827471903671703549246813040, leaf124_low5, leaf124_high5⟩, ⟨⟨2544, 3⟩, 89194882987261656594644301168177522552028291526690883933286065920557977753662692582338491961015143257956657194060269789565902325683400100, leaf124_low6, leaf124_high6⟩, ⟨⟨4803, 2⟩, 49641264362552049465183255331508736258834923017740418941141165499297434477649493545807967851473435082340860423548197294836107653219061600, leaf124_low7, leaf124_high7⟩, ⟨⟨9247, 12⟩, 71686634583176152452489001302871691788764032501735108249907411082260676628923496768352807730078903751693185621278753074096015070169968000, leaf124_low8, leaf124_high8⟩, ⟨⟨4801, 8⟩, 36961589724799747814229513001460206754029629564416419233211797989211925163782148980903433358921472922109381605412730382686153819217744400, leaf124_low9, leaf124_high9⟩, ⟨⟨9278, 0⟩, 23748080232845776344226595363333151048194807510750745550750577489567185810763390539200910438942893141481342873225616334814107933566022750, leaf124_low10, leaf124_high10⟩] }

def tree124 : ProofTree 42 := .leaf leaf124_data

theorem checked124 : CheckTree geSystem123 graph tree124 := by decide +kernel

def leaf125_low0 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf125_high0 : Dual 42 := { den := 242201, massCoeff := 242201, terms := 2, row := tab [8, 41], coeff := tab [242201, 1] }

def leaf125_low1 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf125_high1 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf125_low2 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf125_high2 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf125_low3 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf125_high3 : Dual 42 := { den := 1, massCoeff := 1, terms := 3, row := tab [32, 33, 36], coeff := tab [1, 1, 1] }

def leaf125_low4 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 36, 40], coeff := tab [1, 1, 1] }

def leaf125_high4 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf125_low5 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf125_high5 : Dual 42 := { den := 484402, massCoeff := 484402, terms := 5, row := tab [14, 27, 32, 34, 41], coeff := tab [242201, 242201, 242201, 242201, 1] }

def leaf125_low6 : Dual 42 := { den := 242201, massCoeff := 0, terms := 2, row := tab [8, 41], coeff := tab [242201, 1] }

def leaf125_high6 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf125_low7 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf125_high7 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf125_low8 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf125_high8 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf125_low9 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf125_high9 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf125_low10 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf125_high10 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf125_low11 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf125_high11 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf125_low12 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf125_high12 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [40], coeff := tab [1] }

def leaf125_low13 : Dual 42 := { den := 4, massCoeff := 2, terms := 7, row := tab [1, 2, 8, 27, 32, 33, 34], coeff := tab [1, 1, 5, 1, 3, 1, 1] }

def leaf125_high13 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf125_low14 : Dual 42 := { den := 242201, massCoeff := 0, terms := 2, row := tab [8, 41], coeff := tab [242201, 1] }

def leaf125_high14 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf125_low15 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf125_high15 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf125_data : Leaf 42 := {
  den := 48329919749274885815506181705139617858281032034940672
  productCount := 83
  products := tab [⟨1, 16, 6545050454562347461798924386801530679494900897509624⟩, ⟨4, 25, 1137302232783699584503508830719761463923456398414304⟩, ⟨5, 19, 1305303687389035791179118379983845996258703289103856⟩, ⟨5, 47, 2056692352982720991985327326017996699940540648290136⟩, ⟨10, 33, 1356584035002169846767757539302495685465377637092352⟩, ⟨10, 41, 5602146174546410066271419146853790532531782242271752⟩, ⟨10, 53, 2661690183762436086294771187197672338171383971759584⟩, ⟨11, 17, 4768976465883700690738007726335396969074695070816444⟩, ⟨12, 49, 2742900775856033205842911373770271421681163117169944⟩, ⟨12, 52, 33623550733864679855997479926001234596144228776⟩, ⟨13, 15, 2106579057750211574610727311640642012556850222010224⟩, ⟨13, 22, 5095481726226771279842110137755428747824262296181692⟩, ⟨13, 27, 5095481726226771279842110137755428747824262296181692⟩, ⟨13, 43, 967235626460394979462421297293909942936858073994054⟩, ⟨13, 48, 643635139177067906531228751270613948103974894478804⟩, ⟨14, 14, 2412949703688562680966634061969982141348705659870512⟩, ⟨14, 17, 1135546018034681629979670143830639920175079466441488⟩, ⟨14, 23, 3921484614315166328673115612636289879339030291060848⟩, ⟨14, 36, 1903771192665796327468549900464524592135253514003460⟩, ⟨14, 38, 3077768304577401278637544425583663460620485519124304⟩, ⟨14, 47, 3991264626389253344022411010406513880136308003434904⟩, ⟨14, 54, 949832249332287879458878211531731434224838288248912⟩, ⟨15, 15, 5922675234511313116541883911062710822336787329535712⟩, ⟨15, 27, 10981238878725260330266054118650046815206667724738336⟩, ⟨15, 36, 2106579057750211574610727311640642012556850222010224⟩, ⟨15, 41, 3491882415346219998799489168967365952199788917760616⟩, ⟨15, 43, 12571279683407831303122809319069456772620168934567070⟩, ⟨15, 47, 4985932625716416747572904839606087195027162424711344⟩, ⟨16, 48, 1934572273406532352037083684388517180195767355144768⟩, ⟨17, 17, 12067474309231172208229656432756671075811889440457284⟩, ⟨17, 27, 99378607425487912001866189180734110860137859333240⟩, ⟨17, 50, 2407023880979263272167572367231560831337664090616180⟩, ⟨17, 52, 455001048071425359634428905191026249916397232⟩, ⟨17, 53, 1702946995531726878790817880619119023566843730512588⟩, ⟨18, 22, 4865752500781358224251116138295080041105037200518000⟩, ⟨19, 19, 2177453948543323608244267632872695673453890544299900⟩, ⟨19, 20, 5257806535133588776869210090684663699665686423478316⟩, ⟨19, 22, 495554682933285123638586913817510881534679685393344⟩, ⟨19, 27, 3094615978340932664486969967557024053003859187371200⟩, ⟨20, 25, 7642993386071642621358427319159116651677495273964904⟩, ⟨21, 46, 1879633637051451441411810255313316258351752608822728⟩, ⟨22, 27, 9660206003372252397167103563062870099887050564971784⟩, ⟨22, 39, 4508897672048598740694806269487849346942650729310448⟩, ⟨22, 40, 1814339925563681114924602666387670518919233625782704⟩, ⟨22, 45, 7024858017470464737452252991737241321885303908656488⟩, ⟨22, 48, 6903909117097238397838103593302250274432413071004932⟩, ⟨22, 49, 196599811358413924749675443003976110161375307468320⟩, ⟨22, 53, 11028495027228844995262032696986793991087936737460496⟩, ⟨23, 25, 2177453948543323608244267632872695673453890544299900⟩, ⟨23, 44, 1296377850454120374347214490784774333334116341124508⟩, ⟨24, 46, 1210585859867087477027759056840421468510519325913808⟩, ⟨25, 34, 5257886622955920088515888338638388083233449612855416⟩, ⟨25, 37, 587283857353919025276998879654683627553127812999636⟩, ⟨25, 52, 13244212750943064746481736347924171291122875016⟩, ⟨26, 47, 1957313745557233079983461136837262589080402788956896⟩, ⟨27, 41, 5151308331323653656472297293575020752944399835661336⟩, ⟨27, 49, 2335340173754019905554505168069682440650086699373408⟩, ⟨27, 55, 46457619974009132385935333651657996504120512552⟩, ⟨28, 28, 8439566043661420587159038075085400558332515105116640⟩, ⟨28, 33, 2572612190209506648020221368211962531766775649916880⟩, ⟨28, 43, 692978553158055206608411112898646273415023041094152⟩, ⟨28, 48, 2572612190209506648020221368211962531766775649916880⟩, ⟨28, 55, 17453371364505188399526305647078158593107329664⟩, ⟨31, 43, 2177453948543323608244267632872695673453890544299900⟩, ⟨32, 46, 2952367834240226915866618143643305451479564072392948⟩, ⟨33, 46, 1017299794574871332138768824079745161473054978721676⟩, ⟨33, 49, 704076885447536393376754486612441807770820360103592⟩, ⟨34, 50, 2594709979463892416214620994813202248396266439400576⟩, ⟨36, 46, 2795856603263596831791477733626283681574839670434448⟩, ⟨36, 47, 5095481726226771279842110137755428747824262296181692⟩, ⟨37, 47, 4392032526736740897539832494087679140590627347663544⟩, ⟨38, 43, 1201110749982944067497089347335239293390865918138946⟩, ⟨40, 43, 737907110352325000699311573447837062555986707900776⟩, ⟨41, 48, 4590403652231886289210901694842677814802596204170412⟩, ⟨41, 53, 8371386181641472119188248572564650968946884826994664⟩, ⟨43, 43, 4153398496400839671717029243024820361302666801154794⟩, ⟨43, 48, 1300932081591743034676505914746812452127466717958788⟩, ⟨44, 47, 4095917897983877537291202899949646718680332027522168⟩, ⟨47, 53, 1957313745557233079983461136837262589080402788956896⟩, ⟨48, 54, 281711987525893743842308960247813280132812063554672⟩, ⟨49, 55, 18382441968699378158769086929968409668492402008⟩, ⟨50, 52, 16888140490151718753542713527518174131205610612⟩, ⟨53, 55, 28013733370285036393844735113684031034925959856⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨11576, 2⟩, 4702523694292347243701864398504179042093240959251822, leaf125_low0, leaf125_high0⟩, ⟨⟨3384, 6⟩, 3974722059916162519680506158721090582018556950601146, leaf125_low1, leaf125_high1⟩, ⟨⟨6624, 9⟩, 3416673751177655177496070661095339661184071001195592, leaf125_low2, leaf125_high2⟩, ⟨⟨7104, 4⟩, 1497916672336910778006600717945665824259955103359597, leaf125_low3, leaf125_high3⟩, ⟨⟨13831, 3⟩, 4073745867737251248990296967369107590766855103049736, leaf125_low4, leaf125_high4⟩, ⟨⟨7104, 0⟩, 1876297561224215504842747653014771604971122753536347, leaf125_low5, leaf125_high5⟩, ⟨⟨4803, 2⟩, 6965430810738530927880502794272702464624630124259420, leaf125_low6, leaf125_high6⟩, ⟨⟨2360, 6⟩, 2961337617255656558270941955531355411168393664767856, leaf125_low7, leaf125_high7⟩, ⟨⟨2544, 3⟩, 4182915172572214897441395876203923169763093041020172, leaf125_low8, leaf125_high8⟩, ⟨⟨12935, 6⟩, 2005135081296838295216299482075721110562170273318292, leaf125_low9, leaf125_high9⟩, ⟨⟨9247, 12⟩, 4675436932507706945010488150849719598818500305836942, leaf125_low10, leaf125_high10⟩, ⟨⟨9247, 5⟩, 1667509550135170861974047720003092193118323569367750, leaf125_low11, leaf125_high11⟩, ⟨⟨9247, 7⟩, 1759681746324422122498478104079388597754151856036012, leaf125_low12, leaf125_high12⟩, ⟨⟨4833, 8⟩, 1668484202879986270773847313593675117012583104939316, leaf125_low13, leaf125_high13⟩, ⟨⟨4803, 8⟩, 2106171022903449725802683660528711734461663376583088, leaf125_low14, leaf125_high14⟩, ⟨⟨11326, 8⟩, 795938005976366737919410091351174155703720847817584, leaf125_low15, leaf125_high15⟩] }

def tree125 : ProofTree 42 := .leaf leaf125_data

theorem checked125 : CheckTree leSystem123 graph tree125 := by decide +kernel

def tree123 : ProofTree 41 := .split normal123 beta123 tree124 tree125

theorem checked123 : CheckTree geSystem122 graph tree123 := ⟨checked124, checked125⟩

def leaf126_low0 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf126_high0 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf126_low1 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf126_high1 : Dual 41 := { den := 4, massCoeff := 6, terms := 9, row := tab [1, 2, 3, 8, 27, 29, 32, 34, 40], coeff := tab [1, 4, 1, 1, 1, 3, 2, 1, 3] }

def leaf126_low2 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf126_high2 : Dual 41 := { den := 4, massCoeff := 6, terms := 10, row := tab [1, 2, 6, 8, 27, 29, 32, 33, 34, 40], coeff := tab [1, 1, 4, 1, 1, 4, 3, 1, 1, 4] }

def leaf126_low3 : Dual 41 := { den := 4, massCoeff := 2, terms := 9, row := tab [1, 2, 8, 27, 29, 32, 33, 34, 40], coeff := tab [1, 5, 1, 1, 4, 3, 1, 1, 4] }

def leaf126_high3 : Dual 41 := { den := 1, massCoeff := 1, terms := 3, row := tab [29, 32, 40], coeff := tab [1, 1, 1] }

def leaf126_low4 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf126_high4 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf126_low5 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf126_high5 : Dual 41 := { den := 713514, massCoeff := 713514, terms := 5, row := tab [6, 29, 32, 38, 40], coeff := tab [356757, 356757, 356757, 1, 356757] }

def leaf126_low6 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf126_high6 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf126_low7 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf126_high7 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf126_low8 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [40], coeff := tab [1] }

def leaf126_high8 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf126_low9 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf126_high9 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf126_low10 : Dual 41 := { den := 2, massCoeff := -1, terms := 6, row := tab [23, 27, 29, 32, 34, 40], coeff := tab [1, 2, 1, 1, 2, 1] }

def leaf126_high10 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf126_data : Leaf 41 := {
  den := 5657645813787629871218752346442802786067870841702756953650802211721990272859919885376632990929612765692117371900899705296856211491917219903
  productCount := 83
  products := tab [⟨7, 28, 402964485642598714652182276445078021226637177843145984412336142971757304206238033447328752369528385446997770969002702720622914550720220000⟩, ⟨10, 33, 1622903343611116289512342707620719004372840598956491684154352032698366628191242642435201948985294240161996441104165147913240206617657593600⟩, ⟨10, 43, 1647687652556803635852096991994982915204025633693733797541223018834176255582309167847989827519410092434571093704814855059017772923111337600⟩, ⟨10, 54, 40011466608359872374233657434857817666350678761794693218876940928737429639714158342294877533721206023167246848690225927846857993579292000⟩, ⟨12, 46, 13815925222031955930931963763831246442056131811765005179851524901888821858499589718194128652669544643897066433222949807564214213167550400⟩, ⟨13, 19, 1054307395978918904760843518245437203883362216171027934649850815642956827099596643731325967223203873356916687697482031968571512180419800800⟩, ⟨13, 43, 553532922120932186597987449227354955574392257127335821864426794618678770637975029699252137384599947353951067780219139218417442485917659200⟩, ⟨13, 48, 771751762753664683756733125311223447192567796249565364570001128220654229632456520146105730114816730499413664793432819140287079197319174400⟩, ⟨14, 15, 204599515257402479458306133191265085871864272750170913972376709573018661437544631699388994835169978346768113524072881702112502463393983400⟩, ⟨14, 19, 436218470766188870263198813837695207464312002893192517518513041499239706039332256207514854083761428844165904778874608001212637312242271800⟩, ⟨14, 23, 164585349190460682289938593782949684887912319328516934433431256649410110576162385152014419876892466376024689582685031162110420953952345856⟩, ⟨14, 35, 35508083964992171257635810635704364548255142114546671262442674355586647809972271901258341108377689529346330780783250708352797407691078800⟩, ⟨14, 46, 191783775539731727244631835975894759932948677183653207496583032112660086476460406427135446890446729887316905234060947328730363399732606400⟩, ⟨15, 15, 432099392445678662452900139609640688749133348542599512816894051475825296669214510407369833243496323702330603696904120127103797374652130000⟩, ⟨15, 47, 1294072393390825796944949543167892396869742957063478686009021909848046720185656131512526209283098018402844055121878470259968616635852649600⟩, ⟨15, 53, 451146532331071509240335450361398988075029054193873870651983576618466561183311494860384354053712512224151728584003284502821533730189956650⟩, ⟨16, 16, 461122745576721739174396922236712479211823308463517273197113434578088671872868751503488676379224582519034690641143406273154196638228555200⟩, ⟨16, 17, 1556399101495515171100666053496684397917391187913493337760731529837356855635890221389445357457086923316302577091802303321619487590137690400⟩, ⟨16, 19, 34445183430271451773008457602976532225400219037551108804561336056763912030779799023442896092956946920400905354062696780502561462965673600⟩, ⟨16, 22, 4398197011599176393085368852028506933964035234651184226821869005185721452608376310254595260118514798557695532605344654829464608393175793600⟩, ⟨16, 27, 461122745576721739174396922236712479211823308463517273197113434578088671872868751503488676379224582519034690641143406273154196638228555200⟩, ⟨16, 41, 37467691247828383799447941465489373629284675343826288881782777796844189079838291321857587306411778355469196717912569180116196823126568800⟩, ⟨16, 43, 367799477755929105977754744710941575932595646682990759309890595045885404848737643683397424916095736284854409081765067248024004760863870400⟩, ⟨16, 48, 205624868374634484299150956017768784663312055235848324756201433703345315978136417067515419433422895751458675653341566061177674153918916000⟩, ⟨16, 52, 2198998835551152310954430047063353605892925968983748773625260468245199877697784981641888714483801664450717456972173153041933689676600⟩, ⟨17, 43, 1175310347452245961871888379738222673397642708035870674861951820014244806940263468308045946422310000470339242055579206745722328859053793600⟩, ⟨17, 46, 1006221251867015287070408978350038446829413613344435536647340841302496795993106863922235809440313631472550272931054668283456118038529966800⟩, ⟨17, 47, 1350720077780351410939679297145411680951845866740577459290070653392410200670861459297291116005387125887008905344810399720461177200629854080⟩, ⟨17, 54, 740878990031463636796226556835450590455260068405898402769538022863788072162040498638160148999404331528980187481580683430630987181109890200⟩, ⟨19, 27, 654361530974100013070604119985307248962624785457224121995762065043554143571423505450210862036135285649304916681414706162049812070633207200⟩, ⟨19, 48, 13265231836863038578468087130806319854682264893124899463421335163712714070470297748184046150687405701467406106459080764824257257425819200⟩, ⟨20, 20, 37759430779235278890211162366777944947866424762521265547158172062225623255098433745943241490110201546223684345304546915667713372361147200⟩, ⟨20, 25, 164585349190460682289938593782949684887912319328516934433431256649410110576162385152014419876892466376024689582685031162110420953952345856⟩, ⟨20, 33, 243077180598156217130682670732068546424145476988948211434981716318946189089391277748678654490576950877587484614599267290979407960992992000⟩, ⟨20, 43, 525526514105970248240732810337430053343116259104117932878880645324676695598776846639233271014750981171631809988254090793385959504637388800⟩, ⟨20, 48, 96711476554223691516523746346818725094392922682355036258960674313221753009497128027358900568686812507279465032560648652949499492172852800⟩, ⟨22, 22, 1852903971254785726100670867508367846694846223209665808325087464682862222431956339251444390440976885082649750510196063964464274361402611600⟩, ⟨22, 25, 52204118832037701995078562041881387940225937503278151060200225580839423769832359765633178161644092564483033027956613113702844016536211200⟩, ⟨22, 27, 2304635967320482180227604926344327995702677289219183337252200693702976567505030335733126878636042097129825046510989668742032406734612193600⟩, ⟨22, 33, 655346153292250126413510806142921998474385198176447278113988033749477691886353280410684409645304420778605216556985096849662575464229751200⟩, ⟨22, 43, 1037961544878470549648272300908298642582844972509461610081636074315159046834486618247119363080208464467662165407598589612469628270645850400⟩, ⟨22, 44, 474138144964025323414531481240518981804787046763210591126886476899135864980875500827221608790311677626288566394060077031277897283823646400⟩, ⟨22, 46, 406392521548628709351476897501033332843832795525079226307900241990840986061738987985387718093911415655589132288231965149401171457602403280⟩, ⟨22, 48, 2132532877963422717878774390351942042220439616428325109516588051205345987318581882794831534578942680322719491052683880853039890449961844800⟩, ⟨22, 54, 815422298313503491549907067730250051351923245783521956073105258422066328532921959355231584243278400472853638891082978010678297764521464400⟩, ⟨25, 41, 52204118832037701995078562041881387940225937503278151060200225580839423769832359765633178161644092564483033027956613113702844016536211200⟩, ⟨25, 47, 619915692597885992409757691476239170488555138528773245642292634656350266929264021530532902322835682941812137636293981510310425271301932400⟩, ⟨27, 41, 451721078643648224053291870207621231020080032188460663468718804040224902636636781892186173664082317319668548388341197274934933164684326200⟩, ⟨28, 50, 817390057505740463568126337749953728949352081651009208721272441398008782163837624559844985401351572565065960126472224521458446841069989600⟩, ⟨33, 33, 75357661802753194055651956041757828313817436167962095363667615589349531930043612566400044961563853393223394628342595594844358979300670650⟩, ⟨33, 41, 756663472696941557000139470650907485355087695072437900251856122402771175539949002290127643529118355770144182552298130227647219032932755680⟩, ⟨33, 52, 598110525212047310854550961391350740087602095452570732066145757235708310555542133346782278401474496261529461852644000379043441582375⟩, ⟨35, 53, 75357661802753194055651956041757828313817436167962095363667615589349531930043612566400044961563853393223394628342595594844358979300670650⟩, ⟨36, 36, 67453011963303558315548604009405608560619803003490546898947236331725455154164911947546893392169043596731430156838127525455090554898502400⟩, ⟨36, 46, 21322693637269168167273765683249605846816530063760438270662811987400022177345158252263174685684089943501942353284414370091252714668763400⟩, ⟨36, 47, 889706587735731258850600513267205327834102633466907319454914429216191247948256845138787627610721623932895562386238386700420496336259530900⟩, ⟨39, 54, 365007830865941029272041236212186801162708772704372233622528996601514358132618192877451334404398614946828948671277286851454562599491089600⟩, ⟨41, 43, 530219923209484883407017676289690507765191270751304876956310143878924821983581834246802376083835475162206212256268396605537240521711824800⟩, ⟨41, 48, 2031195065808279545555010557030163854105966944427570529484388593172174908872844672273382863520099122580646207360741819563041808511178524000⟩, ⟨41, 53, 553048381935642110082413041609139215020126719091961749483123990918137204429028801230610252184642171073931277846311709347400536702712061040⟩, ⟨41, 54, 962060421603755645795809155351777847994378270645923383315542495722712181068733910868103010103325210534582697004872037652936791750140711200⟩, ⟨42, 42, 544199515528803186110674910251018978503022244603705607841937514896813149194094093373550401475886501231978187538029566512649588340257586400⟩, ⟨43, 43, 340196841055445691334595295972927044743805692729695951075638136701803578233407544472709544353380669878547765232183928790963533507760976320⟩, ⟨43, 45, 2046684736380082773954339748269884647346454875370769371991958456396088261363776430346432546918720915851728213479771866841489407857611536000⟩, ⟨43, 47, 573465404469409620119538311356060503793453949248851081114971804796781635280974271260564615399346386720547448101545328888404785566673973600⟩, ⟨43, 48, 675189382610043179661656525421308506677520960208293493882003226223788905270007727153968620636943116948969598468062306336332616824984546400⟩, ⟨43, 53, 483041312992280551011025755499585521282560168787002742467380956014810890164830906262582342221402649449378758113536644285809666620457792000⟩, ⟨43, 54, 388923488957049947409092273171309674278632763182317138295970746110313902543026044397885847184923121404139975383358827665567052737588787200⟩, ⟨44, 47, 677059607581659466592319112744408795927221272647536364498182884679694256109930303673501942423896775102191730199262705036755471444793717840⟩, ⟨45, 46, 2046684736380082773954339748269884647346454875370769371991958456396088261363776430346432546918720915851728213479771866841489407857611536000⟩, ⟨45, 47, 2046684736380082773954339748269884647346454875370769371991958456396088261363776430346432546918720915851728213479771866841489407857611536000⟩, ⟨45, 54, 2864082642941853986544832293620064263986192402280067912950841615477967401157813326406235969335262448703733882778488735855615414511966866400⟩, ⟨46, 47, 411340767680270850031841464646749249701240935151351545756973976503851997156603696502539018688151240086086735361969814920202966552823391200⟩, ⟨46, 50, 86732403206942355422542817331079764663072898231050713531768387753779649957220006916045334767082925603521265515639591156330299957308319050⟩, ⟨46, 54, 242717158216269264612971240831597147657735864178290422970650027362191876551924865743841489986990294515204949525027082472213401687710622400⟩, ⟨47, 54, 570633398561637205663916864976247754339240898040906653055638812645171893218398183452940524019668683391660016926437185225336714715809563200⟩, ⟨48, 48, 785196523399347740788430713834394407457822093450793305537435363197309697296437649114319103501903340207800563684432924379337200337938700800⟩, ⟨48, 54, 525417574115483936000218562242418148274015281438466167138234111194219673066521710476994623985104473920145153311225016562292803211207737600⟩, ⟨50, 52, 1109924964344416715504303508053247996633402609976641484550440701080826014388906062209474957961930311983825374323609748075008414180800⟩, ⟨52, 53, 5064654004397085683914983607580356682671577996167479381937617863955862224207835435312070381121251246518596151075538725875882623793600⟩, ⟨52, 54, 2198998835551152310954430047063353605892925968983748773625260468245199877697784981641888714483801664450717456972173153041933689676600⟩, ⟨53, 54, 558387212395475894873336825974509231201425059174379497059418194987232858856509954280868289037641456571359369336041510518565964945031527200⟩, ⟨54, 54, 48720097984259082486257387825953889498574690866891449913017863916671453615118036508938606529758265073634865054077915575436346353430457600⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨13959, 6⟩, 983592033800779894596077740140628549725658201828541311048191837156375617360149859109961001959001830958944489639220783414037851232981900000, leaf126_low0, leaf126_high0⟩, ⟨⟨13831, 3⟩, 349852912093238530706859312093836289100299486205162432403219047095974451037005953420525351438844962206103718470261357097021378463293138000, leaf126_low1, leaf126_high1⟩, ⟨⟨11576, 6⟩, 52601851658883030561415033524380225994006067967210667965230160150734765454029171390913699534518188827564709028557005698117677151476246900, leaf126_low2, leaf126_high2⟩, ⟨⟨2544, 3⟩, 980440068419736486297485763746086990054946433499954394574151040587306322768154833425085899657269575091553326615604189539915593573348935275, leaf126_low3, leaf126_high3⟩, ⟨⟨11576, 2⟩, 976189079148395183449848318761434096056690275614275110953955068366896397348381275283712731244005615666991527082439947895546301864004192400, leaf126_low4, leaf126_high4⟩, ⟨⟨3384, 6⟩, 82292674595230341144969296891474842443956159664258467216715628324705055288081192576007209938446233188012344791342515581055210476976172928, leaf126_low5, leaf126_high5⟩, ⟨⟨4803, 2⟩, 649933905995757520106807888584976686439437183789046980960642497715125848614671377336403458906513917951462845515428765947364009299093832800, leaf126_low6, leaf126_high6⟩, ⟨⟨7104, 0⟩, 559389347803935907814285974645585404285027399469967209099858268258516059491102599722702326631021406761441861887332963391246698251660624800, leaf126_low7, leaf126_high7⟩, ⟨⟨9247, 12⟩, 241189705535655308623730049506834762035042033120733175079442120166043287803831144501848171637498475771808410053797719996241291364462748000, leaf126_low8, leaf126_high8⟩, ⟨⟨9247, 9⟩, 748447778368782352340892520625700247334345228809889864533251135990160664648889224797789613860512949425112275262654635841211595998814232800, leaf126_low9, leaf126_high9⟩, ⟨⟨9278, 0⟩, 33716456367235315576380447921864692598462371733717339816145407910151803045623253811683526121979609843121863554259820895098603815805196000, leaf126_low10, leaf126_high10⟩] }

def tree126 : ProofTree 41 := .leaf leaf126_data

theorem checked126 : CheckTree leSystem122 graph tree126 := by decide +kernel

def tree122 : ProofTree 40 := .split normal122 beta122 tree123 tree126

theorem checked122 : CheckTree geSystem121 graph tree122 := ⟨checked123, checked126⟩

def leaf127_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf127_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf127_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf127_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 4, row := tab [29, 32, 33, 39], coeff := tab [1, 1, 1, 2] }

def leaf127_low2 : Dual 40 := { den := 4, massCoeff := 2, terms := 9, row := tab [1, 2, 8, 27, 29, 32, 33, 34, 39], coeff := tab [5, 1, 1, 1, 4, 3, 1, 1, 4] }

def leaf127_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf127_low3 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf127_high3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf127_low4 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [29, 32, 36], coeff := tab [1, 1, 1] }

def leaf127_high4 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf127_low5 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf127_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf127_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [3], coeff := tab [1] }

def leaf127_high6 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf127_low7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf127_high7 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [29, 32, 34], coeff := tab [1, 1, 1] }

def leaf127_low8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf127_high8 : Dual 40 := { den := 4, massCoeff := 6, terms := 10, row := tab [1, 2, 3, 8, 27, 29, 32, 33, 34, 39], coeff := tab [1, 1, 4, 1, 1, 4, 3, 1, 1, 4] }

def leaf127_low9 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [29, 32, 36], coeff := tab [1, 1, 1] }

def leaf127_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf127_low10 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [32, 33, 39], coeff := tab [1, 1, 1] }

def leaf127_high10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf127_low11 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [29, 32, 39], coeff := tab [1, 1, 1] }

def leaf127_high11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf127_low12 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf127_high12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf127_low13 : Dual 40 := { den := 4, massCoeff := 2, terms := 7, row := tab [1, 2, 8, 27, 32, 33, 34], coeff := tab [1, 1, 5, 1, 3, 1, 1] }

def leaf127_high13 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf127_data : Leaf 40 := {
  den := 52630310459417091478
  productCount := 82
  products := tab [⟨1, 14, 3877689013801326574⟩, ⟨1, 16, 3877689013801326574⟩, ⟨1, 25, 3877689013801326574⟩, ⟨4, 25, 2418797667715651416⟩, ⟨4, 46, 13690183516868147858⟩, ⟨5, 14, 1844383265170597250⟩, ⟨5, 19, 97852590555741792⟩, ⟨5, 22, 1786328869633209638⟩, ⟨6, 43, 1623576235096630042⟩, ⟨10, 27, 4261623181607670156⟩, ⟨10, 43, 15299505004449225152⟩, ⟨11, 28, 4483579029246712440⟩, ⟨11, 38, 3404626529513302660⟩, ⟨12, 21, 3549457898844598530⟩, ⟨13, 14, 1991983109454806472⟩, ⟨13, 17, 1309827931351476328⟩, ⟨13, 22, 1309827931351476328⟩, ⟨13, 43, 20003812968209154986⟩, ⟨13, 46, 7874526922223440826⟩, ⟨13, 48, 9184354853574917154⟩, ⟨13, 53, 20503025519815435310⟩, ⟨14, 14, 944358211068481746⟩, ⟨14, 17, 10639678347595350584⟩, ⟨14, 23, 3994551965858355936⟩, ⟨14, 36, 4676707143961686080⟩, ⟨14, 53, 3135990471203585718⟩, ⟨15, 15, 3666920928703666294⟩, ⟨15, 21, 6270349093024682824⟩, ⟨15, 27, 13506956920407145338⟩, ⟨15, 33, 7624671719318962440⟩, ⟨15, 45, 2090918950023356190⟩, ⟨15, 46, 2736724872694463380⟩, ⟨15, 47, 11417008112412045896⟩, ⟨16, 22, 5385605564595745704⟩, ⟨16, 25, 7624671719318962440⟩, ⟨16, 43, 3042111451191633462⟩, ⟨16, 48, 2279585629262377766⟩, ⟨17, 17, 10848975397614364606⟩, ⟨17, 22, 3593931207049137964⟩, ⟨18, 22, 10112771777458101804⟩, ⟨20, 25, 3331401906143217640⟩, ⟨20, 27, 1309827931351476328⟩, ⟨20, 43, 3921854331782828186⟩, ⟨20, 53, 5569911014330423576⟩, ⟨21, 47, 1824099948372118160⟩, ⟨22, 27, 6419487042238408174⟩, ⟨22, 45, 12844847072294751454⟩, ⟨22, 48, 8109165413169307190⟩, ⟨22, 53, 7571761774468062460⟩, ⟨24, 43, 2066226178739749944⟩, ⟨25, 27, 135524386845758658⟩, ⟨25, 33, 2656678604379360490⟩, ⟨25, 41, 5060551638098783576⟩, ⟨25, 43, 2066226178739749944⟩, ⟨25, 46, 7507414765254465818⟩, ⟨25, 48, 383844494137097496⟩, ⟨25, 52, 5666529247616⟩, ⟨26, 53, 5728353772371218838⟩, ⟨27, 27, 7851414249154766042⟩, ⟨27, 33, 3259420285204481920⟩, ⟨27, 43, 5045749154837691558⟩, ⟨27, 45, 12844847072294751454⟩, ⟨27, 50, 2295434936778118030⟩, ⟨27, 53, 3468724500274016104⟩, ⟨28, 33, 8361268043048039014⟩, ⟨28, 43, 328231114956728044⟩, ⟨28, 53, 6537168094675920854⟩, ⟨32, 47, 501101448201594118⟩, ⟨33, 46, 2069399111319406640⟩, ⟨33, 48, 149762447022809102⟩, ⟨35, 48, 794595764045672644⟩, ⟨36, 53, 1642921693103361428⟩, ⟨39, 48, 5571828619892388276⟩, ⟨40, 48, 5133502934717013880⟩, ⟨42, 53, 3074848100571515044⟩, ⟨43, 53, 3071675167991858348⟩, ⟨44, 47, 1863235120375266822⟩, ⟨45, 46, 10185367991420157174⟩, ⟨46, 46, 681075930684484232⟩, ⟨46, 49, 726673508800522984⟩, ⟨46, 51, 5762588878985274594⟩, ⟨47, 52, 2266883293530⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨2544, 3⟩, 7059049150205525460, leaf127_low0, leaf127_high0⟩, ⟨⟨2544, 9⟩, 5555417267179623981, leaf127_low1, leaf127_high1⟩, ⟨⟨6456, 6⟩, 2639826939913543275, leaf127_low2, leaf127_high2⟩, ⟨⟨11576, 2⟩, 6949404657219848071, leaf127_low3, leaf127_high3⟩, ⟨⟨13959, 6⟩, 3236338009315782910, leaf127_low4, leaf127_high4⟩, ⟨⟨7104, 0⟩, 2457276905649691304, leaf127_low5, leaf127_high5⟩, ⟨⟨2528, 9⟩, 3684870961573672879, leaf127_low6, leaf127_high6⟩, ⟨⟨13343, 11⟩, 252173770525257143, leaf127_low7, leaf127_high7⟩, ⟨⟨9247, 9⟩, 7944978715044417849, leaf127_low8, leaf127_high8⟩, ⟨⟨13831, 3⟩, 1359478803862945908, leaf127_low9, leaf127_high9⟩, ⟨⟨13359, 4⟩, 1076165531664423102, leaf127_low10, leaf127_high10⟩, ⟨⟨12935, 6⟩, 5383763568951844359, leaf127_low11, leaf127_high11⟩, ⟨⟨4803, 2⟩, 4315602574852336303, leaf127_low12, leaf127_high12⟩, ⟨⟨4833, 8⟩, 715963603458178934, leaf127_low13, leaf127_high13⟩] }

def tree127 : ProofTree 40 := .leaf leaf127_data

theorem checked127 : CheckTree leSystem121 graph tree127 := by decide +kernel

def tree121 : ProofTree 39 := .split normal121 beta121 tree122 tree127

theorem checked121 : CheckTree leSystem117 graph tree121 := ⟨checked122, checked127⟩

def tree117 : ProofTree 38 := .split normal117 beta117 tree118 tree121

theorem checked117 : CheckTree geSystem116 graph tree117 := ⟨checked118, checked121⟩

def leaf128_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [3], coeff := tab [1] }

def leaf128_high0 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf128_low1 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf128_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [32, 33, 37], coeff := tab [1, 1, 1] }

def leaf128_low2 : Dual 38 := { den := 1, massCoeff := 3, terms := 7, row := tab [1, 2, 3, 5, 21, 30, 37], coeff := tab [1, 1, 2, 1, 1, 1, 2] }

def leaf128_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [32, 33, 37], coeff := tab [1, 1, 1] }

def leaf128_low3 : Dual 38 := { den := 1, massCoeff := 3, terms := 9, row := tab [1, 2, 3, 5, 21, 29, 32, 36, 37], coeff := tab [1, 1, 2, 1, 2, 2, 1, 2, 2] }

def leaf128_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [32, 33, 37], coeff := tab [1, 1, 1] }

def leaf128_low4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf128_high4 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf128_low5 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf128_high5 : Dual 38 := { den := 1, massCoeff := 2, terms := 3, row := tab [2, 32, 37], coeff := tab [1, 1, 1] }

def leaf128_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 3, row := tab [29, 32, 34], coeff := tab [1, 1, 1] }

def leaf128_high6 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 29, 37], coeff := tab [1, 1, 1] }

def leaf128_low7 : Dual 38 := { den := 1, massCoeff := 3, terms := 8, row := tab [1, 2, 3, 5, 8, 27, 30, 37], coeff := tab [1, 1, 1, 1, 1, 1, 1, 1] }

def leaf128_high7 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 37], coeff := tab [1, 1, 1] }

def leaf128_low8 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf128_high8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf128_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf128_high9 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf128_low10 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf128_high10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf128_low11 : Dual 38 := { den := 3, massCoeff := 2, terms := 8, row := tab [3, 5, 9, 21, 29, 32, 35, 37], coeff := tab [2, 1, 2, 1, 2, 2, 1, 4] }

def leaf128_high11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf128_low12 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [29, 32, 37], coeff := tab [1, 1, 1] }

def leaf128_high12 : Dual 38 := { den := 1, massCoeff := 4, terms := 9, row := tab [1, 2, 3, 5, 8, 27, 29, 32, 37], coeff := tab [1, 1, 1, 1, 1, 1, 1, 1, 2] }

def leaf128_data : Leaf 38 := {
  den := 4430516812144823129989337165416506972363732940625616948848520814183325776497
  productCount := 72
  products := tab [⟨3, 41, 594970159715478966737816765203637437568133589204497619183271788915916692800⟩, ⟨3, 43, 102795961638495341042034883632822723090297673714290467847086131168992432000⟩, ⟨4, 46, 652683772410810993098103634431722603111905004963968116575169345691962185600⟩, ⟨4, 49, 489512829308108244823577725823791952333928753722976087431377009268971639200⟩, ⟨4, 51, 89839501585660442667366452728835141876888756675168051355366950708951870400⟩, ⟨5, 23, 14686760044041378559928298843893898448149711835643930931080924596851625920⟩, ⟨6, 47, 859975355731972448928807310273705380467210194667782835313374859993371822400⟩, ⟨6, 51, 1747241781765298275627150669973105101765792008991630092927655536545634745600⟩, ⟨7, 34, 628472171502313920569970011393387294257593554254642456894896506767690048800⟩, ⟨7, 35, 678080028146640214619430624098326595450889635507313179476926907781143593600⟩, ⟨9, 15, 485959812114585793112835621411922964210072339890404202375361437360625366400⟩, ⟨9, 36, 146867600440413785599282988438938984481497118356439309310809245968516259200⟩, ⟨9, 43, 44053326173769949420997051693213942551623307044888400780491315019438944225⟩, ⟨9, 46, 643318413966164340751068056472330589642753055258687757429396981236251249000⟩, ⟨10, 22, 102795961638495341042034883632822723090297673714290467847086131168992432000⟩, ⟨10, 26, 44053326173769949420997051693213942551623307044888400780491315019438944225⟩, ⟨13, 42, 44053326173769949420997051693213942551623307044888400780491315019438944225⟩, ⟨13, 43, 29373520088082757119856597687787796896299423671287861862161849193703251840⟩, ⟨14, 47, 506022252786451050637123494431115917344244513118950158348790739599646756000⟩, ⟨15, 15, 559546299676538511663796920412120540945551995781037409972617282518422366400⟩, ⟨15, 20, 676882852955703349833732476810017403015418432054793205643104649822490444600⟩, ⟨15, 27, 1369061700722678942879215101846901582630542598346960197834379385025026801600⟩, ⟨15, 32, 662186559047854348681718394458770351962415230350283757978910614142074977600⟩, ⟨15, 46, 1091094748047999429582732947693759395905450606894293525514258241504909970400⟩, ⟨16, 41, 99034838806780982093320430831668856398405605887802898964680979781515179488⟩, ⟨17, 34, 2488001837891233934523989644490874778651267750255456107228708983131316228800⟩, ⟨17, 36, 88106652347539898841994103386427885103246614089776801560982630038877888450⟩, ⟨17, 42, 285039543418854354055857846560048015103250584483849344830255893224677476480⟩, ⟨17, 46, 1653295417580307513564477587074735020466804111449341158703144646023649789150⟩, ⟨19, 23, 73433800220206892799641494219469492240748559178219654655404622984258129600⟩, ⟨19, 37, 1351836715164881469260415274290282690319764141305212534952088169266461395200⟩, ⟨19, 41, 358020682555082763548420483601992675975097352491791447612881798253218086400⟩, ⟨20, 36, 14686760044041378559928298843893898448149711835643930931080924596851625920⟩, ⟨20, 41, 14686760044041378559928298843893898448149711835643930931080924596851625920⟩, ⟨20, 50, 205591923276990682084069767265645446180595347428580935694172262337984864000⟩, ⟨21, 35, 1317177443589476788865641576495169000462435867782300292062257696951873297600⟩, ⟨21, 46, 572255056677347222462863820409239554737188906505547581250055265825527193600⟩, ⟨22, 34, 102795961638495341042034883632822723090297673714290467847086131168992432000⟩, ⟨22, 35, 189878826283677822810501577910342544222506988732253678466117668002153163680⟩, ⟨22, 51, 756725533582334022954616022158757246947364858675831923363591073580665500800⟩, ⟨23, 44, 496394478969035110914856410479100631217144803318990943147208396282106096800⟩, ⟨24, 35, 446937003387019436732320965549198093857070543653404126214107376437816657200⟩, ⟨24, 51, 1223991915213850556897785787567318346025758409856421247699876536926979537600⟩, ⟨25, 34, 88106652347539898841994103386427885103246614089776801560982630038877888450⟩, ⟨25, 35, 373518659572301813137821953952468039867015477186231836152544483099782488000⟩, ⟨25, 47, 9631534666563367823721094531684042098243108124099824270020461420399073520⟩, ⟨25, 51, 1018386437966960834820936582947255825648358968003161514048135044024186399200⟩, ⟨26, 36, 29373520088082757119856597687787796896299423671287861862161849193703251840⟩, ⟨27, 35, 489512829308108244823577725823791952333928753722976087431377009268971639200⟩, ⟨27, 41, 131166294472277443388833326845960310153705485637412080519357599606750540700⟩, ⟨27, 43, 102795961638495341042034883632822723090297673714290467847086131168992432000⟩, ⟨27, 44, 1234138602846126641654891763185715137856465392964492634319405044940179653600⟩, ⟨27, 47, 562833002990706250024613797714696140854988142496256831935397647823971918400⟩, ⟨28, 35, 1317177443589476788865641576495169000462435867782300292062257696951873297600⟩, ⟨28, 42, 572255056677347222462863820409239554737188906505547581250055265825527193600⟩, ⟨30, 36, 29373520088082757119856597687787796896299423671287861862161849193703251840⟩, ⟨31, 51, 176213304695079797683988206772855770206493228179553603121965260077755776900⟩, ⟨32, 44, 496394478969035110914856410479100631217144803318990943147208396282106096800⟩, ⟨34, 34, 206070044028797637158683883003472528613573476143531123916716848994584828800⟩, ⟨34, 51, 524459184493786212592021437219968511427301399973068169614895090064840010400⟩, ⟨35, 49, 210762934707591105616245003820859301785441293160969838783241271162983774800⟩, ⟨37, 37, 39357286327835081716220716233531238015663462131473901204905946413305858800⟩, ⟨41, 41, 66424377010781847060145479528855462746504193959309132896692837382062576000⟩, ⟨41, 51, 1319568326863274054251572252477311191962292051478168935762869872471979556800⟩, ⟨42, 42, 1043608816215633835294359817522493372825992609826127087752707793599620441600⟩, ⟨42, 51, 983342873478972695196185730238518724703488720931523365669166714684393696000⟩, ⟨43, 44, 205591923276990682084069767265645446180595347428580935694172262337984864000⟩, ⟨43, 46, 511212224609901830643658094373999157522134200432990672793393721544258517600⟩, ⟨43, 48, 73433800220206892799641494219469492240748559178219654655404622984258129600⟩, ⟨44, 46, 193012140248755014606054409228995061453901493496812320024964494206809156480⟩, ⟨50, 50, 146867600440413785599282988438938984481497118356439309310809245968516259200⟩, ⟨51, 51, 1095401028744690309664703731285566995367516402988130124484446296642296396800⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨2528, 12⟩, 1291431747787977111371088172992902152624458307202533436032180772270536668800, leaf128_low0, leaf128_high0⟩, ⟨⟨6592, 4⟩, 126009839209873412938330588298482917098743735411999976228936639743560120000, leaf128_low1, leaf128_high1⟩, ⟨⟨2512, 12⟩, 289668663176600322758428630824281051743517271127803932493862966191209006400, leaf128_low2, leaf128_high2⟩, ⟨⟨6352, 8⟩, 195022270787976093405819905077214125555848035831095764564522661266319840800, leaf128_low3, leaf128_high3⟩, ⟨⟨4801, 8⟩, 98793443063548781450861312692059299738411297739480187195064081121760651200, leaf128_low4, leaf128_high4⟩, ⟨⟨6592, 3⟩, 429041089692368203056666938229561875285374816437173990210002372363231456800, leaf128_low5, leaf128_high5⟩, ⟨⟨5088, 0⟩, 42875863999540153537855195012012832566372545842766959653639473419841036960, leaf128_low6, leaf128_high6⟩, ⟨⟨2544, 3⟩, 852020374349836384406096823956665262536890334054984454655656202573764196000, leaf128_low7, leaf128_high7⟩, ⟨⟨11576, 2⟩, 44053326173769949420997051693213942551623307044888400780491315019438944225, leaf128_low8, leaf128_high8⟩, ⟨⟨2360, 6⟩, 515499119575184026288468644431642756327351258717544053697321551494315192800, leaf128_low9, leaf128_high9⟩, ⟨⟨4803, 2⟩, 487355654128106411880287383303212530171101271079451108063035347872193120112, leaf128_low10, leaf128_high10⟩, ⟨⟨5767, 6⟩, 7347439380794608953419077088846864618891923278749451350264365262659326400, leaf128_low11, leaf128_high11⟩, ⟨⟨13319, 3⟩, 51397980819247670521017441816411361545148836857145233923543065584496216000, leaf128_low12, leaf128_high12⟩] }

def tree128 : ProofTree 38 := .leaf leaf128_data

theorem checked128 : CheckTree leSystem116 graph tree128 := by decide +kernel

def tree116 : ProofTree 37 := .split normal116 beta116 tree117 tree128

theorem checked116 : CheckTree leSystem108 graph tree116 := ⟨checked117, checked128⟩

def tree108 : ProofTree 36 := .split normal108 beta108 tree109 tree116

theorem checked108 : CheckTree geSystem107 graph tree108 := ⟨checked109, checked116⟩

def leaf129_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf129_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf129_low1 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf129_high1 : Dual 36 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 30, 34], coeff := tab [1, 1, 1] }

def leaf129_low2 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf129_high2 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf129_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 32, 34], coeff := tab [1, 1, 1] }

def leaf129_high3 : Dual 36 := { den := 1, massCoeff := 4, terms := 6, row := tab [1, 3, 8, 27, 32, 35], coeff := tab [2, 1, 2, 1, 1, 1] }

def leaf129_low4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf129_high4 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf129_low5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf129_high5 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf129_low6 : Dual 36 := { den := 1, massCoeff := 1, terms := 3, row := tab [1, 25, 35], coeff := tab [1, 1, 1] }

def leaf129_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf129_low7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf129_high7 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf129_low8 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf129_high8 : Dual 36 := { den := 1, massCoeff := 4, terms := 7, row := tab [1, 3, 8, 14, 27, 30, 35], coeff := tab [2, 1, 1, 1, 1, 1, 1] }

def leaf129_low9 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf129_high9 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf129_low10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf129_high10 : Dual 36 := { den := 1, massCoeff := 2, terms := 3, row := tab [1, 32, 35], coeff := tab [1, 1, 1] }

def leaf129_low11 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf129_high11 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf129_low12 : Dual 36 := { den := 1, massCoeff := 4, terms := 7, row := tab [1, 5, 8, 25, 27, 32, 35], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf129_high12 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf129_data : Leaf 36 := {
  den := 546538376
  productCount := 66
  products := tab [⟨0, 27, 37886250⟩, ⟨1, 15, 103705856⟩, ⟨1, 22, 7609848⟩, ⟨1, 27, 45026412⟩, ⟨1, 28, 54950756⟩, ⟨1, 49, 207922140⟩, ⟨2, 27, 16001212⟩, ⟨4, 15, 29890456⟩, ⟨4, 25, 38770874⟩, ⟨4, 47, 41595962⟩, ⟨5, 27, 139259948⟩, ⟨7, 49, 29413650⟩, ⟨9, 14, 13679896⟩, ⟨9, 19, 16377308⟩, ⟨9, 47, 21885038⟩, ⟨9, 48, 47430278⟩, ⟨10, 41, 173661412⟩, ⟨11, 49, 61849814⟩, ⟨12, 22, 208845904⟩, ⟨12, 23, 16377308⟩, ⟨12, 27, 29849110⟩, ⟨12, 39, 30733734⟩, ⟨12, 48, 9343224⟩, ⟨13, 22, 48200870⟩, ⟨13, 48, 79056164⟩, ⟨14, 15, 162002834⟩, ⟨14, 27, 117374910⟩, ⟨14, 46, 164318188⟩, ⟨15, 18, 162002834⟩, ⟨15, 22, 19782664⟩, ⟨15, 23, 104552862⟩, ⟨15, 36, 104552862⟩, ⟨15, 47, 85755734⟩, ⟨16, 17, 186371774⟩, ⟨16, 28, 92617808⟩, ⟨16, 49, 216181744⟩, ⟨17, 27, 117844596⟩, ⟨17, 35, 16058856⟩, ⟨17, 43, 38262346⟩, ⟨17, 44, 211104034⟩, ⟨17, 48, 16058856⟩, ⟨18, 49, 21885038⟩, ⟨20, 44, 23985092⟩, ⟨21, 46, 77169030⟩, ⟨21, 49, 118050920⟩, ⟨22, 22, 140746018⟩, ⟨22, 36, 48200870⟩, ⟨22, 43, 21885038⟩, ⟨23, 27, 16001212⟩, ⟨23, 46, 61110174⟩, ⟨24, 28, 24893552⟩, ⟨24, 46, 9343224⟩, ⟨25, 44, 72331120⟩, ⟨27, 37, 177410870⟩, ⟨27, 39, 46642140⟩, ⟨27, 41, 117374910⟩, ⟨27, 44, 39789398⟩, ⟨28, 41, 33535404⟩, ⟨28, 42, 30500362⟩, ⟨28, 46, 38026816⟩, ⟨28, 48, 8641852⟩, ⟨28, 49, 31118340⟩, ⟨34, 46, 86830706⟩, ⟨35, 49, 39964776⟩, ⟨38, 46, 7640794⟩, ⟨46, 47, 21885038⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨11576, 2⟩, 23202189, leaf129_low0, leaf129_high0⟩, ⟨⟨7104, 0⟩, 38743741, leaf129_low1, leaf129_high1⟩, ⟨⟨3384, 6⟩, 47302624, leaf129_low2, leaf129_high2⟩, ⟨⟨9278, 8⟩, 15470411, leaf129_low3, leaf129_high3⟩, ⟨⟨11326, 8⟩, 16325893, leaf129_low4, leaf129_high4⟩, ⟨⟨2360, 6⟩, 59168689, leaf129_low5, leaf129_high5⟩, ⟨⟨2416, 3⟩, 71832268, leaf129_low6, leaf129_high6⟩, ⟨⟨4801, 8⟩, 97499003, leaf129_low7, leaf129_high7⟩, ⟨⟨4803, 8⟩, 27475378, leaf129_low8, leaf129_high8⟩, ⟨⟨4803, 2⟩, 96380391, leaf129_low9, leaf129_high9⟩, ⟨⟨2512, 3⟩, 22895479, leaf129_low10, leaf129_high10⟩, ⟨⟨13959, 11⟩, 6839948, leaf129_low11, leaf129_high11⟩, ⟨⟨6512, 3⟩, 23402362, leaf129_low12, leaf129_high12⟩] }

def tree129 : ProofTree 36 := .leaf leaf129_data

theorem checked129 : CheckTree leSystem107 graph tree129 := by decide +kernel

def tree107 : ProofTree 35 := .split normal107 beta107 tree108 tree129

theorem checked107 : CheckTree geSystem106 graph tree107 := ⟨checked108, checked129⟩

def normal130 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1]

def beta130 : ℤ := 20

def geSystem130 : LinearSystem 36 := leSystem106.append normal130 beta130

def leSystem130 : LinearSystem 36 := leSystem106.append (fun i => -normal130 i) (-beta130)

def normal131 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 401799, 0, 0, 0, 0]

def beta131 : ℤ := 1048640

def geSystem131 : LinearSystem 37 := geSystem130.append normal131 beta131

def leSystem131 : LinearSystem 37 := geSystem130.append (fun i => -normal131 i) (-beta131)

def normal132 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta132 : ℤ := 20

def geSystem132 : LinearSystem 38 := geSystem131.append normal132 beta132

def leSystem132 : LinearSystem 38 := geSystem131.append (fun i => -normal132 i) (-beta132)

def leaf133_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf133_high0 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf133_low1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf133_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf133_low2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf133_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf133_low3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf133_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [32, 34, 35], coeff := tab [1, 1, 1] }

def leaf133_low4 : Dual 38 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 1, 2, 8, 27, 33, 34], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf133_high4 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf133_low5 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 34, 35], coeff := tab [1, 1, 1] }

def leaf133_high5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf133_low6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf133_high6 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [34, 35, 37], coeff := tab [1, 1, 1] }

def leaf133_low7 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf133_high7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf133_low8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf133_high8 : Dual 38 := { den := 3, massCoeff := 5, terms := 7, row := tab [0, 1, 2, 8, 27, 33, 34], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf133_low9 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf133_high9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf133_low10 : Dual 38 := { den := 3, massCoeff := 2, terms := 7, row := tab [1, 2, 8, 27, 33, 34, 35], coeff := tab [1, 1, 4, 1, 1, 3, 1] }

def leaf133_high10 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 32, 35], coeff := tab [1, 1, 1] }

def leaf133_low11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf133_high11 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf133_data : Leaf 38 := {
  den := 143907710528805631585642865327
  productCount := 73
  products := tab [⟨1, 16, 17023088778672424896934106630⟩, ⟨1, 25, 14381012337574494080194419282⟩, ⟨2, 17, 22207408102955342153890084886⟩, ⟨2, 47, 1559230131007544566703321608⟩, ⟨5, 45, 1881349835676912888837877272⟩, ⟨7, 14, 5709132796137838993065768706⟩, ⟨7, 47, 14355621629762267523764561492⟩, ⟨10, 25, 13693499666601395538673642756⟩, ⟨10, 41, 35044799577784232664975731612⟩, ⟨10, 45, 16262362173251406969032296554⟩, ⟨10, 48, 18423494049788312797249128846⟩, ⟨11, 20, 12810300436315817514242604824⟩, ⟨12, 22, 30351802207915468585667775460⟩, ⟨12, 36, 12700159518206896295831398736⟩, ⟨14, 14, 32654920456682375260295357518⟩, ⟨14, 20, 1559230131007544566703321608⟩, ⟨14, 22, 23875905814142116479688295968⟩, ⟨14, 27, 2495050949837920868222532784⟩, ⟨14, 42, 1874901998573562744245143042⟩, ⟨14, 45, 1881349835676912888837877272⟩, ⟨14, 47, 21806225954428537635314636158⟩, ⟨14, 48, 32654920456682375260295357518⟩, ⟨14, 50, 75176442940656310516226⟩, ⟨15, 15, 18667680340828298543412457174⟩, ⟨15, 22, 7990174523895484817927379780⟩, ⟨15, 27, 35565668780640122962357405284⟩, ⟨15, 33, 5498789189798303562554326266⟩, ⟨15, 43, 17021618816549645545278456822⟩, ⟨15, 47, 13067904689343731066202154964⟩, ⟨15, 51, 7685411590764815801276307486⟩, ⟨16, 17, 1906740543489139445267735062⟩, ⟨16, 19, 14439498502129270726429593176⟩, ⟨16, 25, 28421894012284497119817704160⟩, ⟨16, 28, 15350157781624475185693934682⟩, ⟨16, 46, 12018169598271888743257503284⟩, ⟨16, 47, 17687609813114853966200992890⟩, ⟨17, 17, 20997984563038542905820267888⟩, ⟨17, 19, 12716632764754800971311438076⟩, ⟨17, 27, 16262362173251406969032296554⟩, ⟨17, 45, 12047188293018470817575833698⟩, ⟨19, 20, 23766638233962886720593406494⟩, ⟨20, 25, 1559230131007544566703321608⟩, ⟨20, 46, 8518479978407234905128622602⟩, ⟨22, 22, 50007086475265075275101465036⟩, ⟨22, 25, 22961881742889966575440263184⟩, ⟨22, 38, 1559230131007544566703321608⟩, ⟨22, 45, 1881349835676912888837877272⟩, ⟨23, 46, 1265762745400425422076672908⟩, ⟨25, 25, 3482520151533432636865434512⟩, ⟨25, 35, 2374141448466929029471053710⟩, ⟨25, 37, 7116633889733612153107593100⟩, ⟨25, 43, 1108378703066503607394380802⟩, ⟨25, 47, 16403724414012608376560200876⟩, ⟨25, 48, 30629429382775920538067752888⟩, ⟨25, 50, 2758540223013256895598⟩, ⟨27, 27, 17687609813114853966200992890⟩, ⟨27, 38, 1559230131007544566703321608⟩, ⟨27, 44, 10162269857691960850339410084⟩, ⟨27, 45, 18143712008928319857870173826⟩, ⟨27, 46, 21380854864304195611465763184⟩, ⟨27, 49, 21380854864304195611465763184⟩, ⟨28, 41, 16262362173251406969032296554⟩, ⟨28, 49, 18143712008928319857870173826⟩, ⟨32, 46, 1265762745400425422076672908⟩, ⟨32, 48, 1398875617065042329214858012⟩, ⟨36, 46, 6500815047100440927564437334⟩, ⟨38, 49, 2178019445249296215052648864⟩, ⟨43, 47, 2421328903857381983172089892⟩, ⟨44, 48, 24120715915677407509111347292⟩, ⟨44, 50, 3481530857630413040388⟩, ⟨45, 47, 322119704669368322134555664⟩, ⟨47, 48, 31242633266441383388573338950⟩, ⟨47, 50, 6026219338170035224508⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13959, 3⟩, 5362562524295980326096705288, leaf133_low0, leaf133_high0⟩, ⟨⟨13959, 6⟩, 7536526006294496944844708988, leaf133_low1, leaf133_high1⟩, ⟨⟨13831, 3⟩, 2203821267965905183613131011, leaf133_low2, leaf133_high2⟩, ⟨⟨2544, 3⟩, 8295171013553366269297002933, leaf133_low3, leaf133_high3⟩, ⟨⟨3384, 6⟩, 18939338316772945906748996917, leaf133_low4, leaf133_high4⟩, ⟨⟨9246, 0⟩, 23201441930567355253775801758, leaf133_low5, leaf133_high5⟩, ⟨⟨9278, 0⟩, 2997712271883711160892244447, leaf133_low6, leaf133_high6⟩, ⟨⟨11576, 2⟩, 20856531931800293672903419901, leaf133_low7, leaf133_high7⟩, ⟨⟨12935, 6⟩, 9541380180811983810403406165, leaf133_low8, leaf133_high8⟩, ⟨⟨4803, 2⟩, 11125876940669628436416218956, leaf133_low9, leaf133_high9⟩, ⟨⟨6849, 8⟩, 15802347607088903619161974293, leaf133_low10, leaf133_high10⟩, ⟨⟨4801, 8⟩, 18045000537101061001489254670, leaf133_low11, leaf133_high11⟩] }

def tree133 : ProofTree 38 := .leaf leaf133_data

theorem checked133 : CheckTree geSystem132 graph tree133 := by decide +kernel

def leaf134_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf134_high0 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf134_low1 : Dual 38 := { den := 1205397, massCoeff := 0, terms := 9, row := tab [1, 2, 5, 8, 27, 29, 32, 33, 36], coeff := tab [401799, 401799, 401799, 401799, 401799, 803598, 803598, 401799, 2] }

def leaf134_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf134_low2 : Dual 38 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 1, 2, 8, 27, 33, 34], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf134_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf134_low3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf134_high3 : Dual 38 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 1, 2, 8, 27, 33, 34, 35], coeff := tab [3, 1, 1, 1, 1, 1, 3, 1] }

def leaf134_low4 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf134_high4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf134_low5 : Dual 38 := { den := 3, massCoeff := 2, terms := 7, row := tab [1, 2, 8, 27, 33, 34, 35], coeff := tab [1, 1, 4, 1, 1, 3, 1] }

def leaf134_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 32, 35], coeff := tab [1, 1, 1] }

def leaf134_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf134_high6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf134_low7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf134_high7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf134_low8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf134_high8 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf134_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf134_high9 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf134_low10 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 34, 35], coeff := tab [1, 1, 1] }

def leaf134_high10 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf134_low11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf134_high11 : Dual 38 := { den := 1205397, massCoeff := 1205397, terms := 9, row := tab [1, 2, 5, 8, 27, 29, 32, 33, 36], coeff := tab [401799, 401799, 401799, 401799, 401799, 803598, 803598, 401799, 2] }

def leaf134_low12 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf134_high12 : Dual 38 := { den := 3, massCoeff := 5, terms := 7, row := tab [0, 2, 8, 27, 29, 32, 33], coeff := tab [1, 1, 4, 4, 3, 2, 1] }

def leaf134_data : Leaf 38 := {
  den := 2601229627433634233699070745719
  productCount := 78
  products := tab [⟨1, 16, 225566603978287639918962522410⟩, ⟨1, 25, 141232013095736554796564506114⟩, ⟨2, 46, 166177530147716678247067968456⟩, ⟨4, 47, 51438975484492424862905380100⟩, ⟨5, 20, 19436804444481780435427442168⟩, ⟨7, 14, 39474468176601689698798463818⟩, ⟨7, 25, 163719041013024653519114343240⟩, ⟨7, 47, 147493556756130876167400277424⟩, ⟨10, 17, 117837622212990956306453880848⟩, ⟨10, 25, 655895137980815559986987771302⟩, ⟨10, 33, 403531695471306506264115386272⟩, ⟨10, 41, 505080942188463483503088772776⟩, ⟨10, 43, 406468396782122577605874151592⟩, ⟨10, 45, 277086537644082524699820383992⟩, ⟨11, 16, 203689416991357025302891613830⟩, ⟨12, 22, 79441726657582090818815084814⟩, ⟨12, 27, 447166931633253750736239407258⟩, ⟨12, 45, 74515349969224881733924499684⟩, ⟨12, 47, 136533621278232618548722148310⟩, ⟨13, 49, 419184135504927715997182188418⟩, ⟨14, 14, 639394917651483776551637378916⟩, ⟨14, 22, 1249326548322334065801712675708⟩, ⟨14, 27, 223456427642017488898372539122⟩, ⟨14, 42, 318414190151043050960889257340⟩, ⟨14, 47, 257017010389209198398678015576⟩, ⟨14, 48, 850888541402077043843778543542⟩, ⟨14, 50, 208141266653930602282786⟩, ⟨14, 51, 139998531937183770863857027018⟩, ⟨15, 15, 226077463300747402946188413856⟩, ⟨15, 43, 237293414115997474152932166214⟩, ⟨15, 47, 11519261142761366424387583834⟩, ⟨15, 48, 343728213039451675064190511442⟩, ⟨16, 19, 127070025877717652061760607418⟩, ⟨16, 22, 586351964841538965731246663710⟩, ⟨16, 25, 710770578789204021346722162986⟩, ⟨16, 28, 24192074908732802335949847218⟩, ⟨17, 17, 431274983476872582579111771496⟩, ⟨17, 36, 357888658327644740659687721158⟩, ⟨19, 19, 171950405213667417460041403442⟩, ⟨19, 20, 357888658327644740659687721158⟩, ⟨19, 25, 20011009713579707681326406876⟩, ⟨19, 48, 28719901273249469952316059550⟩, ⟨19, 50, 107146194829313982042596⟩, ⟨20, 44, 585361665652644394244250156874⟩, ⟨20, 47, 487645971639847917980466658244⟩, ⟨21, 27, 142029697121723758642403728066⟩, ⟨21, 43, 206306518047169131387663038036⟩, ⟨21, 48, 27327858757062082444908014364⟩, ⟨22, 22, 1045406028055576583136738965724⟩, ⟨22, 25, 1258235290556980647035144774872⟩, ⟨22, 33, 13663929378531041222454007182⟩, ⟨22, 45, 249758678887020442254912369628⟩, ⟨22, 48, 1151489538082364190383952965678⟩, ⟨25, 28, 135854524548345969903255877878⟩, ⟨25, 42, 194169617314620087140573377918⟩, ⟨25, 48, 1009702547133567114614956381956⟩, ⟨25, 50, 485293963987743220987230⟩, ⟨27, 39, 51438975484492424862905380100⟩, ⟨27, 45, 135056840522358766057416655926⟩, ⟨27, 48, 149713995162152009932398333450⟩, ⟨27, 51, 40314267342819433416655237902⟩, ⟨28, 33, 249758678887020442254912369628⟩, ⟨28, 41, 27327858757062082444908014364⟩, ⟨28, 49, 249758678887020442254912369628⟩, ⟨28, 51, 43452160839851310867249331592⟩, ⟨36, 47, 487645971639847917980466658244⟩, ⟨39, 46, 86755758534898218645105369516⟩, ⟨41, 43, 53978196721350474639109245084⟩, ⟨41, 46, 78072774481454871090894749442⟩, ⟨41, 49, 10430648381573355229331497176⟩, ⟨43, 47, 40314267342819433416655237902⟩, ⟨45, 46, 67456846656514535585503083944⟩, ⟨45, 47, 233634376804231213832571052400⟩, ⟨46, 50, 241487486672624877886312⟩, ⟨48, 48, 78693768191748675013747317910⟩, ⟨48, 51, 68962820046775694661165524846⟩, ⟨50, 51, 378147769158429238944634⟩, ⟨51, 51, 55541142930917995751067539428⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13959, 3⟩, 126757591852470816813027804849, leaf134_low0, leaf134_high0⟩, ⟨⟨6624, 9⟩, 232040610653512369870110266421, leaf134_low1, leaf134_high1⟩, ⟨⟨3384, 6⟩, 595622008410215354321886358842, leaf134_low2, leaf134_high2⟩, ⟨⟨12935, 6⟩, 65741879608031429287359814188, leaf134_low3, leaf134_high3⟩, ⟨⟨11576, 2⟩, 388536396916286228328434954788, leaf134_low4, leaf134_high4⟩, ⟨⟨6849, 8⟩, 125848047674132370789577454737, leaf134_low5, leaf134_high5⟩, ⟨⟨4803, 2⟩, 73950837559226361826674275011, leaf134_low6, leaf134_high6⟩, ⟨⟨9278, 0⟩, 92807167296099229341247705312, leaf134_low7, leaf134_high7⟩, ⟨⟨2544, 3⟩, 3027700754177124449695517238, leaf134_low8, leaf134_high8⟩, ⟨⟨4801, 8⟩, 396854966353655920778792028125, leaf134_low9, leaf134_high9⟩, ⟨⟨13831, 3⟩, 212609790984259166839860368510, leaf134_low10, leaf134_high10⟩, ⟨⟨9247, 9⟩, 183692360156065008287512929701, leaf134_low11, leaf134_high11⟩, ⟨⟨9247, 8⟩, 103740269215502852764891267997, leaf134_low12, leaf134_high12⟩] }

def tree134 : ProofTree 38 := .leaf leaf134_data

theorem checked134 : CheckTree leSystem132 graph tree134 := by decide +kernel

def tree132 : ProofTree 37 := .split normal132 beta132 tree133 tree134

theorem checked132 : CheckTree geSystem131 graph tree132 := ⟨checked133, checked134⟩

def leaf135_low0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf135_high0 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf135_low1 : Dual 37 := { den := 3, massCoeff := 2, terms := 6, row := tab [1, 2, 8, 27, 33, 34], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf135_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf135_low2 : Dual 37 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 1, 2, 8, 27, 33, 34], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf135_high2 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf135_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf135_high3 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf135_low4 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf135_high4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf135_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf135_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf135_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf135_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf135_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf135_high7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf135_low8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf135_high8 : Dual 37 := { den := 2, massCoeff := 4, terms := 7, row := tab [1, 2, 8, 27, 32, 33, 34], coeff := tab [1, 1, 3, 1, 1, 1, 1] }

def leaf135_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf135_high9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf135_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [32, 34, 35], coeff := tab [1, 1, 1] }

def leaf135_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf135_data : Leaf 37 := {
  den := 119800270216
  productCount := 72
  products := tab [⟨2, 17, 18279520992⟩, ⟨5, 17, 32261458264⟩, ⟨7, 25, 4462630704⟩, ⟨7, 46, 6511148044⟩, ⟨7, 47, 8465860200⟩, ⟨9, 49, 11418931596⟩, ⟨10, 17, 16708393576⟩, ⟨10, 41, 46883378488⟩, ⟨10, 50, 111724⟩, ⟨12, 22, 19696775916⟩, ⟨12, 27, 26611070484⟩, ⟨12, 36, 26611070484⟩, ⟨13, 22, 3167892084⟩, ⟨13, 27, 3167892084⟩, ⟨13, 49, 8896335888⟩, ⟨14, 14, 18032700916⟩, ⟨14, 20, 3167892084⟩, ⟨14, 22, 28014601404⟩, ⟨14, 42, 2080516728⟩, ⟨14, 46, 12396132696⟩, ⟨14, 47, 14827162776⟩, ⟨14, 48, 11477979903⟩, ⟨15, 15, 23734983112⟩, ⟨15, 22, 29682822272⟩, ⟨15, 27, 32564008668⟩, ⟨15, 45, 2561409320⟩, ⟨15, 47, 15051228356⟩, ⟨15, 48, 24536081580⟩, ⟨16, 17, 7390398092⟩, ⟨16, 25, 26101681172⟩, ⟨16, 28, 27549982328⟩, ⟨16, 47, 17048375636⟩, ⟨16, 49, 480892592⟩, ⟨17, 17, 17554786636⟩, ⟨17, 19, 8808606172⟩, ⟨17, 27, 3250093976⟩, ⟨17, 45, 11831870656⟩, ⟨17, 49, 2840776428⟩, ⟨19, 20, 21447413076⟩, ⟨19, 25, 9317995484⟩, ⟨19, 47, 509389312⟩, ⟨19, 48, 12078934843⟩, ⟨20, 25, 3167892084⟩, ⟨20, 47, 5049122884⟩, ⟨20, 48, 34703019636⟩, ⟨20, 49, 31075511944⟩, ⟨22, 22, 55979857904⟩, ⟨22, 25, 69097961044⟩, ⟨22, 41, 11915240104⟩, ⟨22, 45, 2561409320⟩, ⟨22, 47, 5733232872⟩, ⟨22, 48, 13486611631⟩, ⟨23, 46, 2100936112⟩, ⟨25, 25, 9317995484⟩, ⟨25, 37, 5008284116⟩, ⟨25, 48, 32815861923⟩, ⟨26, 46, 9317995484⟩, ⟨27, 27, 17048375636⟩, ⟨27, 41, 6870691888⟩, ⟨27, 45, 5122818640⟩, ⟨27, 48, 6314536895⟩, ⟨27, 49, 15797978452⟩, ⟨28, 41, 2561409320⟩, ⟨36, 47, 8217014968⟩, ⟨41, 46, 20842526668⟩, ⟨42, 47, 8955783284⟩, ⟨45, 46, 2561409320⟩, ⟨45, 47, 2561409320⟩, ⟨45, 48, 2561409320⟩, ⟨46, 48, 5713057599⟩, ⟨47, 48, 17468409165⟩, ⟨48, 48, 5524213830⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨4801, 8⟩, 25382367440, leaf135_low0, leaf135_high0⟩, ⟨⟨6849, 8⟩, 5709465798, leaf135_low1, leaf135_high1⟩, ⟨⟨3384, 6⟩, 22048368016, leaf135_low2, leaf135_high2⟩, ⟨⟨13959, 6⟩, 7041481096, leaf135_low3, leaf135_high3⟩, ⟨⟨11576, 2⟩, 14942066678, leaf135_low4, leaf135_high4⟩, ⟨⟨2360, 6⟩, 6572608952, leaf135_low5, leaf135_high5⟩, ⟨⟨13959, 3⟩, 6626421324, leaf135_low6, leaf135_high6⟩, ⟨⟨9278, 0⟩, 14717095720, leaf135_low7, leaf135_high7⟩, ⟨⟨9246, 8⟩, 2900009424, leaf135_low8, leaf135_high8⟩, ⟨⟨4803, 2⟩, 5082992450, leaf135_low9, leaf135_high9⟩, ⟨⟨13831, 3⟩, 8777393318, leaf135_low10, leaf135_high10⟩] }

def tree135 : ProofTree 37 := .leaf leaf135_data

theorem checked135 : CheckTree leSystem131 graph tree135 := by decide +kernel

def tree131 : ProofTree 36 := .split normal131 beta131 tree132 tree135

theorem checked131 : CheckTree geSystem130 graph tree131 := ⟨checked132, checked135⟩

def normal136 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta136 : ℤ := 20

def geSystem136 : LinearSystem 37 := leSystem130.append normal136 beta136

def leSystem136 : LinearSystem 37 := leSystem130.append (fun i => -normal136 i) (-beta136)

def leaf137_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf137_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf137_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf137_high1 : Dual 37 := { den := 3, massCoeff := 5, terms := 6, row := tab [1, 2, 8, 27, 33, 35], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf137_low2 : Dual 37 := { den := 3, massCoeff := 2, terms := 6, row := tab [1, 2, 8, 27, 33, 35], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf137_high2 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf137_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf137_high3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf137_low4 : Dual 37 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 1, 2, 8, 27, 33, 35], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf137_high4 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf137_low5 : Dual 37 := { den := 3, massCoeff := 2, terms := 6, row := tab [1, 2, 8, 27, 33, 35], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf137_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf137_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf137_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf137_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf137_high7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf137_low8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf137_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf137_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf137_high9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf137_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf137_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf137_low11 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf137_high11 : Dual 37 := { den := 3, massCoeff := 5, terms := 7, row := tab [0, 1, 2, 8, 27, 33, 35], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf137_low12 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf137_high12 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf137_data : Leaf 37 := {
  den := 1655712
  productCount := 63
  products := tab [⟨1, 25, 62352⟩, ⟨4, 45, 62328⟩, ⟨5, 22, 94872⟩, ⟨5, 38, 306724⟩, ⟨7, 22, 4230⟩, ⟨7, 47, 135124⟩, ⟨10, 27, 328062⟩, ⟨10, 33, 157162⟩, ⟨10, 45, 94872⟩, ⟨10, 50, 98662⟩, ⟨11, 16, 6350⟩, ⟨11, 23, 97040⟩, ⟨11, 27, 75814⟩, ⟨12, 22, 477164⟩, ⟨12, 27, 202686⟩, ⟨12, 36, 200982⟩, ⟨14, 14, 269436⟩, ⟨14, 19, 146114⟩, ⟨14, 22, 260036⟩, ⟨14, 45, 32520⟩, ⟨14, 47, 411498⟩, ⟨14, 48, 341188⟩, ⟨15, 15, 247756⟩, ⟨15, 27, 427504⟩, ⟨15, 47, 116438⟩, ⟨15, 49, 177308⟩, ⟨16, 17, 67562⟩, ⟨16, 19, 286828⟩, ⟨16, 25, 326762⟩, ⟨16, 28, 548398⟩, ⟨16, 47, 413878⟩, ⟨16, 49, 130744⟩, ⟨17, 17, 202686⟩, ⟨17, 19, 51664⟩, ⟨17, 25, 117228⟩, ⟨17, 36, 119226⟩, ⟨17, 45, 580918⟩, ⟨19, 20, 119226⟩, ⟨19, 25, 11722⟩, ⟨19, 27, 85466⟩, ⟨19, 47, 77286⟩, ⟨19, 49, 293804⟩, ⟨20, 48, 67562⟩, ⟨21, 27, 127392⟩, ⟨21, 48, 32520⟩, ⟨22, 22, 490068⟩, ⟨22, 25, 128114⟩, ⟨22, 41, 98756⟩, ⟨22, 45, 32520⟩, ⟨25, 25, 11722⟩, ⟨25, 42, 184790⟩, ⟨25, 48, 68154⟩, ⟨25, 49, 188298⟩, ⟨27, 27, 340644⟩, ⟨27, 40, 89350⟩, ⟨28, 41, 94872⟩, ⟨36, 49, 67562⟩, ⟨45, 47, 32520⟩, ⟨45, 49, 94872⟩, ⟨47, 47, 73234⟩, ⟨47, 48, 487630⟩, ⟨48, 48, 35863⟩, ⟨49, 49, 183579⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨11576, 2⟩, 108133, leaf137_low0, leaf137_high0⟩, ⟨⟨9278, 8⟩, 135448, leaf137_low1, leaf137_high1⟩, ⟨⟨6849, 8⟩, 14739, leaf137_low2, leaf137_high2⟩, ⟨⟨9278, 0⟩, 3175, leaf137_low3, leaf137_high3⟩, ⟨⟨3384, 6⟩, 205099, leaf137_low4, leaf137_high4⟩, ⟨⟨6881, 8⟩, 33781, leaf137_low5, leaf137_high5⟩, ⟨⟨4801, 8⟩, 226685, leaf137_low6, leaf137_high6⟩, ⟨⟨9246, 0⟩, 246696, leaf137_low7, leaf137_high7⟩, ⟨⟨2360, 6⟩, 123854, leaf137_low8, leaf137_high8⟩, ⟨⟨4803, 2⟩, 265479, leaf137_low9, leaf137_high9⟩, ⟨⟨2544, 3⟩, 101343, leaf137_low10, leaf137_high10⟩, ⟨⟨12935, 6⟩, 63368, leaf137_low11, leaf137_high11⟩, ⟨⟨13959, 3⟩, 127912, leaf137_low12, leaf137_high12⟩] }

def tree137 : ProofTree 37 := .leaf leaf137_data

theorem checked137 : CheckTree geSystem136 graph tree137 := by decide +kernel

def leaf138_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf138_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf138_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf138_high1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf138_low2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf138_high2 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf138_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf138_high3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf138_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf138_high4 : Dual 37 := { den := 3, massCoeff := 5, terms := 7, row := tab [1, 2, 5, 8, 27, 33, 35], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf138_low5 : Dual 37 := { den := 3, massCoeff := 2, terms := 7, row := tab [1, 2, 5, 8, 27, 33, 35], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf138_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf138_low6 : Dual 37 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 1, 2, 8, 27, 33, 34], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf138_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf138_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf138_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf138_low8 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf138_high8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf138_low9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf138_high9 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf138_low10 : Dual 37 := { den := 3, massCoeff := 2, terms := 6, row := tab [1, 2, 8, 27, 33, 35], coeff := tab [1, 1, 4, 1, 1, 2] }

def leaf138_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf138_low11 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf138_high11 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [0], coeff := tab [1] }

def leaf138_low12 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf138_high12 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf138_data : Leaf 37 := {
  den := 392206019
  productCount := 76
  products := tab [⟨1, 16, 82739668⟩, ⟨2, 17, 50022198⟩, ⟨2, 47, 8060628⟩, ⟨2, 49, 27907928⟩, ⟨4, 43, 8060628⟩, ⟨5, 27, 2721294⟩, ⟨5, 44, 42444626⟩, ⟨7, 14, 1135926⟩, ⟨7, 25, 89596194⟩, ⟨10, 25, 37788284⟩, ⟨10, 27, 34111326⟩, ⟨10, 33, 34966430⟩, ⟨10, 41, 111146190⟩, ⟨10, 43, 166566168⟩, ⟨10, 45, 9024416⟩, ⟨10, 47, 57605388⟩, ⟨10, 49, 16751520⟩, ⟨11, 16, 27224846⟩, ⟨11, 22, 76711868⟩, ⟨12, 22, 70170552⟩, ⟨12, 27, 5287508⟩, ⟨12, 45, 20427080⟩, ⟨13, 27, 27907928⟩, ⟨14, 14, 90490116⟩, ⟨14, 20, 27907928⟩, ⟨14, 22, 13449890⟩, ⟨14, 27, 63839198⟩, ⟨14, 47, 114747030⟩, ⟨14, 48, 90818474⟩, ⟨15, 15, 11225526⟩, ⟨15, 45, 32940444⟩, ⟨16, 17, 2643754⟩, ⟨16, 19, 21949242⟩, ⟨16, 22, 55616164⟩, ⟨16, 25, 29958044⟩, ⟨16, 28, 22371880⟩, ⟨16, 46, 16425252⟩, ⟨16, 47, 57385352⟩, ⟨17, 17, 34331362⟩, ⟨17, 19, 46242518⟩, ⟨17, 25, 85816514⟩, ⟨17, 45, 46064934⟩, ⟨19, 20, 77930126⟩, ⟨19, 25, 5185926⟩, ⟨19, 26, 22206528⟩, ⟨19, 49, 37738628⟩, ⟨20, 22, 27907928⟩, ⟨20, 25, 27907928⟩, ⟨20, 47, 2643754⟩, ⟨21, 49, 14056932⟩, ⟨22, 22, 77938646⟩, ⟨22, 25, 37916426⟩, ⟨22, 45, 74905304⟩, ⟨22, 50, 8060628⟩, ⟨25, 25, 5185926⟩, ⟨25, 28, 9024416⟩, ⟨25, 48, 60731462⟩, ⟨25, 49, 74612162⟩, ⟨25, 50, 22206528⟩, ⟨27, 27, 22139530⟩, ⟨27, 33, 2721294⟩, ⟨27, 45, 74905304⟩, ⟨27, 50, 10781922⟩, ⟨28, 33, 41964860⟩, ⟨28, 50, 33904232⟩, ⟨29, 43, 2028424⟩, ⟨36, 47, 22491054⟩, ⟨38, 50, 10089052⟩, ⟨41, 47, 5442588⟩, ⟨43, 43, 12117476⟩, ⟨43, 45, 8060628⟩, ⟨43, 48, 10089052⟩, ⟨45, 46, 8060628⟩, ⟨47, 47, 35245822⟩, ⟨47, 48, 121248258⟩, ⟨49, 49, 38066986⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨11576, 2⟩, 52351064, leaf138_low0, leaf138_high0⟩, ⟨⟨9278, 0⟩, 19042711, leaf138_low1, leaf138_high1⟩, ⟨⟨13959, 6⟩, 22229479, leaf138_low2, leaf138_high2⟩, ⟨⟨9247, 5⟩, 6058738, leaf138_low3, leaf138_high3⟩, ⟨⟨9247, 9⟩, 68937291, leaf138_low4, leaf138_high4⟩, ⟨⟨6624, 9⟩, 14217941, leaf138_low5, leaf138_high5⟩, ⟨⟨3384, 6⟩, 72367743, leaf138_low6, leaf138_high6⟩, ⟨⟨13959, 3⟩, 3540791, leaf138_low7, leaf138_high7⟩, ⟨⟨4803, 2⟩, 51733565, leaf138_low8, leaf138_high8⟩, ⟨⟨4801, 8⟩, 48413225, leaf138_low9, leaf138_high9⟩, ⟨⟨6881, 8⟩, 1625863, leaf138_low10, leaf138_high10⟩, ⟨⟨14983, 6⟩, 14521927, leaf138_low11, leaf138_high11⟩, ⟨⟨2544, 3⟩, 17165681, leaf138_low12, leaf138_high12⟩] }

def tree138 : ProofTree 37 := .leaf leaf138_data

theorem checked138 : CheckTree leSystem136 graph tree138 := by decide +kernel

def tree136 : ProofTree 36 := .split normal136 beta136 tree137 tree138

theorem checked136 : CheckTree leSystem130 graph tree136 := ⟨checked137, checked138⟩

def tree130 : ProofTree 35 := .split normal130 beta130 tree131 tree136

theorem checked130 : CheckTree leSystem106 graph tree130 := ⟨checked131, checked136⟩

def tree106 : ProofTree 34 := .split normal106 beta106 tree107 tree130

theorem checked106 : CheckTree geSystem105 graph tree106 := ⟨checked107, checked130⟩

def normal139 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta139 : ℤ := 20

def geSystem139 : LinearSystem 35 := leSystem105.append normal139 beta139

def leSystem139 : LinearSystem 35 := leSystem105.append (fun i => -normal139 i) (-beta139)

def normal140 : IVec := tab [0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0]

def beta140 : ℤ := 20

def geSystem140 : LinearSystem 36 := geSystem139.append normal140 beta140

def leSystem140 : LinearSystem 36 := geSystem139.append (fun i => -normal140 i) (-beta140)

def leaf141_low0 : Dual 36 := { den := 1, massCoeff := 2, terms := 6, row := tab [1, 2, 3, 8, 13, 33], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf141_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf141_low1 : Dual 36 := { den := 1, massCoeff := 2, terms := 7, row := tab [1, 2, 5, 8, 27, 33, 35], coeff := tab [1, 1, 2, 1, 1, 1, 1] }

def leaf141_high1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf141_low2 : Dual 36 := { den := 1, massCoeff := 1, terms := 8, row := tab [1, 2, 5, 8, 27, 29, 33, 35], coeff := tab [1, 1, 2, 1, 1, 1, 1, 2] }

def leaf141_high2 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf141_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf141_high3 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf141_low4 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf141_high4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf141_low5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf141_high5 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [33, 34, 35], coeff := tab [1, 1, 1] }

def leaf141_low6 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf141_high6 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [33, 34, 35], coeff := tab [1, 1, 1] }

def leaf141_low7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf141_high7 : Dual 36 := { den := 2, massCoeff := 4, terms := 7, row := tab [1, 2, 3, 5, 8, 27, 33], coeff := tab [1, 1, 1, 1, 1, 1, 1] }

def leaf141_low8 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf141_high8 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf141_data : Leaf 36 := {
  den := 116020087169505554068262142989665571972879001528030700195650
  productCount := 64
  products := tab [⟨4, 15, 8521258123818075498970239738974683475284797137758286393400⟩, ⟨4, 36, 19664441824195558843777476320710808019887993394826814754000⟩, ⟨4, 46, 11653432880158431622043609305567468504548098892178017842400⟩, ⟨5, 15, 19256465852739219448678358554720957231093636685390573784000⟩, ⟨5, 29, 8725373951605455957003965991422327976862169572134671270400⟩, ⟨5, 34, 33677006325430212939335016913673694204529655802180754730550⟩, ⟨5, 38, 12513174132527372889385939644079537208048097995849482016760⟩, ⟨5, 39, 1762332254624108311568918131020664820010215104245238588080⟩, ⟨5, 42, 698916908209360223965585001760203417574332295358302452100⟩, ⟨7, 16, 32774069706992598072962460534518013366479988991378024590000⟩, ⟨7, 20, 9832220912097779421888738160355404009943996697413407377000⟩, ⟨7, 22, 57682362684306972608413930540751703525004780624825323278400⟩, ⟨7, 28, 2621925576559407845836996842761441069318399119310241967200⟩, ⟨7, 41, 35891143099269160278175149227081525141335136145809805058200⟩, ⟨7, 47, 26408051377498437113935901048169239378596076566580260719800⟩, ⟨7, 49, 977012267475821449922417770881631724777592934985079638304⟩, ⟨9, 41, 2461034688906898728024272036501079912792042809716204391940⟩, ⟨9, 43, 4384484557894765591039919865693369113736654341230281080325⟩, ⟨9, 47, 2461034688906898728024272036501079912792042809716204391940⟩, ⟨10, 16, 17042516247636150997940479477949366950569594275516572786800⟩, ⟨10, 17, 17042516247636150997940479477949366950569594275516572786800⟩, ⟨10, 22, 17042516247636150997940479477949366950569594275516572786800⟩, ⟨10, 34, 18353479035915854920858977899330087485228793835171693770400⟩, ⟨10, 41, 19664441824195558843777476320710808019887993394826814754000⟩, ⟨10, 43, 17042516247636150997940479477949366950569594275516572786800⟩, ⟨10, 49, 61414289088787039943476530238502569047022645718598044928720⟩, ⟨14, 49, 33228410601125636255634575510881006764773429994002182042800⟩, ⟨15, 15, 22941848794894818651073722374162609356535992293964617213000⟩, ⟨15, 20, 9832220912097779421888738160355404009943996697413407377000⟩, ⟨15, 34, 1310962788279703922918498421380720534659199559655120983600⟩, ⟨15, 35, 32774069706992598072962460534518013366479988991378024590000⟩, ⟨16, 34, 13109627882797039229184984213807205346591995596551209836000⟩, ⟨16, 47, 15731553459356447075021981056568646415910394715861451803200⟩, ⟨17, 34, 22286367400754966689614473163472249089206392514137056721200⟩, ⟨17, 35, 2621925576559407845836996842761441069318399119310241967200⟩, ⟨18, 49, 5537635014287433858335007592526128591398027476377888811400⟩, ⟨19, 20, 30807625524573042188584712902446932564491189651895343114600⟩, ⟨19, 23, 8521258123818075498970239738974683475284797137758286393400⟩, ⟨19, 35, 26874737159733930419829217638304770960513590972929980163800⟩, ⟨19, 47, 13604477472839378061749081444012180884378373295946719930600⟩, ⟨19, 48, 6059814934289643378191274531039500360426854983041299171200⟩, ⟨19, 49, 4560542718661705863926380121548497142977168279460621346250⟩, ⟨20, 35, 9832220912097779421888738160355404009943996697413407377000⟩, ⟨20, 47, 9832220912097779421888738160355404009943996697413407377000⟩, ⟨20, 49, 29496662736293338265666214481066212029831990092240222131000⟩, ⟨22, 34, 35395995283552005918799457377279454435798388110688266557200⟩, ⟨22, 47, 32934768371362368231255695824880811367502729582561555549280⟩, ⟨22, 49, 38942434617759100618103325715466777551732970571633554713704⟩, ⟨25, 47, 17042516247636150997940479477949366950569594275516572786800⟩, ⟨26, 49, 10459852837678321610892205798363583167469955450326014521480⟩, ⟨27, 37, 1966444182419555884377747632071080801988799339482681475400⟩, ⟨27, 43, 2461034688906898728024272036501079912792042809716204391940⟩, ⟨27, 44, 13765109276936891190644233424497565613921595376378770327800⟩, ⟨34, 34, 5243851153118815691673993685522882138636798238620483934400⟩, ⟨34, 47, 37857242791093365637720307092095693556469434037216103273975⟩, ⟨34, 49, 47742051799499293241292124053671262799268157034823104867200⟩, ⟨37, 41, 2782772486929519120512421464572913238238762164913683932900⟩, ⟨40, 49, 6007518796776895646772148105744661090865458176283661206400⟩, ⟨41, 41, 35395995283552005918799457377279454435798388110688266557200⟩, ⟨42, 47, 6366170359882347213590222177287227993896549709344268919800⟩, ⟨42, 49, 8681784179525794346674545668123343132590005247103811411800⟩, ⟨43, 43, 961493426210666827444368317338622381082921224001200610900⟩, ⟨46, 48, 2461034688906898728024272036501079912792042809716204391940⟩, ⟨47, 47, 9365486570005427001138839023586725795496052757801252858140⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨2512, 12⟩, 12548284773985783028148073985503226607017178763826543670150, leaf141_low0, leaf141_high0⟩, ⟨⟨4592, 11⟩, 19897924642688645954059794641141411281337850836190193821000, leaf141_low1, leaf141_high1⟩, ⟨⟨5056, 0⟩, 14748331368146669132833107240533106014915995046120111065500, leaf141_low2, leaf141_high2⟩, ⟨⟨4801, 8⟩, 17697997641776002959399728688639727217899194055344133278600, leaf141_low3, leaf141_high3⟩, ⟨⟨11576, 2⟩, 14748331368146669132833107240533106014915995046120111065500, leaf141_low4, leaf141_high4⟩, ⟨⟨2360, 6⟩, 23597330189034670612532971584852969623865592073792177704800, leaf141_low5, leaf141_high5⟩, ⟨⟨3384, 6⟩, 2949666273629333826566621448106621202983199009224022213100, leaf141_low6, leaf141_high6⟩, ⟨⟨13831, 3⟩, 8521258123818075498970239738974683475284797137758286393400, leaf141_low7, leaf141_high7⟩, ⟨⟨12935, 6⟩, 1310962788279703922918498421380720534659199559655120983600, leaf141_low8, leaf141_high8⟩] }

def tree141 : ProofTree 36 := .leaf leaf141_data

theorem checked141 : CheckTree geSystem140 graph tree141 := by decide +kernel

def normal142 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0]

def beta142 : ℤ := 20

def geSystem142 : LinearSystem 37 := leSystem140.append normal142 beta142

def leSystem142 : LinearSystem 37 := leSystem140.append (fun i => -normal142 i) (-beta142)

def normal143 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1]

def beta143 : ℤ := 20

def geSystem143 : LinearSystem 38 := geSystem142.append normal143 beta143

def leSystem143 : LinearSystem 38 := geSystem142.append (fun i => -normal143 i) (-beta143)

def leaf144_low0 : Dual 38 := { den := 1, massCoeff := -1, terms := 3, row := tab [33, 34, 36], coeff := tab [1, 1, 1] }

def leaf144_high0 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf144_low1 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf144_high1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf144_low2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf144_high2 : Dual 38 := { den := 3, massCoeff := 5, terms := 7, row := tab [1, 2, 3, 8, 27, 33, 37], coeff := tab [1, 1, 3, 1, 1, 2, 1] }

def leaf144_low3 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf144_high3 : Dual 38 := { den := 2, massCoeff := 2, terms := 4, row := tab [13, 27, 33, 37], coeff := tab [1, 1, 1, 1] }

def leaf144_low4 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf144_high4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf144_low5 : Dual 38 := { den := 3, massCoeff := 2, terms := 7, row := tab [1, 2, 3, 8, 27, 33, 37], coeff := tab [1, 1, 3, 1, 1, 2, 1] }

def leaf144_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf144_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf144_high6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf144_low7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf144_high7 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf144_low8 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf144_high8 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf144_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf144_high9 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf144_low10 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf144_high10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf144_low11 : Dual 38 := { den := 2, massCoeff := 0, terms := 4, row := tab [13, 27, 33, 37], coeff := tab [1, 1, 1, 1] }

def leaf144_high11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf144_low12 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf144_high12 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf144_data : Leaf 38 := {
  den := 33267422
  productCount := 80
  products := tab [⟨1, 16, 172988⟩, ⟨2, 17, 896594⟩, ⟨4, 46, 478354⟩, ⟨5, 20, 6919898⟩, ⟨5, 22, 6191106⟩, ⟨5, 27, 6614222⟩, ⟨5, 38, 1336776⟩, ⟨5, 51, 4132506⟩, ⟨10, 22, 3926750⟩, ⟨10, 27, 3926750⟩, ⟨10, 33, 3107728⟩, ⟨10, 47, 3732910⟩, ⟨12, 22, 3390496⟩, ⟨12, 30, 6483510⟩, ⟨12, 36, 595244⟩, ⟨13, 22, 2788046⟩, ⟨13, 27, 2788046⟩, ⟨13, 47, 5468628⟩, ⟨13, 51, 3102706⟩, ⟨14, 23, 3630674⟩, ⟨14, 32, 53966⟩, ⟨14, 36, 788662⟩, ⟨14, 46, 3010136⟩, ⟨14, 48, 483106⟩, ⟨14, 50, 7384086⟩, ⟨15, 15, 8796698⟩, ⟨15, 27, 8027186⟩, ⟨15, 33, 1280664⟩, ⟨15, 43, 1810610⟩, ⟨15, 45, 1262830⟩, ⟨15, 48, 8648232⟩, ⟨16, 25, 722774⟩, ⟨16, 28, 1600140⟩, ⟨16, 47, 620268⟩, ⟨16, 51, 6734798⟩, ⟨17, 17, 5747762⟩, ⟨17, 25, 1102368⟩, ⟨17, 45, 876534⟩, ⟨17, 50, 3943412⟩, ⟨19, 19, 670418⟩, ⟨19, 20, 3684640⟩, ⟨19, 46, 1846754⟩, ⟨19, 50, 1666656⟩, ⟨20, 25, 1121390⟩, ⟨20, 50, 2680582⟩, ⟨22, 22, 2914680⟩, ⟨22, 27, 4436998⟩, ⟨22, 33, 5434194⟩, ⟨22, 45, 2525660⟩, ⟨22, 47, 6743464⟩, ⟨22, 48, 1436680⟩, ⟨22, 51, 4784298⟩, ⟨23, 25, 1666656⟩, ⟨23, 51, 2365922⟩, ⟨25, 25, 2916544⟩, ⟨25, 34, 8454018⟩, ⟨25, 42, 1998962⟩, ⟨27, 33, 2381176⟩, ⟨27, 41, 7965832⟩, ⟨27, 43, 4489698⟩, ⟨27, 45, 2525660⟩, ⟨27, 47, 4187594⟩, ⟨27, 51, 9238554⟩, ⟨28, 33, 1262830⟩, ⟨28, 47, 1262830⟩, ⟨28, 51, 1262830⟩, ⟨35, 51, 211860⟩, ⟨37, 46, 2577782⟩, ⟨38, 48, 2680582⟩, ⟨41, 47, 696074⟩, ⟨41, 51, 458558⟩, ⟨42, 50, 1262830⟩, ⟨43, 47, 966378⟩, ⟨45, 46, 1262830⟩, ⟨46, 50, 403826⟩, ⟨47, 47, 606824⟩, ⟨47, 49, 8254⟩, ⟨47, 51, 1903564⟩, ⟨48, 48, 3919638⟩, ⟨50, 50, 2952248⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13959, 3⟩, 2408895, leaf144_low0, leaf144_high0⟩, ⟨⟨7136, 4⟩, 2804528, leaf144_low1, leaf144_high1⟩, ⟨⟨13831, 3⟩, 2210194, leaf144_low2, leaf144_high2⟩, ⟨⟨7136, 0⟩, 4450605, leaf144_low3, leaf144_high3⟩, ⟨⟨11576, 2⟩, 5970657, leaf144_low4, leaf144_high4⟩, ⟨⟨2544, 3⟩, 663687, leaf144_low5, leaf144_high5⟩, ⟨⟨4803, 2⟩, 3014526, leaf144_low6, leaf144_high6⟩, ⟨⟨6608, 3⟩, 960153, leaf144_low7, leaf144_high7⟩, ⟨⟨3384, 6⟩, 2616219, leaf144_low8, leaf144_high8⟩, ⟨⟨2360, 6⟩, 2165392, leaf144_low9, leaf144_high9⟩, ⟨⟨9231, 4⟩, 631415, leaf144_low10, leaf144_high10⟩, ⟨⟨9246, 0⟩, 2149394, leaf144_low11, leaf144_high11⟩, ⟨⟨4801, 8⟩, 3221757, leaf144_low12, leaf144_high12⟩] }

def tree144 : ProofTree 38 := .leaf leaf144_data

theorem checked144 : CheckTree geSystem143 graph tree144 := by decide +kernel

def leaf145_low0 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf145_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf145_low1 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf145_high1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf145_low2 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf145_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf145_low3 : Dual 38 := { den := 2, massCoeff := 2, terms := 5, row := tab [1, 2, 8, 27, 37], coeff := tab [1, 1, 3, 1, 1] }

def leaf145_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf145_low4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf145_high4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf145_low5 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf145_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf145_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf145_high6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf145_low7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf145_high7 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf145_low8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf145_high8 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf145_low9 : Dual 38 := { den := 1, massCoeff := 2, terms := 5, row := tab [1, 2, 8, 13, 32], coeff := tab [1, 1, 2, 1, 1] }

def leaf145_high9 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf145_low10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf145_high10 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf145_low11 : Dual 38 := { den := 1, massCoeff := 2, terms := 5, row := tab [1, 3, 8, 13, 33], coeff := tab [2, 1, 1, 1, 1] }

def leaf145_high11 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf145_low12 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf145_high12 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf145_data : Leaf 38 := {
  den := 32931
  productCount := 53
  products := tab [⟨2, 17, 5330⟩, ⟨4, 42, 1770⟩, ⟨5, 15, 986⟩, ⟨5, 22, 7270⟩, ⟨7, 14, 3310⟩, ⟨7, 22, 1272⟩, ⟨7, 25, 2594⟩, ⟨10, 25, 7484⟩, ⟨10, 27, 7962⟩, ⟨10, 41, 5606⟩, ⟨11, 16, 4604⟩, ⟨11, 20, 1294⟩, ⟨11, 23, 1398⟩, ⟨11, 47, 4604⟩, ⟨12, 22, 3888⟩, ⟨12, 27, 8542⟩, ⟨12, 36, 2404⟩, ⟨13, 19, 250⟩, ⟨14, 14, 3310⟩, ⟨14, 22, 3960⟩, ⟨14, 48, 3014⟩, ⟨14, 50, 10748⟩, ⟨14, 51, 3310⟩, ⟨15, 15, 5850⟩, ⟨15, 25, 3014⟩, ⟨15, 27, 7162⟩, ⟨15, 33, 4850⟩, ⟨15, 43, 5634⟩, ⟨16, 25, 12038⟩, ⟨16, 27, 1770⟩, ⟨16, 28, 6772⟩, ⟨17, 17, 5926⟩, ⟨17, 19, 1770⟩, ⟨17, 45, 1442⟩, ⟨19, 20, 5080⟩, ⟨22, 22, 7318⟩, ⟨22, 25, 20122⟩, ⟨22, 33, 5500⟩, ⟨22, 47, 1272⟩, ⟨25, 41, 2594⟩, ⟨25, 42, 716⟩, ⟨25, 48, 3260⟩, ⟨25, 50, 3260⟩, ⟨25, 51, 14632⟩, ⟨27, 27, 7562⟩, ⟨27, 33, 236⟩, ⟨27, 40, 1954⟩, ⟨27, 41, 1304⟩, ⟨27, 43, 5264⟩, ⟨27, 47, 8542⟩, ⟨45, 50, 2570⟩, ⟨48, 51, 180⟩, ⟨50, 50, 2750⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨7136, 4⟩, 90, leaf145_low0, leaf145_high0⟩, ⟨⟨11576, 2⟩, 4102, leaf145_low1, leaf145_high1⟩, ⟨⟨7136, 0⟩, 462, leaf145_low2, leaf145_high2⟩, ⟨⟨6849, 8⟩, 4104, leaf145_low3, leaf145_high3⟩, ⟨⟨9246, 0⟩, 3386, leaf145_low4, leaf145_high4⟩, ⟨⟨3384, 6⟩, 5782, leaf145_low5, leaf145_high5⟩, ⟨⟨9231, 4⟩, 1285, leaf145_low6, leaf145_high6⟩, ⟨⟨4801, 8⟩, 3862, leaf145_low7, leaf145_high7⟩, ⟨⟨13831, 3⟩, 2963, leaf145_low8, leaf145_high8⟩, ⟨⟨4833, 8⟩, 1103, leaf145_low9, leaf145_high9⟩, ⟨⟨13959, 6⟩, 904, leaf145_low10, leaf145_high10⟩, ⟨⟨2488, 6⟩, 2406, leaf145_low11, leaf145_high11⟩, ⟨⟨4803, 2⟩, 2482, leaf145_low12, leaf145_high12⟩] }

def tree145 : ProofTree 38 := .leaf leaf145_data

theorem checked145 : CheckTree leSystem143 graph tree145 := by decide +kernel

def tree143 : ProofTree 37 := .split normal143 beta143 tree144 tree145

theorem checked143 : CheckTree geSystem142 graph tree143 := ⟨checked144, checked145⟩

def leaf146_low0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf146_high0 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf146_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf146_high1 : Dual 37 := { den := 2, massCoeff := 4, terms := 6, row := tab [1, 2, 3, 8, 27, 33], coeff := tab [1, 1, 2, 1, 1, 1] }

def leaf146_low2 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf146_high2 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf146_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf146_high3 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf146_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf146_high4 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [13], coeff := tab [1] }

def leaf146_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf146_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf146_low6 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf146_high6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf146_low7 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf146_high7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf146_low8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf146_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf146_low9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf146_high9 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf146_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf146_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf146_low11 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf146_high11 : Dual 37 := { den := 2, massCoeff := 4, terms := 5, row := tab [0, 3, 8, 27, 28], coeff := tab [1, 1, 3, 1, 1] }

def leaf146_data : Leaf 37 := {
  den := 952
  productCount := 37
  products := tab [⟨2, 17, 76⟩, ⟨4, 15, 260⟩, ⟨4, 44, 236⟩, ⟨5, 20, 160⟩, ⟨5, 22, 76⟩, ⟨7, 25, 96⟩, ⟨10, 18, 210⟩, ⟨10, 33, 28⟩, ⟨10, 50, 2⟩, ⟨11, 22, 76⟩, ⟨11, 23, 220⟩, ⟨12, 22, 292⟩, ⟨12, 26, 48⟩, ⟨12, 29, 60⟩, ⟨12, 33, 92⟩, ⟨12, 36, 104⟩, ⟨13, 15, 80⟩, ⟨13, 19, 76⟩, ⟨15, 15, 214⟩, ⟨15, 22, 66⟩, ⟨15, 25, 20⟩, ⟨15, 27, 500⟩, ⟨15, 36, 80⟩, ⟨16, 17, 48⟩, ⟨16, 28, 76⟩, ⟨17, 17, 52⟩, ⟨17, 47, 48⟩, ⟨20, 22, 76⟩, ⟨22, 22, 312⟩, ⟨22, 27, 662⟩, ⟨22, 30, 76⟩, ⟨25, 25, 20⟩, ⟨25, 34, 60⟩, ⟨25, 41, 100⟩, ⟨25, 47, 96⟩, ⟨27, 27, 566⟩, ⟨27, 47, 76⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13959, 6⟩, 82, leaf146_low0, leaf146_high0⟩, ⟨⟨13831, 3⟩, 38, leaf146_low1, leaf146_high1⟩, ⟨⟨3384, 6⟩, 49, leaf146_low2, leaf146_high2⟩, ⟨⟨2360, 6⟩, 64, leaf146_low3, leaf146_high3⟩, ⟨⟨7152, 0⟩, 110, leaf146_low4, leaf146_high4⟩, ⟨⟨6640, 3⟩, 46, leaf146_low5, leaf146_high5⟩, ⟨⟨11576, 2⟩, 168, leaf146_low6, leaf146_high6⟩, ⟨⟨4803, 2⟩, 102, leaf146_low7, leaf146_high7⟩, ⟨⟨9230, 0⟩, 159, leaf146_low8, leaf146_high8⟩, ⟨⟨9246, 0⟩, 26, leaf146_low9, leaf146_high9⟩, ⟨⟨4801, 8⟩, 96, leaf146_low10, leaf146_high10⟩, ⟨⟨11294, 8⟩, 12, leaf146_low11, leaf146_high11⟩] }

def tree146 : ProofTree 37 := .leaf leaf146_data

theorem checked146 : CheckTree leSystem142 graph tree146 := by decide +kernel

def tree142 : ProofTree 36 := .split normal142 beta142 tree143 tree146

theorem checked142 : CheckTree leSystem140 graph tree142 := ⟨checked143, checked146⟩

def tree140 : ProofTree 35 := .split normal140 beta140 tree141 tree142

theorem checked140 : CheckTree geSystem139 graph tree140 := ⟨checked141, checked142⟩

def normal147 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]

def beta147 : ℤ := 20

def geSystem147 : LinearSystem 36 := leSystem139.append normal147 beta147

def leSystem147 : LinearSystem 36 := leSystem139.append (fun i => -normal147 i) (-beta147)

def normal148 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1]

def beta148 : ℤ := 20

def geSystem148 : LinearSystem 37 := geSystem147.append normal148 beta148

def leSystem148 : LinearSystem 37 := geSystem147.append (fun i => -normal148 i) (-beta148)

def leaf149_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf149_high0 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf149_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf149_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf149_low2 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf149_high2 : Dual 37 := { den := 3, massCoeff := 3, terms := 5, row := tab [13, 27, 32, 33, 36], coeff := tab [1, 2, 1, 1, 2] }

def leaf149_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 34], coeff := tab [1, 1, 1] }

def leaf149_high3 : Dual 37 := { den := 3, massCoeff := 5, terms := 7, row := tab [1, 2, 3, 8, 27, 33, 36], coeff := tab [1, 1, 3, 1, 1, 2, 1] }

def leaf149_low4 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf149_high4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf149_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf149_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [29, 32, 34], coeff := tab [1, 1, 1] }

def leaf149_low6 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf149_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf149_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf149_high7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf149_low8 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf149_high8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf149_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf149_high9 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf149_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf149_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf149_data : Leaf 37 := {
  den := 6966253
  productCount := 69
  products := tab [⟨4, 14, 481238⟩, ⟨4, 15, 252068⟩, ⟨4, 45, 716990⟩, ⟨7, 14, 584798⟩, ⟨10, 27, 507480⟩, ⟨10, 33, 1467902⟩, ⟨10, 43, 1363522⟩, ⟨10, 47, 476756⟩, ⟨12, 30, 1629342⟩, ⟨12, 36, 256386⟩, ⟨13, 22, 375624⟩, ⟨13, 27, 883104⟩, ⟨13, 47, 883104⟩, ⟨13, 50, 324548⟩, ⟨14, 14, 419672⟩, ⟨14, 17, 84968⟩, ⟨14, 19, 372006⟩, ⟨14, 23, 883104⟩, ⟨14, 43, 81602⟩, ⟨15, 15, 1162212⟩, ⟨15, 41, 1002812⟩, ⟨15, 43, 801502⟩, ⟨15, 46, 331774⟩, ⟨16, 22, 894172⟩, ⟨16, 25, 897516⟩, ⟨16, 28, 530378⟩, ⟨17, 17, 1506138⟩, ⟨17, 25, 70556⟩, ⟨17, 36, 499830⟩, ⟨17, 44, 756550⟩, ⟨17, 45, 530378⟩, ⟨17, 50, 513604⟩, ⟨18, 22, 630684⟩, ⟨19, 19, 614436⟩, ⟨19, 20, 1382934⟩, ⟨19, 46, 670884⟩, ⟨19, 50, 775862⟩, ⟨20, 22, 507480⟩, ⟨20, 25, 883104⟩, ⟨20, 43, 1099810⟩, ⟨20, 48, 1099810⟩, ⟨22, 22, 1260754⟩, ⟨22, 27, 1190924⟩, ⟨22, 33, 792082⟩, ⟨22, 41, 1053096⟩, ⟨22, 43, 800162⟩, ⟨22, 47, 2808774⟩, ⟨22, 48, 2222928⟩, ⟨22, 50, 2684400⟩, ⟨23, 50, 394518⟩, ⟨25, 25, 45254⟩, ⟨25, 34, 1518408⟩, ⟨25, 42, 570386⟩, ⟨25, 49, 427962⟩, ⟨27, 33, 1295536⟩, ⟨27, 41, 1110496⟩, ⟨27, 43, 1361016⟩, ⟨27, 47, 1280970⟩, ⟨27, 48, 2656552⟩, ⟨27, 50, 432594⟩, ⟨33, 47, 398020⟩, ⟨36, 46, 164038⟩, ⟨41, 47, 1094180⟩, ⟨41, 50, 2181976⟩, ⟨42, 46, 637464⟩, ⟨43, 47, 447184⟩, ⟨43, 50, 394518⟩, ⟨47, 47, 282792⟩, ⟨47, 48, 845204⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨6624, 9⟩, 1621447, leaf149_low0, leaf149_high0⟩, ⟨⟨13959, 6⟩, 439710, leaf149_low1, leaf149_high1⟩, ⟨⟨7104, 0⟩, 400751, leaf149_low2, leaf149_high2⟩, ⟨⟨13831, 3⟩, 753069, leaf149_low3, leaf149_high3⟩, ⟨⟨11576, 2⟩, 1492552, leaf149_low4, leaf149_high4⟩, ⟨⟨2416, 3⟩, 141396, leaf149_low5, leaf149_high5⟩, ⟨⟨6624, 3⟩, 115864, leaf149_low6, leaf149_high6⟩, ⟨⟨9247, 9⟩, 623684, leaf149_low7, leaf149_high7⟩, ⟨⟨4803, 2⟩, 640150, leaf149_low8, leaf149_high8⟩, ⟨⟨3384, 6⟩, 674015, leaf149_low9, leaf149_high9⟩, ⟨⟨4801, 8⟩, 63615, leaf149_low10, leaf149_high10⟩] }

def tree149 : ProofTree 37 := .leaf leaf149_data

theorem checked149 : CheckTree geSystem148 graph tree149 := by decide +kernel

def leaf150_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf150_high0 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf150_low1 : Dual 37 := { den := 2, massCoeff := 2, terms := 7, row := tab [1, 2, 8, 27, 29, 34, 36], coeff := tab [1, 1, 3, 1, 1, 1, 1] }

def leaf150_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf150_low2 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf150_high2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf150_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf150_high3 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf150_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf150_high4 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [29, 32, 34], coeff := tab [1, 1, 1] }

def leaf150_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf150_high5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf150_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf150_high6 : Dual 37 := { den := 2, massCoeff := 4, terms := 7, row := tab [1, 3, 8, 27, 29, 34, 36], coeff := tab [1, 1, 3, 1, 1, 1, 1] }

def leaf150_low7 : Dual 37 := { den := 2, massCoeff := 2, terms := 8, row := tab [0, 1, 3, 8, 27, 29, 34, 36], coeff := tab [2, 1, 1, 1, 1, 1, 1, 1] }

def leaf150_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf150_low8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf150_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf150_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf150_high9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf150_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf150_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf150_low11 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf150_high11 : Dual 37 := { den := 1, massCoeff := 3, terms := 5, row := tab [1, 3, 8, 13, 33], coeff := tab [2, 1, 1, 1, 1] }

def leaf150_data : Leaf 37 := {
  den := 6075
  productCount := 52
  products := tab [⟨0, 27, 54⟩, ⟨4, 14, 1968⟩, ⟨4, 42, 494⟩, ⟨4, 45, 474⟩, ⟨7, 14, 602⟩, ⟨7, 25, 1406⟩, ⟨10, 17, 494⟩, ⟨10, 25, 1406⟩, ⟨10, 27, 1380⟩, ⟨10, 33, 1370⟩, ⟨10, 41, 480⟩, ⟨10, 43, 1028⟩, ⟨11, 16, 930⟩, ⟨11, 19, 328⟩, ⟨11, 47, 930⟩, ⟨12, 22, 972⟩, ⟨12, 27, 1092⟩, ⟨12, 36, 858⟩, ⟨14, 14, 274⟩, ⟨14, 22, 662⟩, ⟨14, 42, 328⟩, ⟨14, 48, 930⟩, ⟨14, 50, 602⟩, ⟨15, 15, 1424⟩, ⟨15, 22, 494⟩, ⟨15, 25, 162⟩, ⟨15, 27, 708⟩, ⟨15, 33, 54⟩, ⟨15, 43, 876⟩, ⟨16, 25, 1092⟩, ⟨16, 27, 258⟩, ⟨16, 28, 1336⟩, ⟨17, 17, 1380⟩, ⟨17, 19, 494⟩, ⟨17, 25, 476⟩, ⟨17, 27, 216⟩, ⟨17, 36, 1424⟩, ⟨17, 45, 1336⟩, ⟨19, 20, 1424⟩, ⟨22, 22, 1260⟩, ⟨22, 25, 2670⟩, ⟨22, 33, 770⟩, ⟨22, 43, 1264⟩, ⟨22, 48, 2034⟩, ⟨25, 41, 912⟩, ⟨25, 46, 18⟩, ⟨25, 50, 2480⟩, ⟨27, 27, 1750⟩, ⟨27, 41, 108⟩, ⟨27, 43, 602⟩, ⟨27, 47, 1594⟩, ⟨27, 48, 656⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨6624, 9⟩, 465, leaf150_low0, leaf150_high0⟩, ⟨⟨6849, 8⟩, 465, leaf150_low1, leaf150_high1⟩, ⟨⟨11576, 2⟩, 1042, leaf150_low2, leaf150_high2⟩, ⟨⟨4801, 8⟩, 739, leaf150_low3, leaf150_high3⟩, ⟨⟨2544, 3⟩, 261, leaf150_low4, leaf150_high4⟩, ⟨⟨9247, 9⟩, 523, leaf150_low5, leaf150_high5⟩, ⟨⟨9278, 8⟩, 382, leaf150_low6, leaf150_high6⟩, ⟨⟨3384, 6⟩, 840, leaf150_low7, leaf150_high7⟩, ⟨⟨13831, 3⟩, 429, leaf150_low8, leaf150_high8⟩, ⟨⟨4803, 2⟩, 217, leaf150_low9, leaf150_high9⟩, ⟨⟨13959, 6⟩, 451, leaf150_low10, leaf150_high10⟩, ⟨⟨13831, 6⟩, 261, leaf150_low11, leaf150_high11⟩] }

def tree150 : ProofTree 37 := .leaf leaf150_data

theorem checked150 : CheckTree leSystem148 graph tree150 := by decide +kernel

def tree148 : ProofTree 36 := .split normal148 beta148 tree149 tree150

theorem checked148 : CheckTree geSystem147 graph tree148 := ⟨checked149, checked150⟩

def leaf151_low0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [3], coeff := tab [1] }

def leaf151_high0 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf151_low1 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf151_high1 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf151_low2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf151_high2 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf151_low3 : Dual 36 := { den := 2, massCoeff := 3, terms := 7, row := tab [1, 2, 3, 5, 21, 33, 35], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf151_high3 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf151_low4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf151_high4 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf151_low5 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf151_high5 : Dual 36 := { den := 1, massCoeff := 4, terms := 9, row := tab [1, 3, 5, 8, 9, 27, 29, 32, 35], coeff := tab [1, 1, 1, 1, 1, 1, 1, 1, 2] }

def leaf151_low6 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf151_high6 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf151_low7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf151_high7 : Dual 36 := { den := 2, massCoeff := 5, terms := 8, row := tab [1, 2, 3, 5, 8, 27, 33, 35], coeff := tab [1, 1, 2, 1, 1, 1, 1, 1] }

def leaf151_low8 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [29, 32, 35], coeff := tab [1, 1, 1] }

def leaf151_high8 : Dual 36 := { den := 1, massCoeff := 4, terms := 7, row := tab [1, 3, 5, 21, 29, 32, 35], coeff := tab [2, 2, 1, 1, 1, 1, 3] }

def leaf151_low9 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf151_high9 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf151_low10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf151_high10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf151_data : Leaf 36 := {
  den := 84228143916366068809310559538560818598192782318021535549106119069357787189718967590646777027815135400
  productCount := 72
  products := tab [⟨0, 41, 2304107244935087364854344751433433456985819105658134835079687925004661541895926829772053777652332000⟩, ⟨4, 15, 23022298242169921084829819520063395482430899197201911696585118829916947806395671856885358079075782480⟩, ⟨4, 17, 3035240374709284256404722415301700129522860803849955398363232541847982571706746454434457228619088000⟩, ⟨4, 21, 2460590932980616394377536205213681621854768617952520022380980088700358905040918614465686393762552800⟩, ⟨4, 25, 3267462429239843719987411306989653479949717611041061899746626410890231238292068650840541779515591500⟩, ⟨4, 29, 6302769553605503532432255219529550779162267077382305342519569614959841360635947994667469857387596000⟩, ⟨4, 30, 1626352121509624109948566964906322554157447519136066040433957680578606515175185028557487371737209500⟩, ⟨4, 32, 3267462429239843719987411306989653479949717611041061899746626410890231238292068650840541779515591500⟩, ⟨4, 33, 833939805922600377378525218065566124695637498087487745589898049864173429355071426837189981130492000⟩, ⟨5, 20, 1901920783184769247763281707007597581160695842412431729458251358883776175980759673464171989223412400⟩, ⟨5, 27, 3035240374709284256404722415301700129522860803849955398363232541847982571706746454434457228619088000⟩, ⟨5, 32, 4837706197228951522515834495773171283362590450443928911852782943622322991212598964298611828999038720⟩, ⟨5, 48, 3116433054732757610263548739911020607987597330352941705269449012342416105499901922090578959484648604⟩, ⟨5, 49, 18873814938723199845218997159363498213429361035311135700357324760638333098480830586646369907391436000⟩, ⟨7, 34, 4333875098787920976846340227217695990308648563886429604038776666296364376715505424033092452273228000⟩, ⟨7, 42, 4333875098787920976846340227217695990308648563886429604038776666296364376715505424033092452273228000⟩, ⟨9, 19, 5536107444012004383160726095515072771453668649275622874479417100976249901915826279567073395861576000⟩, ⟨9, 42, 8755270672968984751451648309138358038087488943736927265870784920876631306347519624649919551894994300⟩, ⟨10, 15, 237596390403900248562005774399498388136133673644107933158193802641132627263363086348536496739576000⟩, ⟨10, 22, 1188400993272418174465341051493787352299956081930670367613117503157411165641794908085448861999008000⟩, ⟨10, 27, 1668749204969207637319488940008155780282511323076005196858200581532167686060878068926556385598972000⟩, ⟨10, 31, 741008097344715291336343522210752304348323055485363011477240789175497211421075197453573502294836000⟩, ⟨10, 33, 13160612562216037205504851097597215405353029266693165985090578599418986932009720954774404389715576875⟩, ⟨10, 34, 19729062435610347666630695699461050841898595225024710089361011522011886716093851953823971986024072000⟩, ⟨10, 44, 2166937549393960488423170113608847995154324281943214802019388333148182188357752712016546226136614000⟩, ⟨11, 35, 8284713481788456208055512822093984779763218423623238915204560954388345871953660404317002107624232000⟩, ⟨11, 49, 30765887091551742066042478254502711941615704345610850302870430450378278432674221920622320202065636000⟩, ⟨13, 42, 503604905220822948372083988189071321938770626647750447262061004701234776471522954323205907887472000⟩, ⟨15, 15, 15007460954924807067492824677039034583783785859919720769738648745414800567772411077709597049929807000⟩, ⟨17, 34, 39357255855746972895737367391162830682513953384060448851283969998826408452463310520944684064148416000⟩, ⟨17, 42, 36357375711445743071322754111347702990327793082087595239386922173934467495623977313909145939933680000⟩, ⟨17, 46, 8614219131632315261784993445699995538049255520017345008422924174165155082769999170397791964177468500⟩, ⟨19, 20, 23321171508098956252335478074021732245184722829581008111214272614884398348335505519858299391668033000⟩, ⟨19, 32, 2375190813831614523856840805466569027603843893685187440259297482584945146948392154961454328035436000⟩, ⟨19, 43, 7262554650526788985750731709799178385624889336656754478418018558333422020945006894916516744187944000⟩, ⟨20, 20, 6778401939645100533863601399895078456169905982964468203349186235408646622507540330804819906238008000⟩, ⟨20, 35, 5306584797204536181522599477422576935563258985819442799350195767701382398322418315276328204324994000⟩, ⟨20, 41, 1797547081668531910995784540159619665121389363255651939427005857481617727298888715774064989814810500⟩, ⟨20, 43, 1718937150983319145208796878053513848862436475649719638868973531352684007446167634909309961105708000⟩, ⟨20, 49, 27470017204203450320554969773018264481580999217577294180870118975861597663360338414953576932394336000⟩, ⟨22, 34, 11571247850229563702731421795714867985792823176338528048232994346837396816898003855443821367571012000⟩, ⟨22, 35, 636712141238961627220969037983105021770859299295738483943907042390896991959001618546321076305894000⟩, ⟨22, 42, 8397345538187392923874998645959310856829485743581863009217916012680634562055749443046387332652356000⟩, ⟨22, 46, 84227920398182638115231047024622178594259387306836262304579703036281516364862214110556188094179692⟩, ⟨22, 49, 11701124270885252720199762221384637984352202308494618475845803056537312453082654894400620142424963200⟩, ⟨23, 23, 1718937150983319145208796878053513848862436475649719638868973531352684007446167634909309961105708000⟩, ⟨23, 27, 4101699407839018617163006819998588538565292926606975401015772628040889245400991174126745286579532000⟩, ⟨23, 43, 1718937150983319145208796878053513848862436475649719638868973531352684007446167634909309961105708000⟩, ⟨24, 35, 17222322381737025045925837091296547699784667053155018490393293911571939448406331319730338779640576000⟩, ⟨24, 46, 2166937549393960488423170113608847995154324281943214802019388333148182188357752712016546226136614000⟩, ⟨25, 36, 503604905220822948372083988189071321938770626647750447262061004701234776471522954323205907887472000⟩, ⟨25, 41, 1160874860005580004650963894673200011253192168088095498838005095446452752348790087281785134529276000⟩, ⟨27, 41, 1927152956620598718652661910388394395830968484813211923523357942956643039303711493781231759893748000⟩, ⟨30, 35, 5544116279374047065812676513013105426457579923994285620048284250489416267054221688289774406199169600⟩, ⟨30, 36, 237596390403900248562005774399498388136133673644107933158193802641132627263363086348536496739576000⟩, ⟨31, 49, 4042940179112766629531090257181864572524450590728140590619825745741512785513386277306697028520625216⟩, ⟨32, 41, 1797547081668531910995784540159619665121389363255651939427005857481617727298888715774064989814810500⟩, ⟨34, 34, 3917577692938727354196792884866147841593459874736570339747893164478210063481963447002613399729288000⟩, ⟨35, 35, 2876636625620991738908164174338189159640006397091402401112694775829286761095020973721181287369525000⟩, ⟨35, 44, 6447075388502868596474475204353796386227261744473886744301162454628955573606737376363560076344618400⟩, ⟨35, 49, 31397202789418837591784888230636327921656525392231949222202337720539602386351664407098661586688716000⟩, ⟨36, 49, 16216770528530252525132893140300537332490019560058848145086072490286028691073667942700405566266424000⟩, ⟨37, 41, 10457447606791906486641371560411930405764998154155109489907331551063292180252798513051510532610704000⟩, ⟨37, 42, 14096356740236387460033470447987703486149440079418542859706166516467072905138062860498488859836726000⟩, ⟨37, 47, 4333875098787920976846340227217695990308648563886429604038776666296364376715505424033092452273228000⟩, ⟨37, 49, 28862584791618619526555466545075272406222505564196046781095199962863709271579939749091452385721058250⟩, ⟨38, 49, 4280184702629970720919182062957206897711910788732151260486808865727554370628206887650768179014576000⟩, ⟨41, 41, 9773888373850545037262305798079024137217812861544139653091160079295466062816775698835871655979896000⟩, ⟨41, 42, 1712384658666991372101266521466270466973507238766683858797046059187425999793895077215881841813056000⟩, ⟨41, 47, 4387985687834165391009495461257318071619612299339627388167430526667779124471856135365697219645956000⟩, ⟨42, 43, 8755270672968984751451648309138358038087488943736927265870784920876631306347519624649919551894994300⟩, ⟨48, 49, 1660572362724301737211565001580722031431181786991295423310443214296897365353252852124875559359512000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨2528, 12⟩, 35829372656516799747130874206014237206477406607367741083251743315605173342171233446685994249325152000, leaf151_low0, leaf151_high0⟩, ⟨⟨5056, 0⟩, 4178893514794066940667472013349501694312759017428480489201859577323779753493715143302126200924020000, leaf151_low1, leaf151_high1⟩, ⟨⟨4801, 8⟩, 7002783220172228573090802985880827781508863609806248136177527273224329305161754521893817023996464000, leaf151_low2, leaf151_high2⟩, ⟨⟨2544, 3⟩, 7464643738992376658360423479695351806634099139627023246569894316707488884187524266411725664431269000, leaf151_low3, leaf151_high3⟩, ⟨⟨2360, 6⟩, 10411151254891876241193705913884403027861849292233053699248960253724766967085299008599650402725352000, leaf151_low4, leaf151_high4⟩, ⟨⟨11576, 6⟩, 2316949266616674511260400969932972550327523599055366438799118044687355628159640193979700966991998000, leaf151_low5, leaf151_high5⟩, ⟨⟨11576, 2⟩, 8393512345589463357948864477540564726658525270437912581916401461321217158027984256671879694205624000, leaf151_low6, leaf151_high6⟩, ⟨⟨13831, 3⟩, 523805475113076107681785118312326981307583254395747899904102630822646246050138147453707637401615000, leaf151_low7, leaf151_high7⟩, ⟨⟨13831, 6⟩, 6056335155128977973665081943181887675219716264406335771567648420717978540216457472663161327677368000, leaf151_low8, leaf151_high8⟩, ⟨⟨4743, 6⟩, 820401822060220501122380328161904336957071954287366191278373730872871912644761825752170663254997000, leaf151_low9, leaf151_high9⟩, ⟨⟨5783, 6⟩, 1230295466490308197188768102606840810927384308976260011190490044350179452520459307232843196881276400, leaf151_low10, leaf151_high10⟩] }

def tree151 : ProofTree 36 := .leaf leaf151_data

theorem checked151 : CheckTree leSystem147 graph tree151 := by decide +kernel

def tree147 : ProofTree 35 := .split normal147 beta147 tree148 tree151

theorem checked147 : CheckTree leSystem139 graph tree147 := ⟨checked148, checked151⟩

def tree139 : ProofTree 34 := .split normal139 beta139 tree140 tree147

theorem checked139 : CheckTree leSystem105 graph tree139 := ⟨checked140, checked147⟩

def tree105 : ProofTree 33 := .split normal105 beta105 tree106 tree139

theorem checked105 : CheckTree leSystem1 graph tree105 := ⟨checked106, checked139⟩

def tree1 : ProofTree 32 := .split normal1 beta1 tree2 tree105

theorem checked1 : CheckTree geSystem0 graph tree1 := ⟨checked2, checked105⟩

def leaf152_low0 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf152_high0 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf152_low1 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf152_high1 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf152_data : Leaf 32 := {
  den := 2
  productCount := 14
  products := tab [⟨2, 17, 2⟩, ⟨10, 41, 2⟩, ⟨10, 43, 2⟩, ⟨13, 19, 2⟩, ⟨16, 16, 2⟩, ⟨16, 22, 2⟩, ⟨16, 27, 4⟩, ⟨16, 45, 2⟩, ⟨19, 22, 2⟩, ⟨22, 22, 2⟩, ⟨22, 25, 2⟩, ⟨22, 27, 2⟩, ⟨22, 41, 2⟩, ⟨27, 27, 2⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 2
  halves := tab [⟨⟨13959, 3⟩, 1, leaf152_low0, leaf152_high0⟩, ⟨⟨11580, 1⟩, 1, leaf152_low1, leaf152_high1⟩] }

def tree152 : ProofTree 32 := .leaf leaf152_data

theorem checked152 : CheckTree leSystem0 graph tree152 := by decide +kernel

def tree0 : ProofTree 31 := .split normal0 beta0 tree1 tree152

theorem checked0 : CheckTree rootSystem graph tree0 := ⟨checked1, checked152⟩

def tree : ProofTree 31 := tree0

theorem checked : CheckTree rootSystem graph tree := checked0


end E128Session1a4f.Numeric.Shard011
