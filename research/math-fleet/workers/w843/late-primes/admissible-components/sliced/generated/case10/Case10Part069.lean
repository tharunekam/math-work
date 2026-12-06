import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert1564 : Certificate := .bands [(12343,12479,44),(12491,13036,163),(13049,13067,8),(13081,13714,196),(13726,15737,611),(15748,16909,343)]
theorem bounded1564 : Bounded primes 10 4423 domain1564 :=
  sound (cert := cert1564) (fuel := 1) (by decide +kernel)
#print axioms bounded1564

private def cert1565 : Certificate := .bands [(12343,13472,340),(13483,14429,284),(14444,16909,743)]
theorem bounded1565 : Bounded primes 10 4423 domain1565 :=
  sound (cert := cert1565) (fuel := 1) (by decide +kernel)
#print axioms bounded1565

private def cert1566 : Certificate := .bands [(12343,12514,53),(12526,13907,414),(13918,16351,738),(16364,16816,138),(16829,16909,25)]
theorem bounded1566 : Bounded primes 10 4423 domain1566 :=
  sound (cert := cert1566) (fuel := 1) (by decide +kernel)
#print axioms bounded1566

private def cert1567 : Certificate := .bands [(12343,13319,293),(13331,13444,37),(13456,14837,416),(14848,16909,619)]
theorem bounded1567 : Bounded primes 10 4423 domain1567 :=
  sound (cert := cert1567) (fuel := 1) (by decide +kernel)
#print axioms bounded1567

private def cert1568 : Certificate := .bands [(12343,13847,452),(13861,14687,248),(14698,14803,35),(14816,14996,57),(15007,16078,325),(16091,16637,167),(16648,16909,78)]
theorem bounded1568 : Bounded primes 10 4423 domain1568 :=
  sound (cert := cert1568) (fuel := 1) (by decide +kernel)
#print axioms bounded1568

private def cert1569 : Certificate := .bands [(12343,12611,83),(12622,13382,229),(13393,14746,409),(14758,15023,82),(15034,15332,93),(15343,16607,382),(16619,16909,86)]
theorem bounded1569 : Bounded primes 10 4423 domain1569 :=
  sound (cert := cert1569) (fuel := 1) (by decide +kernel)
#print axioms bounded1569

private def cert1570 : Certificate := .bands [(12343,13597,380),(13609,14282,199),(14296,14719,133),(14731,16574,558),(16586,16909,97)]
theorem bounded1570 : Bounded primes 10 4423 domain1570 :=
  sound (cert := cert1570) (fuel := 1) (by decide +kernel)
#print axioms bounded1570

private def cert1571 : Certificate := .bands [(12343,13042,206),(13054,13667,188),(13679,16112,734),(16123,16909,235)]
theorem bounded1571 : Bounded primes 10 4423 domain1571 :=
  sound (cert := cert1571) (fuel := 1) (by decide +kernel)
#print axioms bounded1571

private def cert1572 : Certificate := .bands [(12343,15586,970),(15599,16264,202),(16277,16909,190)]
theorem bounded1572 : Bounded primes 10 4423 domain1572 :=
  sound (cert := cert1572) (fuel := 1) (by decide +kernel)
#print axioms bounded1572

private def cert1573 : Certificate := .bands [(12343,13532,369),(13543,14803,389),(14816,16574,548),(16586,16748,54),(16759,16909,45)]
theorem bounded1573 : Bounded primes 10 4423 domain1573 :=
  sound (cert := cert1573) (fuel := 1) (by decide +kernel)
#print axioms bounded1573

private def cert1574 : Certificate := .bands [(12343,12692,109),(12704,14174,454),(14186,14516,107),(14527,14606,24),(14617,14837,71),(14848,16262,446),(16274,16349,26),(16361,16607,79),(16619,16909,92)]
theorem bounded1574 : Bounded primes 10 4423 domain1574 :=
  sound (cert := cert1574) (fuel := 1) (by decide +kernel)
#print axioms bounded1574

private def cert1575 : Certificate := .bands [(12343,12812,149),(12823,13592,241),(13606,13768,51),(13781,14429,204),(14444,16519,643),(16531,16637,35),(16648,16813,55),(16826,16909,27)]
theorem bounded1575 : Bounded primes 10 4423 domain1575 :=
  sound (cert := cert1575) (fuel := 1) (by decide +kernel)
#print axioms bounded1575

private def cert1576 : Certificate := .bands [(12343,12899,174),(12911,13712,252),(13724,15881,669),(15892,16403,158),(16414,16909,153)]
theorem bounded1576 : Bounded primes 10 4423 domain1576 :=
  sound (cert := cert1576) (fuel := 1) (by decide +kernel)
#print axioms bounded1576

private def cert1577 : Certificate := .bands [(12343,12611,86),(12622,14957,720),(14968,16909,604)]
theorem bounded1577 : Bounded primes 10 4423 domain1577 :=
  sound (cert := cert1577) (fuel := 1) (by decide +kernel)
#print axioms bounded1577

private def cert1578 : Certificate := .bands [(12343,12956,192),(12967,13042,25),(13054,16909,1191)]
theorem bounded1578 : Bounded primes 10 4423 domain1578 :=
  sound (cert := cert1578) (fuel := 1) (by decide +kernel)
#print axioms bounded1578

private def cert1579 : Certificate := .bands [(16921,17687,251)]
theorem bounded1579 : Bounded primes 10 4423 domain1579 :=
  sound (cert := cert1579) (fuel := 1) (by decide +kernel)
#print axioms bounded1579

private def cert1580 : Certificate := .bands [(12343,13597,405),(13609,15062,464),(15073,17642,827),(17653,17687,14)]
theorem bounded1580 : Bounded primes 10 4423 domain1580 :=
  sound (cert := cert1580) (fuel := 1) (by decide +kernel)
#print axioms bounded1580

private def cert1581 : Certificate := .cut 13172 (.bands [(12343,12956,200),(12967,13172,70)]) (.residue 31 [.bands [(13183,16981,1174),(16993,17687,218)],.bands [(13183,13697,161),(13708,14909,375),(14921,17687,858)],.bands [(13183,13297,41),(13309,14474,360),(14486,14566,28),(14578,14594,8),(14606,15062,143),(15073,15404,110),(15416,16889,453),(16901,17687,249)],.bands [(13183,14999,564),(15011,15842,261),(15853,16427,176),(16439,17167,231),(17183,17687,160)],.bands [(13183,14537,419),(14548,16399,575),(16411,17326,286),(17338,17687,112)],.bands [(13183,16831,1129),(16843,17081,79),(17092,17687,188)],.bands [(13183,14011,257),(14023,16151,665),(16162,17687,473)],.bands [(13183,13487,98),(13498,15812,715),(15823,17687,579)],.bands [(13184,13669,151),(13681,14513,261),(14524,17687,982)],.bands [(13183,13427,79),(13438,14174,230),(14186,14264,28),(14276,15878,501),(15889,17177,395),(17188,17642,145),(17653,17687,14)],.bands [(13183,13301,42),(13313,13616,96),(13627,13984,113),(13996,14327,108),(14341,14606,83),(14617,14636,8),(14647,14912,88),(14923,16217,403),(16228,17492,391),(17503,17687,60)],.bands [(13183,13864,211),(13877,17687,1184)],.bands [(13183,13712,167),(13724,13802,27),(13813,15692,585),(15703,16403,216),(16414,17338,288),(17351,17522,58),(17533,17687,52)],.bands [(13183,14888,533),(14902,17687,861)],.bands [(13183,16349,982),(16361,16813,140),(16826,17687,272)],.bands [(13183,14207,319),(14218,14669,139),(14681,17687,933)],.bands [(13183,14516,415),(14527,15296,244),(15307,16748,447),(16759,17687,288)],.bands [(13183,14117,291),(14128,15881,549),(15892,17372,457),(17383,17686,98)],.bands [(13183,15482,716),(15493,17462,608),(17473,17527,18),(17539,17687,50)],.bands [(13183,13501,101),(13513,13592,30),(13606,14176,177),(14188,15019,259),(15031,16568,479),(16582,17309,228),(17321,17687,116)],.bands [(13183,13868,213),(13883,14957,339),(14968,16262,404),(16274,16847,175),(16858,17687,262)],.bands [(13183,13532,111),(13543,14372,256),(14383,16322,608),(16333,16787,143),(16798,16909,35),(16921,17687,242)],.bands [(13183,13714,168),(13726,14893,366),(14906,15737,263),(15748,17341,488),(17354,17687,111)],.bands [(13183,13472,93),(13483,14429,294),(14444,17687,1004)],.bands [(13183,16351,987),(16364,16816,142),(16829,17162,107),(17177,17687,161)],.bands [(13183,13319,45),(13331,13444,38),(13456,14837,429),(14848,17132,712),(17144,17687,171)],.bands [(13183,13847,209),(13861,14687,256),(14698,14996,97),(15007,16637,505),(16648,17596,295),(17608,17687,30)],.bands [(13183,13382,65),(13393,14746,422),(14758,15023,85),(15034,15332,96),(15343,16607,391),(16619,17687,333)],.bands [(13183,13597,133),(13609,14282,210),(14296,15923,511),(15934,16573,196),(16586,16699,39),(16711,17687,307)],.bands [(13183,13667,151),(13679,17476,1178),(17488,17687,67)],.bands [(13183,15586,749),(15599,16264,207),(16277,17687,440)]])
theorem bounded1581 : Bounded primes 10 4423 domain1581 :=
  sound (cert := cert1581) (fuel := 3) (by decide +kernel)
#print axioms bounded1581

private def cert1582 : Certificate := .bands [(12343,13042,228),(13054,15842,895),(15853,16264,134),(16277,17687,455)]
theorem bounded1582 : Bounded primes 10 4423 domain1582 :=
  sound (cert := cert1582) (fuel := 1) (by decide +kernel)
#print axioms bounded1582

private def cert1583 : Certificate := .bands [(12343,16351,1282),(16364,17687,428)]
theorem bounded1583 : Bounded primes 10 4423 domain1583 :=
  sound (cert := cert1583) (fuel := 1) (by decide +kernel)
#print axioms bounded1583

private def cert1584 : Certificate := .bands [(12343,13864,490),(13877,15881,642),(15892,17687,575)]
theorem bounded1584 : Bounded primes 10 4423 domain1584 :=
  sound (cert := cert1584) (fuel := 1) (by decide +kernel)
#print axioms bounded1584

private def cert1585 : Certificate := .bands [(12343,12527,63),(12538,14207,536),(14218,17132,936),(17144,17687,178)]
theorem bounded1585 : Bounded primes 10 4423 domain1585 :=
  sound (cert := cert1585) (fuel := 1) (by decide +kernel)
#print axioms bounded1585

private def cert1586 : Certificate := .bands [(12343,15023,857),(15034,17477,786),(17488,17687,68)]
theorem bounded1586 : Bounded primes 10 4423 domain1586 :=
  sound (cert := cert1586) (fuel := 1) (by decide +kernel)
#print axioms bounded1586

private def cert1587 : Certificate := .bands [(12343,14513,695),(14524,16832,739),(16843,17687,277)]
theorem bounded1587 : Bounded primes 10 4423 domain1587 :=
  sound (cert := cert1587) (fuel := 1) (by decide +kernel)
#print axioms bounded1587

private def cert1588 : Certificate := .bands [(12343,14687,748),(14698,15586,291),(15599,17177,504),(17188,17522,113),(17533,17687,53)]
theorem bounded1588 : Bounded primes 10 4423 domain1588 :=
  sound (cert := cert1588) (fuel := 1) (by decide +kernel)
#print axioms bounded1588

private def cert1589 : Certificate := .bands [(12343,16574,1351),(16586,17687,356)]
theorem bounded1589 : Bounded primes 10 4423 domain1589 :=
  sound (cert := cert1589) (fuel := 1) (by decide +kernel)
#print axioms bounded1589

private def cert1590 : Certificate := .bands [(12343,16403,1298),(16414,17687,413)]
theorem bounded1590 : Bounded primes 10 4423 domain1590 :=
  sound (cert := cert1590) (fuel := 1) (by decide +kernel)
#print axioms bounded1590

private def cert1591 : Certificate := .bands [(12343,13697,437),(13708,14174,151),(14186,16748,824),(16759,17687,300)]
theorem bounded1591 : Bounded primes 10 4423 domain1591 :=
  sound (cert := cert1591) (fuel := 1) (by decide +kernel)
#print axioms bounded1591

private def cert1592 : Certificate := .bands [(12343,16322,1274),(16333,17687,438)]
theorem bounded1592 : Bounded primes 10 4423 domain1592 :=
  sound (cert := cert1592) (fuel := 1) (by decide +kernel)
#print axioms bounded1592

private def cert1593 : Certificate := .bands [(12343,13616,410),(13627,13868,80),(13883,14474,193),(14486,17309,903),(17321,17687,122)]
theorem bounded1593 : Bounded primes 10 4423 domain1593 :=
  sound (cert := cert1593) (fuel := 1) (by decide +kernel)
#print axioms bounded1593

private def cert1594 : Certificate := .bands [(12343,13444,353),(13456,16151,865),(16162,17527,437),(17539,17687,52)]
theorem bounded1594 : Bounded primes 10 4423 domain1594 :=
  sound (cert := cert1594) (fuel := 1) (by decide +kernel)
#print axioms bounded1594

private def cert1595 : Certificate := .bands [(12343,12497,53),(12508,13487,316),(13498,14429,301),(14444,14516,27),(14527,15332,263),(15343,17687,750)]
theorem bounded1595 : Bounded primes 10 4423 domain1595 :=
  sound (cert := cert1595) (fuel := 1) (by decide +kernel)
#print axioms bounded1595

private def cert1596 : Certificate := .bands [(12343,14606,725),(14617,14909,97),(14921,15296,126),(15307,17687,762)]
theorem bounded1596 : Bounded primes 10 4423 domain1596 :=
  sound (cert := cert1596) (fuel := 1) (by decide +kernel)
#print axioms bounded1596

private def cert1597 : Certificate := .bands [(12343,13532,384),(13543,14996,468),(15007,17687,861)]
theorem bounded1597 : Bounded primes 10 4423 domain1597 :=
  sound (cert := cert1597) (fuel := 1) (by decide +kernel)
#print axioms bounded1597

private def cert1598 : Certificate := .bands [(12343,14264,618),(14276,15812,494),(15823,17492,537),(17503,17687,62)]
theorem bounded1598 : Bounded primes 10 4423 domain1598 :=
  sound (cert := cert1598) (fuel := 1) (by decide +kernel)
#print axioms bounded1598

private def cert1599 : Certificate := .bands [(12343,12842,163),(12853,13319,151),(13331,17687,1393)]
theorem bounded1599 : Bounded primes 10 4423 domain1599 :=
  sound (cert := cert1599) (fuel := 1) (by decide +kernel)
#print axioms bounded1599

private def cert1600 : Certificate := .bands [(12343,13667,428),(13679,14566,285),(14578,17687,996)]
theorem bounded1600 : Bounded primes 10 4423 domain1600 :=
  sound (cert := cert1600) (fuel := 1) (by decide +kernel)
#print axioms bounded1600

private def cert1601 : Certificate := .bands [(12343,14176,588),(14188,17687,1123)]
theorem bounded1601 : Bounded primes 10 4423 domain1601 :=
  sound (cert := cert1601) (fuel := 1) (by decide +kernel)
#print axioms bounded1601

private def cert1602 : Certificate := .bands [(12343,13712,440),(13724,16847,999),(16858,17687,273)]
theorem bounded1602 : Bounded primes 10 4423 domain1602 :=
  sound (cert := cert1602) (fuel := 1) (by decide +kernel)
#print axioms bounded1602

private def cert1603 : Certificate := .bands [(12343,14957,837),(14968,16889,612),(16901,17687,259)]
theorem bounded1603 : Bounded primes 10 4423 domain1603 :=
  sound (cert := cert1603) (fuel := 1) (by decide +kernel)
#print axioms bounded1603

private def cert1604 : Certificate := .cut 13109 (.bands [(12343,13109,249)]) (.residue 31 [.bands [(13121,16981,1195),(16993,17539,172),(17551,17687,46)],.bands [(13121,13697,181),(13708,14909,379),(14921,17687,856)],.bands [(13121,13172,19),(13183,14474,404),(14486,14566,27),(14578,15062,152),(15073,16889,562),(16901,17687,249)],.bands [(13121,14999,585),(15011,15842,258),(15853,16427,174),(16439,17687,393)],.bands [(13121,13238,39),(13249,14537,401),(14548,17326,861),(17338,17687,111)],.bands [(13121,16337,999),(16348,16832,150),(16843,17081,80),(17092,17687,187)],.bands [(13121,14011,278),(14023,16151,663),(16162,17687,475)],.bands [(13121,13487,117),(13498,15812,716),(15824,17687,580)],.bands [(13124,13367,77),(13378,13669,92),(13681,14513,265),(14524,17687,979)],.bands [(13121,13427,98),(13438,14174,232),(14186,14264,28),(14276,15878,499),(15889,17177,398),(17188,17642,146),(17653,17687,13)],.bands [(13121,13148,13),(13159,13616,143),(13627,13984,114),(13996,14327,109),(14338,14606,85),(14617,14912,96),(14923,16217,401),(16228,17492,393),(17503,17687,58)],.bands [(13121,13864,232),(13877,17687,1185)],.bands [(13121,13241,40),(13252,13712,147),(13724,13801,27),(13813,15692,588),(15703,16403,213),(16414,17366,300),(17377,17522,49),(17533,17687,50)],.bands [(13121,15943,876),(15956,17687,540)],.bands [(13121,16349,1000),(16361,16813,142),(16826,17687,272)],.bands [(13121,14207,339),(14218,14669,141),(14681,17687,931)],.bands [(13121,14516,437),(14527,15296,245),(15308,16748,443),(16759,17687,289)],.bands [(13121,13369,80),(13381,15881,777),(15892,17372,461),(17383,17686,97)],.bands [(13121,15482,736),(15493,17462,609),(17473,17527,19),(17539,17687,48)],.bands [(13121,13499,119),(13513,13592,30),(13606,14176,179),(14188,15019,261),(15031,17309,707),(17321,17687,114)],.bands [(13121,13868,233),(13883,14957,341),(14968,16262,401),(16274,16847,176),(16858,17687,262)],.bands [(13121,13532,130),(13543,16322,864),(16333,16909,179),(16921,17687,243)],.bands [(13121,13714,187),(13726,15734,630),(15748,15859,33),(15871,15947,27),(15958,17687,539)],.bands [(13121,14429,409),(14444,17687,1003)],.bands [(13121,16351,1004),(16364,16816,143),(16829,17162,107),(17176,17533,114),(17546,17687,47)],.bands [(13121,13319,64),(13331,13444,37),(13456,14837,433),(14848,15299,147),(15311,17132,564),(17144,17687,171)],.bands [(13121,13847,230),(13861,14687,257),(14698,14996,97),(15007,16637,501),(16648,17687,326)],.bands [(13121,13382,83),(13393,14746,425),(14758,15023,85),(15034,15214,60),(15226,15332,35),(15343,16607,389),(16619,17687,334)],.bands [(13121,13597,151),(13609,14282,212),(14296,16574,705),(16586,17687,347)],.bands [(13121,13667,169),(13679,17477,1184),(17488,17687,64)],.bands [(13121,15586,771),(15599,16264,205),(16277,17687,441)]])
theorem bounded1604 : Bounded primes 10 4423 domain1604 :=
  sound (cert := cert1604) (fuel := 3) (by decide +kernel)
#print axioms bounded1604

private def cert1605 : Certificate := .bands [(12238,12289,18),(12301,14516,734),(14527,14999,158),(15011,15878,286),(15889,16151,88),(16162,16427,87),(16439,16909,160),(16921,17687,257)]
theorem bounded1605 : Bounded primes 10 4423 domain1605 :=
  sound (cert := cert1605) (fuel := 1) (by decide +kernel)
#print axioms bounded1605

private def cert1606 : Certificate := .bands [(12238,14957,894),(14968,15023,19),(15034,15692,225),(15703,16403,225),(16414,17372,316),(17383,17687,108)]
theorem bounded1606 : Bounded primes 10 4423 domain1606 :=
  sound (cert := cert1606) (fuel := 1) (by decide +kernel)
#print axioms bounded1606

private def cert1607 : Certificate := .bands [(12238,16637,1443),(16648,17687,349)]
theorem bounded1607 : Bounded primes 10 4423 domain1607 :=
  sound (cert := cert1607) (fuel := 1) (by decide +kernel)
#print axioms bounded1607

private def cert1608 : Certificate := .bands [(12238,12497,88),(12508,13487,323),(13498,16981,1143),(16993,17326,111),(17338,17492,55),(17503,17687,64)]
theorem bounded1608 : Bounded primes 10 4423 domain1608 :=
  sound (cert := cert1608) (fuel := 1) (by decide +kernel)
#print axioms bounded1608

private def cert1609 : Certificate := .bands [(12238,12269,12),(12281,14687,791),(14698,17687,984)]
theorem bounded1609 : Bounded primes 10 4423 domain1609 :=
  sound (cert := cert1609) (fuel := 1) (by decide +kernel)
#print axioms bounded1609

private def cert1610 : Certificate := .bands [(12238,13444,397),(13456,15812,773),(15823,17687,615)]
theorem bounded1610 : Bounded primes 10 4423 domain1610 :=
  sound (cert := cert1610) (fuel := 1) (by decide +kernel)
#print axioms bounded1610

private def cert1611 : Certificate := .bands [(12238,12842,201),(12853,13669,270),(13681,14431,250),(14444,16847,790),(16858,17687,277)]
theorem bounded1611 : Bounded primes 10 4423 domain1611 :=
  sound (cert := cert1611) (fuel := 1) (by decide +kernel)
#print axioms bounded1611

private def cert1612 : Certificate := .bands [(12238,13697,482),(13708,14176,154),(14188,17687,1152)]
theorem bounded1612 : Bounded primes 10 4423 domain1612 :=
  sound (cert := cert1612) (fuel := 1) (by decide +kernel)
#print axioms bounded1612

private def cert1613 : Certificate := .bands [(12238,15881,1199),(15892,17687,588)]
theorem bounded1613 : Bounded primes 10 4423 domain1613 :=
  sound (cert := cert1613) (fuel := 1) (by decide +kernel)
#print axioms bounded1613

private def cert1614 : Certificate := .bands [(12238,15842,1184),(15853,16322,156),(16333,17081,247),(17092,17687,198)]
theorem bounded1614 : Bounded primes 10 4423 domain1614 :=
  sound (cert := cert1614) (fuel := 1) (by decide +kernel)
#print axioms bounded1614

private def cert1615 : Certificate := .bands [(12238,13172,310),(13183,15586,792),(15599,16349,249),(16361,17309,314),(17321,17687,124)]
theorem bounded1615 : Bounded primes 10 4423 domain1615 :=
  sound (cert := cert1615) (fuel := 1) (by decide +kernel)
#print axioms bounded1615

private def cert1616 : Certificate := .bands [(12238,12899,217),(12911,13864,317),(13877,14207,113),(14218,16574,773),(16586,17687,364)]
theorem bounded1616 : Bounded primes 10 4423 domain1616 :=
  sound (cert := cert1616) (fuel := 1) (by decide +kernel)
#print axioms bounded1616

private def cert1617 : Certificate := .bands [(17698,17792,34)]
theorem bounded1617 : Bounded primes 10 4423 domain1617 :=
  sound (cert := cert1617) (fuel := 1) (by decide +kernel)
#print axioms bounded1617

private def cert1618 : Certificate := .bands [(12238,13109,303),(13121,13697,197),(13708,15692,684),(15703,17792,717)]
theorem bounded1618 : Bounded primes 10 4423 domain1618 :=
  sound (cert := cert1618) (fuel := 1) (by decide +kernel)
#print axioms bounded1618

end Fleet687.Component.Case10
