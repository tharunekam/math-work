import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert1482 : Certificate := .cut 16847 (.residue 23 [.bands [(12238,13634,458),(13646,15332,559),(15343,16847,493)],.bands [(12238,12527,96),(12538,12689,54),(12704,13037,115),(13049,14603,507),(14614,16847,734)],.bands [(12239,13382,377),(13393,13544,51),(13556,16847,1080)],.bands [(12238,12647,138),(12658,13616,314),(13627,14327,229),(14338,14996,222),(15007,15062,20),(15073,16673,527),(16684,16847,56)],.bands [(12238,13109,287),(13121,13592,158),(13603,15019,463),(15031,16847,600)],.bands [(12238,12854,204),(12868,16847,1306)],.bands [(12238,14513,744),(14524,16847,764)],.bands [(12238,13667,467),(13679,13802,45),(13814,14537,237),(14548,15229,231),(15241,16847,530)],.bands [(12238,12379,51),(12391,14282,618),(14293,14792,167),(14803,15347,187),(15359,15482,46),(15493,16217,236),(16228,16351,44),(16363,16847,159)],.bands [(12238,13067,276),(13081,14606,495),(14617,15647,348),(15658,16658,327),(16669,16678,4),(16691,16847,57)],.cut 12332 (.bands [(12238,12332,34)]) (.residue 37 [.bands [(12343,14683,743),(14698,16847,688)],.bands [(12343,15019,851),(15031,16847,578)],.bands [(12343,14537,696),(14548,16847,734)],.bands [(12343,13616,405),(13627,13943,104),(13954,16847,920)],.bands [(12343,15349,960),(15361,16847,472)],.bands [(12343,13172,266),(13183,13654,151),(13666,14207,176),(14218,16427,702),(16438,16847,136)],.bands [(12343,12689,114),(12704,13802,350),(13814,16574,883),(16586,16847,83)],.bands [(12343,13022,222),(13033,13544,162),(13556,15649,671),(15662,16351,221),(16364,16847,154)],.bands [(12343,14429,665),(14444,15842,448),(15853,16847,317)],.bands [(12343,14282,617),(14296,15023,236),(15034,15062,10),(15073,16847,564)],.bands [(12343,15692,1067),(15703,16322,196),(16333,16847,165)],.bands [(12343,16658,1371),(16669,16847,59)],.bands [(12343,12812,154),(12823,12956,45),(12967,13067,34),(13081,14474,446),(14486,16844,752)],.bands [(12343,13697,429),(13708,14327,201),(14338,15992,531),(16004,16847,269)],.bands [(12343,13847,480),(13861,14957,353),(14968,14996,9),(15007,15737,239),(15748,16847,349)],.bands [(12343,14177,585),(14188,14513,106),(14524,15586,345),(15601,16847,396)],.bands [(12343,13109,248),(13121,13667,173),(13679,16847,1013)],.bands [(12343,13444,350),(13456,16217,883),(16228,16847,198)],.bands [(12343,13037,222),(13049,13592,178),(13606,15812,704),(15823,16813,316),(16826,16847,9)],.bands [(12343,14111,564),(14122,16661,811),(16672,16847,57)],.bands [(12343,14852,798),(14863,16403,491),(16414,16847,141)],.bands [(12343,12814,153),(12827,15482,849),(15493,16847,432)],.bands [(12344,14999,845),(15011,16847,583)],.bands [(12343,12854,166),(12868,13634,247),(13646,15332,543),(15343,16847,474)],.bands [(12343,12379,15),(12391,16262,1235),(16274,16847,183)],.bands [(12343,13042,225),(13054,16847,1204)],.bands [(12343,13669,417),(13681,14747,345),(14758,15229,152),(15241,16847,514)],.bands [(12343,13597,404),(13609,14264,211),(14276,16847,819)],.bands [(12343,14603,717),(14614,16673,658),(16684,16816,45),(16829,16847,8)],.bands [(12343,16637,1365),(16648,16847,66)],.bands [(12343,12527,62),(12538,16847,1372)],.bands [(12343,13382,333),(13393,15347,625),(15359,16847,473)],.bands [(12343,13532,379),(13543,14011,151),(14023,16748,868),(16759,16847,30)],.bands [(12343,13976,521),(13987,16847,909)],.bands [(12343,12497,51),(12508,14792,728),(14803,16349,496),(16361,16678,102),(16691,16847,52)],.bands [(12343,12682,113),(12697,12904,67),(12916,15647,872),(15658,16847,376)],.bands [(12343,12647,102),(12658,13501,269),(13513,14606,347),(14617,16847,711)]]),.bands [(12238,14999,908),(15011,16427,463),(16438,16846,139)],.bands [(12238,14264,663),(14276,14957,229),(14968,15023,19),(15034,15692,223),(15703,15992,97),(16004,16403,130),(16414,16847,148)],.bands [(12238,16637,1443),(16648,16847,68)],.bands [(12238,12289,20),(12301,12497,67),(12508,13943,472),(13954,16847,948)],.bands [(12238,14684,801),(14698,16847,708)],.bands [(12238,12682,149),(12697,13444,245),(13456,15812,777),(15823,16847,336)],.bands [(12238,13669,467),(13681,14111,145),(14122,14431,106),(14444,16661,731),(16672,16847,60)],.bands [(12238,12269,14),(12281,13697,463),(13708,14177,157),(14188,15349,388),(15361,15649,98),(15662,16847,388)],.bands [(12238,13654,463),(13666,16847,1046)],.bands [(12238,15842,1184),(15853,16322,154),(16333,16847,171)],.bands [(12238,13172,309),(13183,13976,260),(13987,15586,532),(15601,16349,248),(16361,16847,163)],.bands [(12238,14207,646),(14218,14852,207),(14863,16574,569),(16586,16847,87)]]) (.bands [(16858,17792,322)])
theorem bounded1482 : Bounded primes 10 4423 domain1482 :=
  sound (cert := cert1482) (fuel := 5) (by decide +kernel)
#print axioms bounded1482

private def cert1483 : Certificate := .bands [(12238,12497,92),(12508,14207,582),(14218,15062,290),(15073,17792,936)]
theorem bounded1483 : Bounded primes 10 4423 domain1483 :=
  sound (cert := cert1483) (fuel := 1) (by decide +kernel)
#print axioms bounded1483

private def cert1484 : Certificate := .bands [(12239,14687,837),(14698,15023,117),(15034,15482,162),(15493,16351,293),(16363,16981,214),(16993,17792,276)]
theorem bounded1484 : Bounded primes 10 4423 domain1484 :=
  sound (cert := cert1484) (fuel := 1) (by decide +kernel)
#print axioms bounded1484

private def cert1487 : Certificate := .bands [(12238,13427,394),(13438,15332,624),(15343,17686,769)]
theorem bounded1487 : Bounded primes 10 4423 domain1487 :=
  sound (cert := cert1487) (fuel := 1) (by decide +kernel)
#print axioms bounded1487

private def cert1488 : Certificate := .cut 13036 (.bands [(12238,12527,97),(12538,12692,54),(12704,13036,113)]) (.cut 17522 (.residue 31 [.bands [(13049,16144,985),(16157,16981,261),(16993,17522,173)],.bands [(13049,13109,23),(13121,13697,189),(13708,17522,1210)],.bands [(13049,13172,43),(13183,14596,451),(14611,15062,144),(15073,17522,780)],.bands [(13049,13448,130),(13459,14999,489),(15011,15842,266),(15853,16427,182),(16439,17522,349)],.bands [(13049,14536,474),(14548,17326,882),(17338,17522,62)],.bands [(13049,14689,522),(14701,16832,679),(16843,17081,80),(17092,17522,140)],.bands [(13049,13241,65),(13252,16151,922),(16162,17522,437)],.bands [(13049,13487,143),(13498,15812,731),(15823,17519,543)],.bands [(13049,13669,201),(13681,14513,268),(14524,15313,253),(15326,17522,698)],.bands [(13049,13427,126),(13438,14174,237),(14186,14264,27),(14276,15878,509),(15889,17177,408),(17188,17522,111)],.bands [(13049,13148,36),(13159,13616,150),(13627,14327,226),(14338,14603,86),(14617,16217,506),(16228,17492,406),(17503,17522,8)],.bands [(13049,13864,262),(13877,17522,1163)],.bands [(13049,13802,245),(13813,15692,597),(15703,16403,221),(16414,17522,357)],.bands [(13049,13217,56),(13228,17522,1364)],.bands [(13049,15976,929),(15989,16349,118),(16361,16532,57),(16543,16904,116),(16916,17522,197)],.bands [(13049,14207,371),(14218,14669,143),(14681,15383,228),(15394,16253,272),(16264,17522,404)],.bands [(13049,14516,468),(14527,15293,248),(15307,17522,703)],.bands [(13049,14117,343),(14128,15881,557),(15892,17372,472),(17383,17522,50)],.bands [(13049,15482,779),(15493,16073,184),(16084,17522,458)],.bands [(13049,13592,180),(13603,14176,183),(14188,15019,264),(15031,17309,725),(17321,17494,59),(17506,17522,7)],.bands [(13049,13868,265),(13879,14957,345),(14968,15424,148),(15436,16259,261),(16271,16847,186),(16858,17522,216)],.bands [(13049,14741,537),(14752,16322,502),(16333,16909,186),(16921,17522,195)],.bands [(13049,14803,559),(14816,17522,863)],.bands [(13049,14431,443),(14444,17522,976)],.bands [(13049,15794,875),(15809,15979,56),(15991,16351,118),(16363,17522,371)],.bands [(13049,13444,129),(13457,14837,439),(14848,17132,730),(17144,17522,121)],.bands [(13049,13844,259),(13856,14687,262),(14699,14996,98),(15007,16076,339),(16087,16637,175),(16648,17522,284)],.bands [(13049,13382,109),(13393,15023,519),(15034,15332,99),(15343,17522,691)],.bands [(13049,14282,394),(14293,16574,722),(16586,17522,304)],.bands [(13051,13667,200),(13679,17477,1209),(17488,17522,12)],.bands [(13049,15311,721),(15322,15586,88),(15599,17522,613)]]) (.bands [(17533,17687,54)]))
theorem bounded1488 : Bounded primes 10 4423 domain1488 :=
  sound (cert := cert1488) (fuel := 4) (by decide +kernel)
#print axioms bounded1488

private def cert1489 : Certificate := .bands [(12241,13382,378),(13393,16832,1126),(16843,17132,99),(17144,17177,13),(17188,17477,101),(17488,17687,71)]
theorem bounded1489 : Bounded primes 10 4423 domain1489 :=
  sound (cert := cert1489) (fuel := 1) (by decide +kernel)
#print axioms bounded1489

private def cert1490 : Certificate := .bands [(12238,12647,140),(12658,13616,316),(13627,14327,229),(14338,14513,62),(14524,14996,159),(15007,15062,19),(15073,17687,862)]
theorem bounded1490 : Bounded primes 10 4423 domain1490 :=
  sound (cert := cert1490) (fuel := 1) (by decide +kernel)
#print axioms bounded1490

private def cert1491 : Certificate := .bands [(12238,13109,287),(13121,13592,160),(13603,14669,349),(14681,15019,115),(15031,15296,95),(15307,17687,782)]
theorem bounded1491 : Bounded primes 10 4423 domain1491 :=
  sound (cert := cert1491) (fuel := 1) (by decide +kernel)
#print axioms bounded1491

private def cert1492 : Certificate := .bands [(12238,14282,671),(14293,17687,1116)]
theorem bounded1492 : Bounded primes 10 4423 domain1492 :=
  sound (cert := cert1492) (fuel := 1) (by decide +kernel)
#print axioms bounded1492

private def cert1493 : Certificate := .bands [(12238,14606,776),(14617,17687,1010)]
theorem bounded1493 : Bounded primes 10 4423 domain1493 :=
  sound (cert := cert1493) (fuel := 1) (by decide +kernel)
#print axioms bounded1493

private def cert1494 : Certificate := .bands [(12238,13667,470),(13679,13802,44),(13813,14537,238),(14548,17687,1035)]
theorem bounded1494 : Bounded primes 10 4423 domain1494 :=
  sound (cert := cert1494) (fuel := 1) (by decide +kernel)
#print axioms bounded1494

private def cert1495 : Certificate := .bands [(12238,12902,219),(12913,13868,318),(13879,14174,98),(14186,14837,217),(14848,15482,216),(15493,16217,239),(16228,16351,43),(16363,17687,437)]
theorem bounded1495 : Bounded primes 10 4423 domain1495 :=
  sound (cert := cert1495) (fuel := 1) (by decide +kernel)
#print axioms bounded1495

private def cert1496 : Certificate := .bands [(12238,14264,664),(14276,17687,1122)]
theorem bounded1496 : Bounded primes 10 4423 domain1496 :=
  sound (cert := cert1496) (fuel := 1) (by decide +kernel)
#print axioms bounded1496

private def cert1498 : Certificate := .bands [(12238,12332,33)]
theorem bounded1498 : Bounded primes 10 4423 domain1498 :=
  sound (cert := cert1498) (fuel := 1) (by decide +kernel)
#print axioms bounded1498

private def cert1500 : Certificate := .bands [(12343,12812,155),(12823,14011,382),(14023,14912,289),(14923,14999,27),(15011,17687,858)]
theorem bounded1500 : Bounded primes 10 4423 domain1500 :=
  sound (cert := cert1500) (fuel := 1) (by decide +kernel)
#print axioms bounded1500

private def cert1501 : Certificate := .bands [(12343,15737,1090),(15748,16637,281),(16648,17687,339)]
theorem bounded1501 : Bounded primes 10 4423 domain1501 :=
  sound (cert := cert1501) (fuel := 1) (by decide +kernel)
#print axioms bounded1501

private def cert1502 : Certificate := .bands [(12344,12899,182),(12911,13022,39),(13033,13501,152),(13513,17687,1336)]
theorem bounded1502 : Bounded primes 10 4423 domain1502 :=
  sound (cert := cert1502) (fuel := 1) (by decide +kernel)
#print axioms bounded1502

private def cert1503 : Certificate := .bands [(12343,14746,769),(14758,15692,306),(15703,16813,356),(16826,16981,53),(16993,17687,226)]
theorem bounded1503 : Bounded primes 10 4423 domain1503 :=
  sound (cert := cert1503) (fuel := 1) (by decide +kernel)
#print axioms bounded1503

private def cert1504 : Certificate := .bands [(12343,13802,471),(13813,17326,1124),(17338,17687,117)]
theorem bounded1504 : Bounded primes 10 4423 domain1504 :=
  sound (cert := cert1504) (fuel := 1) (by decide +kernel)
#print axioms bounded1504

private def cert1505 : Certificate := .bands [(12343,13669,428),(13681,17372,1178),(17383,17687,103)]
theorem bounded1505 : Bounded primes 10 4423 domain1505 :=
  sound (cert := cert1505) (fuel := 1) (by decide +kernel)
#print axioms bounded1505

private def cert1506 : Certificate := .bands [(12343,13847,488),(13861,17687,1225)]
theorem bounded1506 : Bounded primes 10 4423 domain1506 :=
  sound (cert := cert1506) (fuel := 1) (by decide +kernel)
#print axioms bounded1506

private def cert1507 : Certificate := .bands [(12343,13714,443),(13726,15482,564),(15493,16427,298),(16439,17687,405)]
theorem bounded1507 : Bounded primes 10 4423 domain1507 :=
  sound (cert := cert1507) (fuel := 1) (by decide +kernel)
#print axioms bounded1507

private def cert1508 : Certificate := .bands [(12343,14837,802),(14848,17687,910)]
theorem bounded1508 : Bounded primes 10 4423 domain1508 :=
  sound (cert := cert1508) (fuel := 1) (by decide +kernel)
#print axioms bounded1508

private def cert1509 : Certificate := .bands [(12343,12814,157),(12827,13592,247),(13606,14537,298),(14548,17687,1006)]
theorem bounded1509 : Bounded primes 10 4423 domain1509 :=
  sound (cert := cert1509) (fuel := 1) (by decide +kernel)
#print axioms bounded1509

private def cert1510 : Certificate := .bands [(12343,16262,1254),(16274,17162,289),(17176,17687,169)]
theorem bounded1510 : Bounded primes 10 4423 domain1510 :=
  sound (cert := cert1510) (fuel := 1) (by decide +kernel)
#print axioms bounded1510

private def cert1511 : Certificate := .bands [(12343,12647,104),(12658,12902,79),(12916,16349,1097),(16361,17687,432)]
theorem bounded1511 : Bounded primes 10 4423 domain1511 :=
  sound (cert := cert1511) (fuel := 1) (by decide +kernel)
#print axioms bounded1511

private def cert1512 : Certificate := .bands [(12343,12692,117),(12704,14282,506),(14296,16217,619),(16228,17687,471)]
theorem bounded1512 : Bounded primes 10 4423 domain1512 :=
  sound (cert := cert1512) (fuel := 1) (by decide +kernel)
#print axioms bounded1512

private def cert1513 : Certificate := .bands [(12343,13036,225),(13049,14327,412),(14338,16816,794),(16829,17462,209),(17473,17687,71)]
theorem bounded1513 : Bounded primes 10 4423 domain1513 :=
  sound (cert := cert1513) (fuel := 1) (by decide +kernel)
#print axioms bounded1513

private def cert1514 : Certificate := .bands [(12343,15878,1130),(15889,16607,231),(16619,17686,346)]
theorem bounded1514 : Bounded primes 10 4423 domain1514 :=
  sound (cert := cert1514) (fuel := 1) (by decide +kernel)
#print axioms bounded1514

private def cert1515 : Certificate := .bands [(12343,13382,335),(13393,14669,412),(14681,17081,769),(17092,17687,195)]
theorem bounded1515 : Bounded primes 10 4423 domain1515 :=
  sound (cert := cert1515) (fuel := 1) (by decide +kernel)
#print axioms bounded1515

private def cert1516 : Certificate := .bands [(12343,13427,351),(13438,13984,178),(13996,15019,328),(15031,17687,855)]
theorem bounded1516 : Bounded primes 10 4423 domain1516 :=
  sound (cert := cert1516) (fuel := 1) (by decide +kernel)
#print axioms bounded1516

private def cert1519 : Certificate := .bands [(12343,15332,925),(15343,16322,305),(16333,16909,179)]
theorem bounded1519 : Bounded primes 10 4423 domain1519 :=
  sound (cert := cert1519) (fuel := 1) (by decide +kernel)
#print axioms bounded1519

private def cert1520 : Certificate := .bands [(12343,14264,596),(14276,15019,230),(15031,15482,144),(15493,16909,438)]
theorem bounded1520 : Bounded primes 10 4423 domain1520 :=
  sound (cert := cert1520) (fuel := 1) (by decide +kernel)
#print axioms bounded1520

private def cert1521 : Certificate := .bands [(12343,16091,1156),(16102,16906,251)]
theorem bounded1521 : Bounded primes 10 4423 domain1521 :=
  sound (cert := cert1521) (fuel := 1) (by decide +kernel)
#print axioms bounded1521

private def cert1522 : Certificate := .bands [(12343,13802,456),(13813,14206,122),(14218,15194,304),(15206,16909,527)]
theorem bounded1522 : Bounded primes 10 4423 domain1522 :=
  sound (cert := cert1522) (fuel := 1) (by decide +kernel)
#print axioms bounded1522

private def cert1523 : Certificate := .bands [(12343,12497,50),(12508,12842,110),(12853,14669,559),(14681,16007,417),(16019,16151,45),(16162,16847,213),(16858,16909,18)]
theorem bounded1523 : Bounded primes 10 4423 domain1523 :=
  sound (cert := cert1523) (fuel := 1) (by decide +kernel)
#print axioms bounded1523

private def cert1524 : Certificate := .bands [(12343,12356,6),(12367,12814,144),(12827,13427,186),(13438,13597,54),(13609,14176,174),(14188,16264,647),(16277,16351,27),(16364,16909,168)]
theorem bounded1524 : Bounded primes 10 4423 domain1524 :=
  sound (cert := cert1524) (fuel := 1) (by decide +kernel)
#print axioms bounded1524

private def cert1525 : Certificate := .bands [(12343,12902,177),(12916,13109,63),(13121,13771,204),(13784,13864,29),(13877,14327,141),(14338,14909,179),(14921,14996,26),(15007,16816,560),(16829,16909,27)]
theorem bounded1525 : Bounded primes 10 4423 domain1525 :=
  sound (cert := cert1525) (fuel := 1) (by decide +kernel)
#print axioms bounded1525

private def cert1526 : Certificate := .bands [(12343,12613,90),(12626,13487,270),(13498,13714,69),(13726,16909,981)]
theorem bounded1526 : Bounded primes 10 4423 domain1526 :=
  sound (cert := cert1526) (fuel := 1) (by decide +kernel)
#print axioms bounded1526

private def cert1527 : Certificate := .bands [(12343,12527,58),(12538,14474,602),(14486,16909,747)]
theorem bounded1527 : Bounded primes 10 4423 domain1527 :=
  sound (cert := cert1527) (fuel := 1) (by decide +kernel)
#print axioms bounded1527

private def cert1528 : Certificate := .bands [(12343,12647,96),(12658,15023,728),(15034,15692,211),(15703,16909,369)]
theorem bounded1528 : Bounded primes 10 4423 domain1528 :=
  sound (cert := cert1528) (fuel := 1) (by decide +kernel)
#print axioms bounded1528

private def cert1529 : Certificate := .bands [(12343,13022,211),(13033,13667,200),(13679,15842,670),(15853,16909,324)]
theorem bounded1529 : Bounded primes 10 4423 domain1529 :=
  sound (cert := cert1529) (fuel := 1) (by decide +kernel)
#print axioms bounded1529

private def cert1530 : Certificate := .bands [(12343,13172,258),(13183,14011,260),(14023,16909,891)]
theorem bounded1530 : Bounded primes 10 4423 domain1530 :=
  sound (cert := cert1530) (fuel := 1) (by decide +kernel)
#print axioms bounded1530

private def cert1531 : Certificate := .bands [(12343,15812,1073),(15823,16217,125),(16231,16909,212)]
theorem bounded1531 : Bounded primes 10 4423 domain1531 :=
  sound (cert := cert1531) (fuel := 1) (by decide +kernel)
#print axioms bounded1531

private def cert1532 : Certificate := .bands [(12343,13319,305),(13331,13984,203),(13996,14801,248),(14813,16909,651)]
theorem bounded1532 : Bounded primes 10 4423 domain1532 :=
  sound (cert := cert1532) (fuel := 1) (by decide +kernel)
#print axioms bounded1532

end Fleet687.Component.Case10
