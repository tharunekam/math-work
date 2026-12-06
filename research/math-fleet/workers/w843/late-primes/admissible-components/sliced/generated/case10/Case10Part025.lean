import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert480 : Certificate := .cut 5792 (.bands [(2788,2942,57),(2953,4877,661),(4889,5792,310)]) (.residue 23 [.bands [(5804,7607,595),(7619,10382,908)],.bands [(5804,6416,208),(6427,6871,155),(6883,7838,311),(7849,8552,234),(8563,9521,317),(9532,10382,281)],.bands [(5804,7652,614),(7663,8089,142),(8101,9722,534),(9733,10232,165),(10243,10382,49)],.bands [(5804,9332,1163),(9343,9497,52),(9508,10382,290)],.bands [(5804,9979,1375),(9991,10382,129)],.bands [(5804,7039,415),(7052,8761,559),(8773,10382,529)],.bands [(5804,6092,100),(6103,6602,169),(6613,8258,543),(8269,9707,474),(9718,10382,220)],.bands [(5804,5867,24),(5878,7292,475),(7303,9434,697),(9446,9872,145),(9883,10382,165)],.bands [(5806,7066,423),(7078,10352,1071),(10363,10382,9)],.bands [(5804,8237,804),(8248,9686,474),(9697,10379,225)],.bands [(5804,6053,89),(6064,6767,234),(6778,9916,1032),(9928,10382,148)],.bands [(5804,8447,872),(8458,9209,251),(9221,10382,382)],.residue 31 [.bands [(5804,9077,1042),(9088,10382,415)],.bands [(5804,6416,201),(6427,7066,208),(7078,7376,92),(7387,7838,148),(7849,8552,232),(8563,9137,184),(9148,9329,60),(9341,10382,333)],.bands [(5804,6662,279),(6673,7781,351),(7792,10382,830)],.bands [(5804,9641,1225),(9652,9916,85),(9928,10382,148)],.bands [(5804,6602,260),(6614,7652,332),(7663,9209,495),(9221,9979,243),(9991,10046,20),(10057,10352,96),(10363,10382,9)],.bands [(5804,6476,219),(6488,8927,778),(8938,10382,459)],.bands [(5804,7039,401),(7052,9521,784),(9532,10382,273)],.bands [(5806,8089,731),(8101,8401,100),(8413,8864,147),(8881,9056,56),(9067,10232,377),(10243,10382,48)],.bands [(5804,6514,231),(6527,10198,1168),(10211,10382,59)],.bands [(5804,6263,154),(6274,7226,305),(7237,9707,787),(9719,10382,210)],.bands [(5804,6451,212),(6463,9332,915),(9343,10382,329)],.bands [(5804,8747,944),(8761,9644,281),(9656,10301,205),(10312,10382,25)],.bands [(5804,8597,891),(8608,10382,567)],.bands [(5804,5867,24),(5878,7292,455),(7307,8656,437),(8669,9434,243),(9446,10382,299)],.bands [(5804,6053,86),(6064,6767,226),(6778,7232,148),(7243,9211,629),(9223,10382,368)],.bands [(5804,7043,402),(7054,8132,341),(8143,9554,452),(9566,10382,262)],.bands [(5804,6242,148),(6254,7547,411),(7558,9497,620),(9508,9872,119),(9883,10382,159)],.bands [(5804,6518,234),(6529,8194,535),(8209,8258,20),(8273,10382,672)],.bands [(5804,7328,490),(7339,7607,87),(7619,10382,880)],.bands [(5804,8753,943),(8768,10382,513)],.bands [(5804,8447,849),(8458,9686,390),(9697,10382,221)],.bands [(5804,6404,197),(6416,10382,1256)],.bands [(5804,7298,480),(7309,9437,681),(9448,10382,298)],.bands [(5804,6031,78),(6043,7894,588),(7906,10382,792)],.bands [(5804,7396,510),(7408,10382,949)],.bands [(5804,6092,96),(6103,6932,267),(6943,8201,400),(8212,8978,251),(8989,9874,287),(9886,10382,157)],.bands [(5804,7649,590),(7661,8761,357),(8773,10382,513)],.bands [(5804,6871,346),(6883,8263,440),(8276,9754,473),(9766,10124,117),(10138,10382,81)],.bands [(5804,6473,222),(6484,7741,401),(7753,8237,158),(8248,8951,226),(8962,9722,245),(9733,10067,107),(10078,10379,100)],.bands [(5804,8087,728),(8098,9602,481),(9616,10382,246)],.bands [(5804,6407,200),(6418,7712,408),(7723,10196,788),(10207,10382,59)]],.bands [(5804,6473,226),(6484,8194,564),(8209,8401,66),(8413,10382,648)],.bands [(5804,6242,151),(6254,7043,266),(7054,8656,524),(8669,8978,106),(8989,10382,458)],.bands [(5804,6932,377),(6943,10382,1129)],.bands [(5804,7649,609),(7661,8087,143),(8098,9437,445),(9448,9874,144),(9886,10382,162)],.bands [(5804,9329,1162),(9341,9602,91),(9616,10382,253)],.bands [(5804,6452,221),(6463,8132,548),(8143,8867,245),(8881,10382,490)],.bands [(5804,7376,521),(7387,7396,6),(7408,7741,115),(7753,10382,863)],.bands [(5804,6662,285),(6673,7328,222),(7339,8597,411),(8608,9056,151),(9067,10046,327),(10057,10382,109)],.bands [(5804,6476,228),(6488,8201,562),(8212,8753,182),(8768,9077,104),(9088,9211,46),(9223,10067,281),(10078,10382,103)],.bands [(5804,6407,207),(6418,10301,1274),(10312,10382,24)]])
theorem bounded480 : Bounded primes 10 4423 domain480 :=
  sound (cert := cert480) (fuel := 4) (by decide +kernel)
#print axioms bounded480

private def cert481 : Certificate := .bands [(10393,10862,175),(10873,12226,492)]
theorem bounded481 : Bounded primes 10 4423 domain481 :=
  sound (cert := cert481) (fuel := 1) (by decide +kernel)
#print axioms bounded481

private def cert482 : Certificate := .bands [(2788,5507,986),(5518,9707,1518),(9718,12227,910)]
theorem bounded482 : Bounded primes 10 4423 domain482 :=
  sound (cert := cert482) (fuel := 1) (by decide +kernel)
#print axioms bounded482

private def cert483 : Certificate := .bands [(2788,6767,1444),(6778,8552,644),(8563,12227,1324)]
theorem bounded483 : Bounded primes 10 4423 domain483 :=
  sound (cert := cert483) (fuel := 1) (by decide +kernel)
#print axioms bounded483

private def cert485 : Certificate := .bands [(2788,6407,1315),(6418,7396,354)]
theorem bounded485 : Bounded primes 10 4423 domain485 :=
  sound (cert := cert485) (fuel := 1) (by decide +kernel)
#print axioms bounded485

private def cert488 : Certificate := .bands [(7408,7607,71),(7621,10508,950),(10519,11222,233),(11233,12227,331)]
theorem bounded488 : Bounded primes 10 4423 domain488 :=
  sound (cert := cert488) (fuel := 1) (by decide +kernel)
#print axioms bounded488

private def cert489 : Certificate := .bands [(7408,8552,382),(8563,9979,468),(9991,10898,301),(10909,12227,434)]
theorem bounded489 : Bounded primes 10 4423 domain489 :=
  sound (cert := cert489) (fuel := 1) (by decide +kernel)
#print axioms bounded489

private def cert490 : Certificate := .bands [(7409,9244,606),(9257,9539,97),(9551,10966,466),(10979,12227,414)]
theorem bounded490 : Bounded primes 10 4423 domain490 :=
  sound (cert := cert490) (fuel := 1) (by decide +kernel)
#print axioms bounded490

private def cert491 : Certificate := .bands [(7408,9014,531),(9026,9473,149),(9484,9497,7),(9508,12227,895)]
theorem bounded491 : Bounded primes 10 4423 domain491 :=
  sound (cert := cert491) (fuel := 1) (by decide +kernel)
#print axioms bounded491

private def cert492 : Certificate := .bands [(7408,7937,178),(7948,12227,1406)]
theorem bounded492 : Bounded primes 10 4423 domain492 :=
  sound (cert := cert492) (fuel := 1) (by decide +kernel)
#print axioms bounded492

private def cert493 : Certificate := .bands [(7408,8761,448),(8773,12227,1137)]
theorem bounded493 : Bounded primes 10 4423 domain493 :=
  sound (cert := cert493) (fuel := 1) (by decide +kernel)
#print axioms bounded493

private def cert494 : Certificate := .bands [(7408,8599,394),(8611,9707,365),(9718,11131,464),(11146,12121,324),(12134,12227,37)]
theorem bounded494 : Bounded primes 10 4423 domain494 :=
  sound (cert := cert494) (fuel := 1) (by decide +kernel)
#print axioms bounded494

private def cert495 : Certificate := .bands [(7408,7706,101),(7717,8468,251),(8479,10694,729),(10706,10903,66),(10916,12227,435)]
theorem bounded495 : Bounded primes 10 4423 domain495 :=
  sound (cert := cert495) (fuel := 1) (by decide +kernel)
#print axioms bounded495

private def cert496 : Certificate := .bands [(7408,10511,1020),(10522,11867,449),(11878,12227,117)]
theorem bounded496 : Bounded primes 10 4423 domain496 :=
  sound (cert := cert496) (fuel := 1) (by decide +kernel)
#print axioms bounded496

private def cert497 : Certificate := .bands [(7408,7958,186),(7972,8237,90),(8248,8719,161),(8731,10379,543),(10391,12227,605)]
theorem bounded497 : Bounded primes 10 4423 domain497 :=
  sound (cert := cert497) (fuel := 1) (by decide +kernel)
#print axioms bounded497

private def cert498 : Certificate := .bands [(7408,8194,261),(8207,9917,568),(9928,11254,432),(11266,12059,263),(12071,12227,58)]
theorem bounded498 : Bounded primes 10 4423 domain498 :=
  sound (cert := cert498) (fuel := 1) (by decide +kernel)
#print axioms bounded498

private def cert499 : Certificate := .bands [(7408,7757,120),(7768,9182,470),(9193,9248,20),(9259,10862,526),(10873,11321,151),(11332,12227,296)]
theorem bounded499 : Bounded primes 10 4423 domain499 :=
  sound (cert := cert499) (fuel := 1) (by decide +kernel)
#print axioms bounded499

private def cert500 : Certificate := .bands [(7408,9644,742),(9656,10403,246),(10414,12227,596)]
theorem bounded500 : Bounded primes 10 4423 domain500 :=
  sound (cert := cert500) (fuel := 1) (by decide +kernel)
#print axioms bounded500

private def cert501 : Certificate := .bands [(7408,8012,202),(8023,8402,131),(8413,12227,1249)]
theorem bounded501 : Bounded primes 10 4423 domain501 :=
  sound (cert := cert501) (fuel := 1) (by decide +kernel)
#print axioms bounded501

private def cert502 : Certificate := .bands [(7408,7669,89),(7681,9211,508),(9223,12226,985)]
theorem bounded502 : Bounded primes 10 4423 domain502 :=
  sound (cert := cert502) (fuel := 1) (by decide +kernel)
#print axioms bounded502

private def cert503 : Certificate := .bands [(7408,8471,356),(8482,10337,609),(10349,11072,243),(11083,12227,378)]
theorem bounded503 : Bounded primes 10 4423 domain503 :=
  sound (cert := cert503) (fuel := 1) (by decide +kernel)
#print axioms bounded503

private def cert504 : Certificate := .bands [(7408,11327,1291),(11338,12017,228),(12028,12227,70)]
theorem bounded504 : Bounded primes 10 4423 domain504 :=
  sound (cert := cert504) (fuel := 1) (by decide +kernel)
#print axioms bounded504

private def cert505 : Certificate := .bands [(7408,8522,369),(8534,8867,112),(8878,9326,152),(9337,9536,71),(9547,9602,21),(9613,12227,859)]
theorem bounded505 : Bounded primes 10 4423 domain505 :=
  sound (cert := cert505) (fuel := 1) (by decide +kernel)
#print axioms bounded505

private def cert506 : Certificate := .bands [(7408,8131,240),(8143,10382,740),(10396,12227,605)]
theorem bounded506 : Bounded primes 10 4423 domain506 :=
  sound (cert := cert506) (fuel := 1) (by decide +kernel)
#print axioms bounded506

private def cert507 : Certificate := .bands [(7408,8198,264),(8209,9649,476),(9661,11257,523),(11269,12062,263),(12073,12227,57)]
theorem bounded507 : Bounded primes 10 4423 domain507 :=
  sound (cert := cert507) (fuel := 1) (by decide +kernel)
#print axioms bounded507

private def cert508 : Certificate := .bands [(7408,8597,394),(8608,10046,474),(10057,11834,587),(11846,12227,129)]
theorem bounded508 : Bounded primes 10 4423 domain508 :=
  sound (cert := cert508) (fuel := 1) (by decide +kernel)
#print axioms bounded508

private def cert509 : Certificate := .bands [(7408,9077,551),(9088,9722,213),(9733,12227,820)]
theorem bounded509 : Bounded primes 10 4423 domain509 :=
  sound (cert := cert509) (fuel := 1) (by decide +kernel)
#print axioms bounded509

private def cert511 : Certificate := .bands [(7408,7958,179),(7972,9077,351),(9088,11126,654),(11138,11834,225),(11846,12227,122)]
theorem bounded511 : Bounded primes 10 4423 domain511 :=
  sound (cert := cert511) (fuel := 1) (by decide +kernel)
#print axioms bounded511

private def cert512 : Certificate := .bands [(7408,8552,372),(8563,9326,243),(9341,9979,208),(9991,12227,711)]
theorem bounded512 : Bounded primes 10 4423 domain512 :=
  sound (cert := cert512) (fuel := 1) (by decide +kernel)
#print axioms bounded512

private def cert513 : Certificate := .bands [(7408,8522,359),(8534,10508,628),(10519,11222,227),(11233,12227,318)]
theorem bounded513 : Bounded primes 10 4423 domain513 :=
  sound (cert := cert513) (fuel := 1) (by decide +kernel)
#print axioms bounded513

private def cert514 : Certificate := .bands [(7408,7937,175),(7948,9917,629),(9928,11866,615),(11878,12059,55),(12071,12227,56)]
theorem bounded514 : Bounded primes 10 4423 domain514 :=
  sound (cert := cert514) (fuel := 1) (by decide +kernel)
#print axioms bounded514

private def cert515 : Certificate := .bands [(7408,7442,14),(7454,10046,824),(10057,11254,382),(11266,12227,310)]
theorem bounded515 : Bounded primes 10 4423 domain515 :=
  sound (cert := cert515) (fuel := 1) (by decide +kernel)
#print axioms bounded515

private def cert516 : Certificate := .bands [(7408,10202,894),(10214,10574,115),(10586,10757,59),(10771,12227,464)]
theorem bounded516 : Bounded primes 10 4423 domain516 :=
  sound (cert := cert516) (fuel := 1) (by decide +kernel)
#print axioms bounded516

private def cert517 : Certificate := .bands [(7408,8867,470),(8878,10382,482),(10396,12121,547),(12134,12227,34)]
theorem bounded517 : Bounded primes 10 4423 domain517 :=
  sound (cert := cert517) (fuel := 1) (by decide +kernel)
#print axioms bounded517

private def cert518 : Certificate := .bands [(7408,8402,323),(8413,9211,257),(9223,10693,469),(10706,12227,485)]
theorem bounded518 : Bounded primes 10 4423 domain518 :=
  sound (cert := cert518) (fuel := 1) (by decide +kernel)
#print axioms bounded518

private def cert519 : Certificate := .bands [(7408,8342,301),(8353,8468,43),(8479,9644,370),(9656,11813,690),(11824,12227,128)]
theorem bounded519 : Bounded primes 10 4423 domain519 :=
  sound (cert := cert519) (fuel := 1) (by decide +kernel)
#print axioms bounded519

private def cert520 : Certificate := .bands [(7408,9707,735),(9718,10294,186),(10306,11129,262),(11146,12227,347)]
theorem bounded520 : Bounded primes 10 4423 domain520 :=
  sound (cert := cert520) (fuel := 1) (by decide +kernel)
#print axioms bounded520

private def cert521 : Certificate := .bands [(7408,9244,590),(9257,9332,27),(9343,10511,371),(10522,12227,545)]
theorem bounded521 : Bounded primes 10 4423 domain521 :=
  sound (cert := cert521) (fuel := 1) (by decide +kernel)
#print axioms bounded521

private def cert522 : Certificate := .bands [(7408,7789,127),(7801,9029,393),(9041,11072,647),(11083,12227,367)]
theorem bounded522 : Bounded primes 10 4423 domain522 :=
  sound (cert := cert522) (fuel := 1) (by decide +kernel)
#print axioms bounded522

private def cert523 : Certificate := .bands [(7408,7757,116),(7768,8597,266),(8608,9182,187),(9193,11321,677),(11332,12062,235),(12073,12227,53)]
theorem bounded523 : Bounded primes 10 4423 domain523 :=
  sound (cert := cert523) (fuel := 1) (by decide +kernel)
#print axioms bounded523

private def cert524 : Certificate := .bands [(7408,11257,1225),(11272,12226,307)]
theorem bounded524 : Bounded primes 10 4423 domain524 :=
  sound (cert := cert524) (fuel := 1) (by decide +kernel)
#print axioms bounded524

private def cert525 : Certificate := .bands [(7408,7444,15),(7456,8194,241),(8207,10301,671),(10312,12227,604)]
theorem bounded525 : Bounded primes 10 4423 domain525 :=
  sound (cert := cert525) (fuel := 1) (by decide +kernel)
#print axioms bounded525

private def cert526 : Certificate := .bands [(7408,8131,235),(8143,8719,189),(8731,9649,296),(9661,10022,116),(10033,10204,59),(10216,10576,116),(10588,12227,522)]
theorem bounded526 : Bounded primes 10 4423 domain526 :=
  sound (cert := cert526) (fuel := 1) (by decide +kernel)
#print axioms bounded526

private def cert527 : Certificate := .bands [(7408,7669,89),(7682,8471,259),(8482,9497,323),(9508,12227,860)]
theorem bounded527 : Bounded primes 10 4423 domain527 :=
  sound (cert := cert527) (fuel := 1) (by decide +kernel)
#print axioms bounded527

private def cert528 : Certificate := .bands [(7408,8069,212),(8081,10862,888),(10873,11327,145),(11339,12227,284)]
theorem bounded528 : Bounded primes 10 4423 domain528 :=
  sound (cert := cert528) (fuel := 1) (by decide +kernel)
#print axioms bounded528

end Fleet687.Component.Case10
