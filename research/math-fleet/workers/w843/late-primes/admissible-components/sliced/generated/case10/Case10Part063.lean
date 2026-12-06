import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert1406 : Certificate := .bands [(2788,4663,592),(4678,5756,348),(5767,6992,394),(7003,7607,195)]
theorem bounded1406 : Bounded primes 10 4423 domain1406 :=
  sound (cert := cert1406) (fuel := 1) (by decide +kernel)
#print axioms bounded1406

private def cert1407 : Certificate := .cut 7394 (.residue 37 [.bands [(2788,5024,695),(5036,5468,136),(5479,5507,12),(5518,6806,399),(6817,7394,181)],.bands [(2788,3877,339),(3889,4661,240),(4673,4801,44),(4813,5359,172),(5371,6137,241),(6148,6767,193),(6778,7246,149),(7258,7394,46)],.bands [(2788,2881,33),(2894,5989,959),(6001,6841,260),(6854,7394,174)],.bands [(2788,4918,658),(4931,7394,765)],.bands [(2788,3139,111),(3151,4142,313),(4153,7394,1004)],.bands [(2788,4106,410),(4117,5399,400),(5413,6217,254),(6229,6992,239),(7003,7394,124)],.bands [(2788,6031,1002),(6043,6404,114),(6416,6586,55),(6599,7394,250)],.bands [(2788,5254,766),(5266,7331,640),(7342,7394,21)],.bands [(2788,4624,569),(4636,6179,484),(6191,6662,147),(6673,7214,172),(7226,7394,54)],.bands [(2788,4036,390),(4049,4958,285),(4969,6808,570),(6821,7067,77),(7078,7394,102)],.bands [(2788,4703,593),(4714,7394,830)],.bands [(2788,4663,581),(4678,7394,846)],.bands [(2788,3743,303),(3758,4262,158),(4273,5261,308),(5272,5297,10),(5308,5927,198),(5938,7394,451)],.bands [(2789,4594,566),(4607,5444,260),(5459,5672,70),(5683,6221,171),(6232,6481,79),(6493,7394,281)],.bands [(2788,3191,128),(3202,7298,1267),(7312,7394,30)],.bands [(2788,3932,358),(3943,4709,238),(4721,6407,523),(6418,6521,33),(6532,7394,271)],.bands [(2788,3491,218),(3502,7333,1185),(7346,7394,19)],.bands [(2788,3782,312),(3793,5972,675),(5983,7118,352),(7129,7394,88)],.bands [(2788,5822,941),(5833,7043,378),(7057,7394,109)],.bands [(2788,3049,85),(3061,4493,446),(4504,4601,33),(4616,6934,717),(6946,7394,142)],.bands [(2788,2867,30),(2878,3676,249),(3688,6452,855),(6463,7394,292)],.bands [(2788,2942,53),(2953,3749,250),(3761,3866,34),(3877,4309,137),(4322,6602,707),(6613,7394,246)],.bands [(2788,5674,894),(5689,7394,532)],.bands [(2788,5087,713),(5098,5531,138),(5543,5756,68),(5767,7394,506)],.bands [(2788,6533,1157),(6544,7394,270)],.bands [(2788,3683,282),(3694,7121,1056),(7132,7394,84)],.bands [(2788,4427,510),(4439,5974,478),(5986,7394,436)],.bands [(2788,3053,87),(3067,4496,446),(4507,7048,785),(7064,7394,106)],.bands [(2788,3169,123),(3181,4607,443),(4618,4799,57),(4811,7394,798)],.bands [(2788,3869,340),(3886,4982,344),(4993,5464,146),(5476,5792,101),(5804,7394,498)],.bands [(2788,2944,54),(2956,4313,424),(4324,7394,950)],.bands [(2788,3137,109),(3149,5354,686),(5366,6242,276),(6254,7393,354)],.bands [(2788,5758,922),(5771,6536,236),(6547,7394,267)],.bands [(2788,2986,66),(2998,6836,1185),(6847,6872,12),(6884,7394,163)],.bands [(2788,3947,363),(3959,4358,127),(4369,5282,284),(5293,7394,654)],.bands [(2788,3764,310),(3776,4244,147),(4258,7394,972)],.bands [(2788,4099,414),(4112,4429,101),(4441,4619,56),(4633,6284,513),(6296,7394,342)]]) (.bands [(7408,7607,69)])
theorem bounded1407 : Bounded primes 10 4423 domain1407 :=
  sound (cert := cert1407) (fuel := 3) (by decide +kernel)
#print axioms bounded1407

private def cert1408 : Certificate := .bands [(2788,3676,284),(3688,4142,145),(4153,6934,888),(6946,7607,212)]
theorem bounded1408 : Bounded primes 10 4423 domain1408 :=
  sound (cert := cert1408) (fuel := 1) (by decide +kernel)
#print axioms bounded1408

private def cert1409 : Certificate := .bands [(2788,5507,860),(5518,6533,323),(6544,7333,259),(7346,7607,89)]
theorem bounded1409 : Bounded primes 10 4423 domain1409 :=
  sound (cert := cert1409) (fuel := 1) (by decide +kernel)
#print axioms bounded1409

private def cert1410 : Certificate := .bands [(2788,4427,522),(4439,4799,116),(4811,4982,59),(4993,5354,116),(5366,6284,296),(6296,6872,189),(6884,7607,235)]
theorem bounded1410 : Bounded primes 10 4423 domain1410 :=
  sound (cert := cert1410) (fuel := 1) (by decide +kernel)
#print axioms bounded1410

private def cert1411 : Certificate := .bands [(2788,4703,604),(4714,6808,671),(6821,7559,241),(7571,7607,15)]
theorem bounded1411 : Bounded primes 10 4423 domain1411 :=
  sound (cert := cert1411) (fuel := 1) (by decide +kernel)
#print axioms bounded1411

private def cert1412 : Certificate := .bands [(2789,3743,307),(3758,7607,1225)]
theorem bounded1412 : Bounded primes 10 4423 domain1412 :=
  sound (cert := cert1412) (fuel := 1) (by decide +kernel)
#print axioms bounded1412

private def cert1413 : Certificate := .bands [(2788,2942,53),(2953,3683,235),(3694,5822,677),(5833,6407,187),(6418,7247,266),(7258,7607,116)]
theorem bounded1413 : Bounded primes 10 4423 domain1413 :=
  sound (cert := cert1413) (fuel := 1) (by decide +kernel)
#print axioms bounded1413

private def cert1414 : Certificate := .bands [(2788,5282,820),(5293,5927,213),(5938,7607,551)]
theorem bounded1414 : Bounded primes 10 4423 domain1414 :=
  sound (cert := cert1414) (fuel := 1) (by decide +kernel)
#print axioms bounded1414

private def cert1415 : Certificate := .bands [(2788,3169,129),(3181,4958,587),(4969,6407,474),(6418,7607,394)]
theorem bounded1415 : Bounded primes 10 4423 domain1415 :=
  sound (cert := cert1415) (fuel := 1) (by decide +kernel)
#print axioms bounded1415

private def cert1416 : Certificate := .bands [(2788,4142,465),(4153,5792,566),(5804,6806,348),(6817,7607,273)]
theorem bounded1416 : Bounded primes 10 4423 domain1416 :=
  sound (cert := cert1416) (fuel := 1) (by decide +kernel)
#print axioms bounded1416

private def cert1417 : Certificate := .bands [(2788,4622,635),(4633,7298,913),(7309,7606,106)]
theorem bounded1417 : Bounded primes 10 4423 domain1417 :=
  sound (cert := cert1417) (fuel := 1) (by decide +kernel)
#print axioms bounded1417

private def cert1418 : Certificate := .bands [(2788,2944,57),(2956,4106,396),(4117,6767,914),(6778,7067,101),(7078,7607,188)]
theorem bounded1418 : Bounded primes 10 4423 domain1418 :=
  sound (cert := cert1418) (fuel := 1) (by decide +kernel)
#print axioms bounded1418

private def cert1419 : Certificate := .residue 23 [.bands [(2788,2942,56),(2953,3008,22),(3019,6179,1041),(6191,6806,201),(6817,7607,266)],.bands [(2788,4622,607),(4633,5627,329),(5638,6872,410),(6883,7607,240)],.bands [(2788,4204,470),(4216,5402,393),(5413,7607,722)],.bands [(2788,2987,71),(2998,3677,226),(3688,4601,303),(4612,5567,316),(5578,7607,672)],.bands [(2788,3932,380),(3943,4666,242),(4678,7607,965)],.bands [(2789,5792,988),(5806,7037,410),(7048,7607,187)],.bands [(2788,4187,463),(4198,4373,61),(4384,6599,728),(6613,7564,319),(7576,7607,14)],.bands [(2788,3173,130),(3184,7607,1457)],.bands [(2788,4142,447),(4153,5822,548),(5833,7247,469),(7258,7607,121)],.bands [(2788,2944,57),(2956,3749,264),(3761,5087,436),(5098,6808,563),(6821,7607,263)],.bands [(2788,4624,607),(4636,6284,544),(6296,6767,157),(6778,7043,93),(7054,7607,186)],.bands [(2788,3137,119),(3148,4492,448),(4504,7607,1020)],.bands [(2788,4099,438),(4112,4603,165),(4616,5569,316),(5581,7298,564),(7309,7607,103)],.bands [(2788,2881,37),(2894,3869,324),(3881,5297,467),(5308,6404,364),(6416,7607,393)],.bands [(2788,4376,528),(4387,6242,609),(6254,6977,243),(6988,7607,207)],.bands [(2788,7067,1408),(7078,7607,178)],.bands [(2788,4772,655),(4783,5231,153),(5242,5507,92),(5518,5989,153),(6001,6707,237),(6718,7607,295)],.bands [(2788,4036,415),(4049,5464,468),(5476,7606,703)],.bands [(2788,4106,435),(4117,5024,301),(5036,6452,467),(6463,7607,382)],.bands [(2788,3326,181),(3337,3782,153),(3793,4496,234),(4507,5948,477),(5959,7396,475),(7408,7607,70)],.bands [(2788,4982,723),(4993,7561,845),(7573,7607,15)],.bands [(2788,6481,1216),(6493,7607,370)],.bands [(2788,3169,131),(3181,6407,1062),(6418,7607,393)]]
theorem bounded1419 : Bounded primes 10 4423 domain1419 :=
  sound (cert := cert1419) (fuel := 2) (by decide +kernel)
#print axioms bounded1419

private def cert1420 : Certificate := .bands [(2788,2987,69),(2998,3782,275),(3793,7607,1308)]
theorem bounded1420 : Bounded primes 10 4423 domain1420 :=
  sound (cert := cert1420) (fuel := 1) (by decide +kernel)
#print axioms bounded1420

private def cert1421 : Certificate := .bands [(2788,5402,899),(5413,5989,198),(6001,7396,484),(7408,7607,72)]
theorem bounded1421 : Bounded primes 10 4423 domain1421 :=
  sound (cert := cert1421) (fuel := 1) (by decide +kernel)
#print axioms bounded1421

private def cert1422 : Certificate := .bands [(2788,4493,590),(4504,7607,1065)]
theorem bounded1422 : Bounded primes 10 4423 domain1422 :=
  sound (cert := cert1422) (fuel := 1) (by decide +kernel)
#print axioms bounded1422

private def cert1423 : Certificate := .bands [(2788,5822,1042),(5833,6407,201),(6418,7607,411)]
theorem bounded1423 : Bounded primes 10 4423 domain1423 :=
  sound (cert := cert1423) (fuel := 1) (by decide +kernel)
#print axioms bounded1423

private def cert1424 : Certificate := .bands [(2789,4036,435),(4049,6602,875),(6613,7247,222),(7258,7607,123)]
theorem bounded1424 : Bounded primes 10 4423 domain1424 :=
  sound (cert := cert1424) (fuel := 1) (by decide +kernel)
#print axioms bounded1424

private def cert1425 : Certificate := .bands [(2788,3749,335),(3761,5464,586),(5476,6242,268),(6254,6808,192),(6821,7607,272)]
theorem bounded1425 : Bounded primes 10 4423 domain1425 :=
  sound (cert := cert1425) (fuel := 1) (by decide +kernel)
#print axioms bounded1425

private def cert1426 : Certificate := .bands [(2788,3677,309),(3688,4624,325),(4636,5024,137),(5036,7607,882)]
theorem bounded1426 : Bounded primes 10 4423 domain1426 :=
  sound (cert := cert1426) (fuel := 1) (by decide +kernel)
#print axioms bounded1426

private def cert1427 : Certificate := .bands [(2788,6452,1257),(6463,7607,396)]
theorem bounded1427 : Bounded primes 10 4423 domain1427 :=
  sound (cert := cert1427) (fuel := 1) (by decide +kernel)
#print axioms bounded1427

private def cert1428 : Certificate := .bands [(2788,2942,58),(2953,4666,588),(4678,7043,817),(7054,7607,193)]
theorem bounded1428 : Bounded primes 10 4423 domain1428 :=
  sound (cert := cert1428) (fuel := 1) (by decide +kernel)
#print axioms bounded1428

private def cert1429 : Certificate := .bands [(7619,8597,354),(8608,12227,1315)]
theorem bounded1429 : Bounded primes 10 4423 domain1429 :=
  sound (cert := cert1429) (fuel := 1) (by decide +kernel)
#print axioms bounded1429

private def cert1430 : Certificate := .bands [(2788,6452,1324),(6463,8237,644),(8248,12227,1444)]
theorem bounded1430 : Bounded primes 10 4423 domain1430 :=
  sound (cert := cert1430) (fuel := 1) (by decide +kernel)
#print axioms bounded1430

private def cert1431 : Certificate := .bands [(2788,5297,910),(5308,9497,1518),(9508,12227,986)]
theorem bounded1431 : Bounded primes 10 4423 domain1431 :=
  sound (cert := cert1431) (fuel := 1) (by decide +kernel)
#print axioms bounded1431

private def cert1433 : Certificate := .bands [(12238,15482,1178),(15493,15842,128),(15853,17792,706)]
theorem bounded1433 : Bounded primes 10 4423 domain1433 :=
  sound (cert := cert1433) (fuel := 1) (by decide +kernel)
#print axioms bounded1433

private def cert1434 : Certificate := .bands [(12238,13697,530),(13708,14327,227),(14338,16909,933),(16921,17792,317)]
theorem bounded1434 : Bounded primes 10 4423 domain1434 :=
  sound (cert := cert1434) (fuel := 1) (by decide +kernel)
#print axioms bounded1434

private def cert1435 : Certificate := .bands [(12238,13172,340),(13183,14957,647),(14968,17792,1022)]
theorem bounded1435 : Bounded primes 10 4423 domain1435 :=
  sound (cert := cert1435) (fuel := 1) (by decide +kernel)
#print axioms bounded1435

private def cert1437 : Certificate := .bands [(12238,12269,15),(12281,14603,799),(14614,16847,769),(16858,17792,324)]
theorem bounded1437 : Bounded primes 10 4423 domain1437 :=
  sound (cert := cert1437) (fuel := 1) (by decide +kernel)
#print axioms bounded1437

private def cert1438 : Certificate := .bands [(12238,15062,966),(15073,15383,114),(15394,17792,823)]
theorem bounded1438 : Bounded primes 10 4423 domain1438 :=
  sound (cert := cert1438) (fuel := 1) (by decide +kernel)
#print axioms bounded1438

private def cert1439 : Certificate := .bands [(12239,15482,1116),(15493,17792,786)]
theorem bounded1439 : Bounded primes 10 4423 domain1439 :=
  sound (cert := cert1439) (fuel := 1) (by decide +kernel)
#print axioms bounded1439

private def cert1440 : Certificate := .bands [(12238,15023,958),(15034,15878,293),(15889,17687,620),(17698,17792,35)]
theorem bounded1440 : Bounded primes 10 4423 domain1440 :=
  sound (cert := cert1440) (fuel := 1) (by decide +kernel)
#print axioms bounded1440

private def cert1441 : Certificate := .bands [(12238,13109,306),(13121,13697,196),(13708,15692,683),(15703,16487,274),(16498,17792,444)]
theorem bounded1441 : Bounded primes 10 4423 domain1441 :=
  sound (cert := cert1441) (fuel := 1) (by decide +kernel)
#print axioms bounded1441

private def cert1442 : Certificate := .cut 12692 (.bands [(12238,12692,160)]) (.cut 17327 (.residue 23 [.bands [(12703,15332,866),(15343,17327,648)],.bands [(12703,14117,467),(14128,17327,1052)],.bands [(12703,13037,115),(13049,13379,111),(13393,16967,1174),(16979,17063,30),(17074,17327,85)],.bands [(12703,12812,40),(12823,14327,491),(14338,15062,240),(15073,16741,553),(16754,17327,192)],.bands [(12703,13109,136),(13121,13592,158),(13604,15019,465),(15032,15383,121),(15394,17327,635)],.bands [(12703,16487,1243),(16498,17203,234),(17216,17327,39)],.bands [(12703,13339,216),(13352,13847,163),(13859,14057,68),(14068,14603,177),(14614,17327,893)],.bands [(12704,13088,131),(13099,14537,469),(14548,14702,53),(14713,17327,862)],.bands [(12703,13802,364),(13813,15482,550),(15493,17324,601)],.bands [(12703,16171,1139),(16183,17327,377)],.bands [(12703,13322,209),(13333,17327,1308)],.bands [(12703,13831,374),(13843,14999,384),(15011,16427,466),(16438,16909,158),(16921,17327,136)],.bands [(12703,12814,42),(12827,13346,172),(13357,14957,527),(14968,15692,242),(15703,16384,225),(16396,17327,305)],.bands [(12703,12886,63),(12898,15023,698),(15038,16637,528),(16648,17327,225)],.bands [(12703,15902,1050),(15913,17327,467)],.bands [(12703,14059,446),(14071,14687,204),(14698,17327,865)],.bands [(12703,14704,656),(14717,17327,860)],.bands [(12703,15878,1044),(15892,16847,316),(16859,17327,156)],.bands [(12703,13697,327),(13708,14177,158),(14188,16112,640),(16123,17327,391)],.bands [(12703,14986,754),(14998,15032,10),(15044,17327,755)],.bands [(12703,13907,391),(13918,14363,153),(14374,15842,488),(15853,16322,157),(16333,17327,329)],.bands [(12703,13171,157),(13183,14138,316),(14149,14596,149),(14611,17327,894)],.bands [(12703,15586,950),(15599,17327,567)]]) (.bands [(17338,17792,158)]))
theorem bounded1442 : Bounded primes 10 4423 domain1442 :=
  sound (cert := cert1442) (fuel := 4) (by decide +kernel)
#print axioms bounded1442

private def cert1443 : Certificate := .bands [(12238,14327,722),(14338,16322,683),(16333,16909,197),(16921,17063,54),(17074,17792,251)]
theorem bounded1443 : Bounded primes 10 4423 domain1443 :=
  sound (cert := cert1443) (fuel := 1) (by decide +kernel)
#print axioms bounded1443

private def cert1445 : Certificate := .bands [(12238,12332,34)]
theorem bounded1445 : Bounded primes 10 4423 domain1445 :=
  sound (cert := cert1445) (fuel := 1) (by decide +kernel)
#print axioms bounded1445

end Fleet687.Component.Case10
