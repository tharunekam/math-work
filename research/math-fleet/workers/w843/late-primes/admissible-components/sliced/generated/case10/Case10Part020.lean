import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert371 : Certificate := .cut 9137 (.residue 31 [.bands [(4531,5354,254),(5366,8614,1001),(8626,9076,142),(9089,9137,19)],.bands [(4531,7067,783),(7078,7376,90),(7387,8552,363),(8564,9137,180)],.bands [(4531,5297,235),(5309,6661,417),(6673,7313,198),(7324,7439,36),(7451,9137,527)],.bands [(4531,8681,1275),(8692,9137,144)],.bands [(4531,4958,135),(4969,5948,307),(5959,6137,54),(6148,6602,144),(6613,6914,95),(6926,7652,229),(7666,9137,455)],.bands [(4534,4622,29),(4633,5762,352),(5773,6476,220),(6488,7162,212),(7174,7963,243),(7976,8927,296),(8938,9137,64)],.bands [(4531,6353,563),(6364,8527,667),(8539,9137,188)],.bands [(4531,5794,389),(5806,8401,802),(8413,9137,224)],.bands [(4531,4997,146),(5008,5086,26),(5099,9137,1243)],.bands [(4531,7223,830),(7234,8342,342),(8353,9137,242)],.bands [(4531,5024,154),(5039,6452,440),(6463,8588,654),(8599,9137,169)],.bands [(4531,7232,833),(7243,7442,62),(7453,9137,520)],.bands [(4531,8597,1249),(8608,9137,169)],.bands [(4531,4691,51),(4702,5399,218),(5413,5867,141),(5878,6917,323),(6928,7166,77),(7177,7292,36),(7303,8656,421),(8669,9137,146)],.bands [(4531,4624,32),(4636,4936,95),(4948,6053,345),(6068,6767,217),(6778,7262,150),(7274,7544,90),(7556,8531,300),(8542,9137,188)],.bands [(4531,4877,111),(4892,5339,141),(5353,8132,855),(8143,8873,230),(8884,9137,79)],.bands [(4531,5438,282),(5449,6242,248),(6254,9137,887)],.bands [(4531,5777,385),(5791,6026,76),(6037,6803,241),(6814,6989,55),(7001,8072,332),(8083,8194,39),(8207,8909,219),(8923,9137,67)],.bands [(4531,4789,85),(4801,7607,862),(7619,9137,472)],.bands [(4531,5132,187),(5143,7576,754),(7589,9137,476)],.bands [(4531,5567,320),(5578,5689,37),(5701,7426,531),(7438,8446,318),(8458,9137,209)],.bands [(4531,6932,738),(6943,8417,456),(8429,9137,219)],.bands [(4531,6557,627),(6568,8384,565),(8396,9137,228)],.bands [(4531,6059,471),(6074,7547,460),(7558,7922,111),(7933,8264,107),(8276,9136,265)],.bands [(4531,5441,282),(5452,7396,599),(7408,9137,535)],.bands [(4531,4882,113),(4894,6092,367),(6103,6806,218),(6817,7831,314),(7844,9137,402)],.bands [(4531,5507,300),(5519,6529,317),(6541,6992,141),(7003,7649,199),(7661,8761,342),(8773,9137,117)],.bands [(4531,4792,86),(4804,5758,293),(5771,6376,190),(6389,6871,151),(6883,7961,330),(7972,9137,363)],.bands [(4531,5134,185),(5146,5792,201),(5804,6473,215),(6484,7741,387),(7753,8237,154),(8248,9137,274)],.bands [(4531,5569,323),(5582,6346,240),(6361,9137,854)],.bands [(4531,6407,579),(6418,6934,159),(6946,8363,440),(8374,9137,234)]]) (.bands [(9148,10301,367),(10312,10382,26)])
theorem bounded371 : Bounded primes 10 4423 domain371 :=
  sound (cert := cert371) (fuel := 3) (by decide +kernel)
#print axioms bounded371

private def cert372 : Certificate := .bands [(4531,6473,615),(6484,9602,993),(9613,10382,244)]
theorem bounded372 : Bounded primes 10 4423 domain372 :=
  sound (cert := cert372) (fuel := 1) (by decide +kernel)
#print axioms bounded372

private def cert373 : Certificate := .bands [(4531,4877,114),(4892,8761,1232),(8773,9979,381),(9991,10382,131)]
theorem bounded373 : Bounded primes 10 4423 domain373 :=
  sound (cert := cert373) (fuel := 1) (by decide +kernel)
#print axioms bounded373

private def cert374 : Certificate := .bands [(4531,4997,150),(5008,5948,304),(5959,7223,401),(7234,7922,221),(7933,8909,315),(8923,9521,191),(9532,10126,188),(10138,10382,83)]
theorem bounded374 : Bounded primes 10 4423 domain374 :=
  sound (cert := cert374) (fuel := 1) (by decide +kernel)
#print axioms bounded374

private def cert375 : Certificate := .bands [(4531,5779,401),(5791,6242,146),(6254,6934,216),(6946,8417,472),(8429,8681,82),(8692,10382,537)]
theorem bounded375 : Bounded primes 10 4423 domain375 :=
  sound (cert := cert375) (fuel := 1) (by decide +kernel)
#print axioms bounded375

private def cert376 : Certificate := .bands [(4531,4622,33),(4633,4936,99),(4948,5399,145),(5413,7232,579),(7243,7376,44),(7387,8447,343),(8458,8588,43),(8599,9839,395),(9851,10382,169)]
theorem bounded376 : Bounded primes 10 4423 domain376 :=
  sound (cert := cert376) (fuel := 1) (by decide +kernel)
#print axioms bounded376

private def cert377 : Certificate := .bands [(4531,5867,423),(5878,7577,543),(7589,9872,727),(9883,10046,53),(10058,10382,109)]
theorem bounded377 : Bounded primes 10 4423 domain377 :=
  sound (cert := cert377) (fuel := 1) (by decide +kernel)
#print axioms bounded377

private def cert378 : Certificate := .bands [(4531,5024,160),(5039,6767,554),(6778,6914,45),(6926,7607,221),(7619,8072,146),(8083,8597,167),(8608,10382,566)]
theorem bounded378 : Bounded primes 10 4423 domain378 :=
  sound (cert := cert378) (fuel := 1) (by decide +kernel)
#print axioms bounded378

private def cert379 : Certificate := .bands [(4531,4793,89),(4804,7547,870),(7558,10382,897)]
theorem bounded379 : Bounded primes 10 4423 domain379 :=
  sound (cert := cert379) (fuel := 1) (by decide +kernel)
#print axioms bounded379

private def cert380 : Certificate := .bands [(4531,5086,175),(5099,6476,443),(6488,7961,470),(7972,8132,55),(8143,8363,75),(8374,10382,637)]
theorem bounded380 : Bounded primes 10 4423 domain380 :=
  sound (cert := cert380) (fuel := 1) (by decide +kernel)
#print axioms bounded380

private def cert381 : Certificate := .bands [(4531,5438,291),(5449,7262,575),(7274,7439,56),(7451,10382,934)]
theorem bounded381 : Bounded primes 10 4423 domain381 :=
  sound (cert := cert381) (fuel := 1) (by decide +kernel)
#print axioms bounded381

private def cert382 : Certificate := .bands [(4531,7292,876),(7303,9497,701),(9508,10106,191),(10117,10337,75),(10349,10382,12)]
theorem bounded382 : Bounded primes 10 4423 domain382 :=
  sound (cert := cert382) (fuel := 1) (by decide +kernel)
#print axioms bounded382

private def cert383 : Certificate := .bands [(4531,4882,116),(4894,5758,277),(5771,6452,219),(6463,6803,112),(6814,8656,589),(8669,10382,545)]
theorem bounded383 : Bounded primes 10 4423 domain383 :=
  sound (cert := cert383) (fuel := 1) (by decide +kernel)
#print axioms bounded383

private def cert384 : Certificate := .cut 9211 (.residue 31 [.bands [(4531,5354,254),(5366,9076,1142),(9089,9211,41)],.bands [(4531,7067,780),(7078,7376,91),(7388,8552,365),(8563,9211,202)],.bands [(4531,5297,235),(5309,6661,415),(6673,7439,234),(7451,9211,552)],.bands [(4531,6077,474),(6088,8681,803),(8693,9211,164)],.bands [(4531,4772,79),(4783,5948,361),(5959,6137,53),(6148,6602,143),(6613,6914,94),(6926,7652,227),(7664,9209,481)],.bands [(4534,4622,29),(4633,5762,353),(5773,6476,217),(6491,7963,455),(7976,8927,298),(8938,9211,87)],.bands [(4531,5612,335),(5623,7037,436),(7048,9211,670)],.bands [(4531,5794,389),(5806,8401,801),(8413,9211,247)],.bands [(4531,4997,146),(5008,5086,25),(5099,9211,1268)],.bands [(4531,7223,827),(7234,8342,346),(8353,9211,265)],.bands [(4531,5024,153),(5039,6452,438),(6463,7379,284),(7391,8588,374),(8599,9211,191)],.bands [(4531,7232,827),(7243,7442,64),(7453,7786,106),(7801,7817,8),(7828,9211,432)],.bands [(4531,8597,1249),(8608,9211,191)],.bands [(4531,4691,51),(4702,5399,218),(5413,5867,140),(5878,6829,294),(6841,6917,27),(6928,7292,113),(7303,8656,425),(8669,8683,6),(8696,9211,162)],.bands [(4531,4624,32),(4636,4936,93),(4948,6052,346),(6068,6767,217),(6779,7262,149),(7274,7544,91),(7556,9211,513)],.bands [(4531,4877,110),(4892,8132,996),(8143,9211,335)],.bands [(4531,4568,15),(4579,5438,268),(5449,6242,244),(6254,9211,913)],.bands [(4531,4999,147),(5011,5779,240),(5791,6026,74),(6037,6803,240),(6814,8072,386),(8084,8194,40),(8207,8566,114),(8578,8909,107),(8923,9211,89)],.bands [(4531,7607,946),(7621,9211,497)],.bands [(4531,4601,24),(4612,7208,800),(7219,7577,114),(7589,9211,501)],.bands [(4531,8447,1207),(8458,9211,234)],.bands [(4531,6833,704),(6844,6932,30),(6943,8417,460),(8429,9161,226),(9172,9211,16)],.bands [(4531,6341,559),(6353,9211,885)],.bands [(4531,6059,470),(6074,6247,58),(6262,7547,401),(7558,7922,110),(7933,9211,399)],.bands [(4531,5441,284),(5452,6686,379),(6697,7396,217),(7408,9211,562)],.bands [(4531,4882,111),(4894,5783,277),(5794,5816,8),(5827,6746,281),(6757,6806,20),(6817,9211,743)],.bands [(4531,4919,121),(4931,5507,179),(5518,7649,654),(7661,8761,346),(8773,8914,49),(8926,9211,90)],.bands [(4531,4793,85),(4804,5758,293),(5771,6376,187),(6388,6871,151),(6883,7211,105),(7222,7961,226),(7972,9211,387)],.bands [(4531,5791,387),(5804,6473,211),(6484,8237,544),(8248,9211,298)],.bands [(4531,6346,559),(6359,9137,858),(9148,9211,24)],.bands [(4531,6407,577),(6418,6934,159),(6946,8363,442),(8374,9211,259)]]) (.bands [(9223,9644,136),(9656,10382,233)])
theorem bounded384 : Bounded primes 10 4423 domain384 :=
  sound (cert := cert384) (fuel := 3) (by decide +kernel)
#print axioms bounded384

private def cert385 : Certificate := .bands [(4531,4624,34),(4636,7067,774),(7078,10382,1047)]
theorem bounded385 : Bounded primes 10 4423 domain385 :=
  sound (cert := cert385) (fuel := 1) (by decide +kernel)
#print axioms bounded385

private def cert386 : Certificate := .bands [(4531,5792,402),(5804,6137,106),(6148,8194,656),(8207,9329,356),(9341,9874,174),(9887,10382,160)]
theorem bounded386 : Bounded primes 10 4423 domain386 :=
  sound (cert := cert386) (fuel := 1) (by decide +kernel)
#print axioms bounded386

private def cert387 : Certificate := .bands [(4531,6602,660),(6613,6917,99),(6928,10048,990),(10061,10382,108)]
theorem bounded387 : Bounded primes 10 4423 domain387 :=
  sound (cert := cert387) (fuel := 1) (by decide +kernel)
#print axioms bounded387

private def cert388 : Certificate := .bands [(4531,4691,52),(4702,5297,192),(5309,7649,744),(7661,8342,224),(8353,9557,381),(9571,10382,260)]
theorem bounded388 : Bounded primes 10 4423 domain388 :=
  sound (cert := cert388) (fuel := 1) (by decide +kernel)
#print axioms bounded388

private def cert389 : Certificate := .bands [(4531,5441,289),(5452,6661,385),(6673,7963,413),(7976,9707,553),(9718,10382,211)]
theorem bounded389 : Bounded primes 10 4423 domain389 :=
  sound (cert := cert389) (fuel := 1) (by decide +kernel)
#print axioms bounded389

private def cert390 : Certificate := .bands [(4531,5354,265),(5366,6053,222),(6068,7442,434),(7453,8401,309),(8413,10382,626)]
theorem bounded390 : Bounded primes 10 4423 domain390 :=
  sound (cert := cert390) (fuel := 1) (by decide +kernel)
#print axioms bounded390

private def cert391 : Certificate := .bands [(4531,6026,475),(6037,6806,250),(6817,9649,898),(9661,9941,92),(9952,10382,138)]
theorem bounded391 : Bounded primes 10 4423 domain391 :=
  sound (cert := cert391) (fuel := 1) (by decide +kernel)
#print axioms bounded391

private def cert392 : Certificate := .bands [(4153,5507,450),(5518,7649,699),(7661,9874,734),(9887,10337,152),(10349,10382,12)]
theorem bounded392 : Bounded primes 10 4423 domain392 :=
  sound (cert := cert392) (fuel := 1) (by decide +kernel)
#print axioms bounded392

private def cert393 : Certificate := .bands [(4153,6914,908),(6926,9329,793),(9341,9602,91),(9613,10382,254)]
theorem bounded393 : Bounded primes 10 4423 domain393 :=
  sound (cert := cert393) (fuel := 1) (by decide +kernel)
#print axioms bounded393

private def cert394 : Certificate := .bands [(4153,6452,760),(6463,8132,549),(8143,8588,151),(8599,10382,586)]
theorem bounded394 : Bounded primes 10 4423 domain394 :=
  sound (cert := cert394) (fuel := 1) (by decide +kernel)
#print axioms bounded394

private def cert395 : Certificate := .bands [(4153,7376,1058),(7387,7396,6),(7408,10382,979)]
theorem bounded395 : Bounded primes 10 4423 domain395 :=
  sound (cert := cert395) (fuel := 1) (by decide +kernel)
#print axioms bounded395

private def cert396 : Certificate := .bands [(4153,6662,827),(6673,8363,561),(8374,8597,71),(8608,10046,477),(10058,10382,111)]
theorem bounded396 : Bounded primes 10 4423 domain396 :=
  sound (cert := cert396) (fuel := 1) (by decide +kernel)
#print axioms bounded396

private def cert397 : Certificate := .bands [(4153,4937,262),(4948,5762,270),(5773,5792,9),(5804,6803,335),(6814,9077,743),(9089,9557,158),(9571,10382,271)]
theorem bounded397 : Bounded primes 10 4423 domain397 :=
  sound (cert := cert397) (fuel := 1) (by decide +kernel)
#print axioms bounded397

private def cert398 : Certificate := .bands [(4153,5948,594),(5959,6407,151),(6418,8342,636),(8353,10301,641),(10312,10382,25)]
theorem bounded398 : Bounded primes 10 4423 domain398 :=
  sound (cert := cert398) (fuel := 1) (by decide +kernel)
#print axioms bounded398

private def cert399 : Certificate := .bands [(2788,4622,631),(4633,7376,940),(7387,8552,404),(8563,10382,622)]
theorem bounded399 : Bounded primes 10 4423 domain399 :=
  sound (cert := cert399) (fuel := 1) (by decide +kernel)
#print axioms bounded399

private def cert400 : Certificate := .bands [(2788,2944,56),(2956,6767,1309),(6778,10379,1235)]
theorem bounded400 : Bounded primes 10 4423 domain400 :=
  sound (cert := cert400) (fuel := 1) (by decide +kernel)
#print axioms bounded400

private def cert401 : Certificate := .bands [(2788,3008,80),(3019,5794,949),(5806,8761,1019),(8773,10382,554)]
theorem bounded401 : Bounded primes 10 4423 domain401 :=
  sound (cert := cert401) (fuel := 1) (by decide +kernel)
#print axioms bounded401

private def cert403 : Certificate := .bands [(2788,2987,68)]
theorem bounded403 : Bounded primes 10 4423 domain403 :=
  sound (cert := cert403) (fuel := 1) (by decide +kernel)
#print axioms bounded403

private def cert406 : Certificate := .bands [(2998,3257,88),(3271,4112,280),(4124,5191,358),(5204,7607,787),(7619,8401,260)]
theorem bounded406 : Bounded primes 10 4423 domain406 :=
  sound (cert := cert406) (fuel := 1) (by decide +kernel)
#print axioms bounded406

private def cert407 : Certificate := .bands [(2998,4622,540),(4633,6871,736),(6883,7354,154),(7366,8401,345)]
theorem bounded407 : Bounded primes 10 4423 domain407 :=
  sound (cert := cert407) (fuel := 1) (by decide +kernel)
#print axioms bounded407

private def cert408 : Certificate := .bands [(2998,3722,247),(3733,4922,394),(4933,5402,153),(5413,7652,736),(7663,8401,246)]
theorem bounded408 : Bounded primes 10 4423 domain408 :=
  sound (cert := cert408) (fuel := 1) (by decide +kernel)
#print axioms bounded408

end Fleet687.Component.Case10
