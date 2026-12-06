import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert320 : Certificate := .cut 4142 (.bands [(2953,4142,406)]) (.residue 23 [.bands [(4153,7261,1021),(7274,7607,116),(7621,9602,654)],.bands [(4153,4622,160),(4633,6137,494),(6148,6872,245),(6883,7103,75),(7114,8483,448),(8494,8552,22),(8563,9602,346)],.bands [(4153,5399,415),(5413,5743,113),(5756,7817,674),(7828,9521,563),(9532,9539,5),(9551,9602,17)],.bands [(4153,6917,911),(6928,9497,843),(9508,9602,32)],.bands [(4153,8072,1286),(8083,9602,503)],.bands [(4153,6026,619),(6037,6346,106),(6359,7961,526),(7972,8761,260),(8773,9602,276)],.bands [(4153,5777,538),(5788,6602,271),(6613,6806,65),(6817,9602,913)],.cut 4877 (.bands [(4153,4877,245)]) (.residue 29 [.bands [(4891,5449,180),(5461,8488,957),(8501,9602,351)],.bands [(4891,5741,274),(5752,7016,405),(7027,9602,810)],.bands [(4891,6346,465),(6359,8552,695),(8564,9602,328)],.bands [(4891,5507,198),(5518,7103,507),(7118,8584,464),(8597,9158,181),(9169,9599,138)],.bands [(4891,5794,290),(5806,9602,1201)],.bands [(4891,4958,24),(4969,5249,92),(5261,6031,249),(6043,6872,266),(6883,7508,202),(7519,9602,655)],.bands [(4891,7628,873),(7639,7771,42),(7783,9248,464),(9263,9539,89),(9551,9602,17)],.bands [(4891,6407,482),(6418,7277,273),(7288,7396,38),(7408,8237,264),(8249,9602,430)],.bands [(4891,5777,286),(5788,9602,1203)],.bands [(4891,6557,530),(6568,7019,147),(7031,9602,811)],.bands [(4891,5743,274),(5756,6184,139),(6196,7457,404),(7468,8761,407),(8773,9602,264)],.bands [(4891,5867,313),(5878,5948,29),(5959,7223,399),(7234,8912,527),(8923,9602,217)],.bands [(4891,6241,427),(6254,9521,1035),(9532,9602,22)],.bands [(4891,4937,18),(4948,5399,147),(5413,7108,541),(7121,8587,463),(8599,9602,317)],.bands [(4891,8447,1124),(8458,9314,275),(9326,9602,88)],.bands [(4891,6767,598),(6778,6914,47),(6926,7607,220),(7621,8072,139),(8083,8597,166),(8608,8738,46),(8752,9554,257),(9566,9602,13)],.bands [(4891,7984,976),(7996,9602,512)],.bands [(4891,5087,63),(5099,5779,221),(5791,6971,379),(6982,7961,311),(7972,8132,52),(8143,8972,267),(8984,9602,195)],.bands [(4891,6947,656),(6959,7261,98),(7274,7292,8),(7303,8396,346),(8408,9602,382)],.bands [(4892,8279,1075),(8291,9497,383),(9508,9602,31)],.bands [(4891,6452,499),(6464,6802,111),(6814,8483,528),(8497,9602,351)],.bands [(4891,6077,379),(6088,6742,212),(6757,7817,335),(7828,9211,444),(9223,9602,118)],.residue 31 [.bands [(4891,5359,146),(5371,6256,269),(6268,8584,715),(8597,9602,309)],.bands [(4891,6509,499),(6521,7277,232),(7288,8552,390),(8564,9602,321)],.bands [(4891,5296,126),(5308,6971,513),(6983,8738,535),(8752,9602,265)],.bands [(4891,6662,547),(6673,8488,554),(8501,9602,341)],.bands [(4891,4958,23),(4969,5948,309),(5959,6137,54),(6151,6602,143),(6613,6914,96),(6926,9602,815)],.bands [(4891,6947,635),(6959,7963,308),(7978,9602,498)],.bands [(4891,5986,339),(5998,6077,26),(6088,9602,1074)],.bands [(4891,5237,110),(5248,5794,170),(5806,7628,562),(7639,8279,193),(8291,8399,37),(8413,9211,253),(9223,9521,93),(9532,9602,22)],.bands [(4891,5087,61),(5099,5552,141),(5563,5741,62),(5752,6977,377),(6988,7067,28),(7078,8807,528),(8818,9554,232),(9566,9602,12)],.bands [(4891,7103,684),(7118,7223,34),(7234,8342,338),(8353,9602,386)],.bands [(4891,5867,300),(5878,6421,172),(6434,6452,9),(6464,7817,416),(7828,7937,39),(7949,8587,195),(8599,9242,204),(9257,9602,104)],.bands [(4891,6511,501),(6527,9602,939)],.bands [(4891,7292,736),(7303,8597,394),(8608,9602,310)],.bands [(4891,5399,160),(5413,5777,113),(5788,6917,352),(6928,7016,29),(7027,7729,214),(7741,9154,435),(9167,9602,136)],.bands [(4891,4937,16),(4948,6053,344),(6064,6767,220),(6778,7261,147),(7274,7508,78),(7519,9602,635)],.bands [(4891,5249,113),(5261,5989,228),(6001,6949,294),(6961,8132,358),(8143,9602,450)],.bands [(4891,6241,416),(6254,9497,997),(9508,9602,31)],.bands [(4891,5743,267),(5756,6026,87),(6037,6802,241),(6814,8072,381),(8083,8912,255),(8923,9602,210)],.bands [(4891,6184,401),(6196,7607,436),(7621,9556,593),(9571,9602,12)],.bands [(4891,7108,683),(7121,8972,566),(8984,9248,86),(9263,9602,107)],.bands [(4891,5036,45),(5048,7706,816),(7717,9602,579)],.bands [(4891,7019,656),(7031,7208,57),(7219,8168,290),(8179,8447,85),(8458,8599,44),(8611,9602,310)],.bands [(4891,5321,135),(5332,5779,142),(5791,6557,234),(6568,6742,61),(6757,7732,300),(7747,9038,400),(9049,9158,37),(9169,9602,135)],.bands [(4891,6031,354),(6043,7457,433),(7468,9314,569),(9326,9599,85)],.bands [(4892,7396,767),(7408,7984,178),(7996,9602,495)],.bands [(4891,6806,590),(6817,8018,368),(8032,8483,142),(8497,9602,342)],.bands [(4891,5507,188),(5518,8761,993),(8773,9382,195),(9397,9413,7),(9424,9602,57)],.bands [(4891,5449,174),(5461,6872,435),(6883,7961,328),(7972,8891,284),(8902,9602,218)],.bands [(4891,5792,278),(5804,7771,604),(7783,8237,143),(8249,9602,418)],.bands [(4891,5234,108),(5246,6346,340),(6359,8396,623),(8408,9602,369)],.bands [(4891,6407,472),(6418,9539,956),(9551,9602,16)]],.bands [(4891,5792,289),(5804,6137,107),(6151,7706,496),(7717,9602,595)],.bands [(4891,6602,546),(6613,6917,102),(6928,8599,526),(8611,9602,316)],.bands [(4891,5296,130),(5308,8342,964),(8353,8807,141),(8818,9556,242),(9571,9602,12)],.bands [(4891,7963,974),(7978,9244,409),(9257,9602,107)],.bands [(4891,5359,152),(5371,6053,222),(6064,6256,58),(6268,6662,132),(6673,7736,339),(7747,8399,206),(8413,9602,377)],.bands [(4891,6026,362),(6037,6806,249),(6817,6949,44),(6961,9602,833)]]),.bands [(4153,5794,541),(5806,8584,915),(8597,9602,331)],.bands [(4153,4373,78),(4384,5087,232),(5099,8237,1033),(8249,9602,446)],.bands [(4153,4624,162),(4636,6746,695),(6757,6767,7),(6778,9602,925)],.bands [(4153,4352,71),(4363,6031,547),(6043,9554,1156),(9566,9599,13)],.bands [(4153,8447,1412),(8458,9602,378)],.bands [(4154,5297,381),(5308,7736,797),(7747,8402,217),(8413,8912,169),(8923,9602,227)],.bands [(4153,6241,687),(6254,7963,563),(7978,9211,411),(9223,9602,125)],.bands [(4153,5779,539),(5791,9602,1250)],.bands [(4153,4469,105),(4481,5507,342),(5518,5741,78),(5752,9602,1260)],.bands [(4153,4703,183),(4714,6914,725),(6926,9602,880)],.bands [(4153,6452,759),(6464,7277,266),(7288,7508,77),(7519,8132,200),(8143,8587,153),(8599,9602,330)],.bands [(4153,4294,51),(4306,4958,214),(4969,7396,799),(7408,9602,720)],.bands [(4153,4247,35),(4258,7628,1111),(7639,8597,314),(8608,9602,333)],.bands [(4153,4937,260),(4948,5792,283),(5804,6662,287),(6673,6802,45),(6814,9556,898),(9571,9602,12)],.bands [(4153,5948,596),(5959,6407,150),(6418,8342,630),(8353,9602,411)]])
theorem bounded320 : Bounded primes 10 4423 domain320 :=
  sound (cert := cert320) (fuel := 6) (by decide +kernel)
#print axioms bounded320

private def cert321 : Certificate := .bands [(2953,4622,574),(4633,8552,1344),(8563,9601,357)]
theorem bounded321 : Bounded primes 10 4423 domain321 :=
  sound (cert := cert321) (fuel := 1) (by decide +kernel)
#print axioms bounded321

private def cert322 : Certificate := .bands [(2956,6767,1310),(6778,9602,967)]
theorem bounded322 : Bounded primes 10 4423 domain322 :=
  sound (cert := cert322) (fuel := 1) (by decide +kernel)
#print axioms bounded322

private def cert323 : Certificate := .bands [(2953,5948,1028),(5959,8761,958),(8773,9602,290)]
theorem bounded323 : Bounded primes 10 4423 domain323 :=
  sound (cert := cert323) (fuel := 1) (by decide +kernel)
#print axioms bounded323

private def cert324 : Certificate := .bands [(2953,2972,9),(2983,2987,4),(2998,6917,1347),(6928,8402,508),(8413,9602,409)]
theorem bounded324 : Bounded primes 10 4423 domain324 :=
  sound (cert := cert324) (fuel := 1) (by decide +kernel)
#print axioms bounded324

private def cert325 : Certificate := .bands [(2953,5402,841),(5413,7396,679),(7408,7508,37),(7519,7967,157),(7978,8597,216),(8608,9602,346)]
theorem bounded325 : Bounded primes 10 4423 domain325 :=
  sound (cert := cert325) (fuel := 1) (by decide +kernel)
#print axioms bounded325

private def cert326 : Certificate := .bands [(2953,3803,293),(3814,5779,677),(5791,9602,1306)]
theorem bounded326 : Bounded primes 10 4423 domain326 :=
  sound (cert := cert326) (fuel := 1) (by decide +kernel)
#print axioms bounded326

private def cert327 : Certificate := .bands [(2953,6407,1186),(6418,7607,410),(7621,7817,69),(7828,9602,612)]
theorem bounded327 : Bounded primes 10 4423 domain327 :=
  sound (cert := cert327) (fuel := 1) (by decide +kernel)
#print axioms bounded327

private def cert328 : Certificate := .bands [(2953,3482,187),(3494,4036,191),(4051,4112,22),(4124,5744,561),(5756,6031,95),(6043,6602,196),(6613,7628,352),(7639,8483,293),(8494,9602,380)]
theorem bounded328 : Bounded primes 10 4423 domain328 :=
  sound (cert := cert328) (fuel := 1) (by decide +kernel)
#print axioms bounded328

private def cert329 : Certificate := .bands [(2953,4247,446),(4258,6241,684),(6254,9602,1148)]
theorem bounded329 : Bounded primes 10 4423 domain329 :=
  sound (cert := cert329) (fuel := 1) (by decide +kernel)
#print axioms bounded329

private def cert330 : Certificate := .bands [(2953,4624,577),(4636,4703,25),(4714,8237,1205),(8249,9602,472)]
theorem bounded330 : Bounded primes 10 4423 domain330 :=
  sound (cert := cert330) (fuel := 1) (by decide +kernel)
#print axioms bounded330

private def cert331 : Certificate := .bands [(2953,6452,1198),(6464,8447,681),(8458,9602,395)]
theorem bounded331 : Bounded primes 10 4423 domain331 :=
  sound (cert := cert331) (fuel := 1) (by decide +kernel)
#print axioms bounded331

private def cert332 : Certificate := .bands [(2953,6662,1272),(6673,9602,1006)]
theorem bounded332 : Bounded primes 10 4423 domain332 :=
  sound (cert := cert332) (fuel := 1) (by decide +kernel)
#print axioms bounded332

private def cert333 : Certificate := .bands [(9613,11134,554),(11146,12017,318),(12028,12227,75)]
theorem bounded333 : Bounded primes 10 4423 domain333 :=
  sound (cert := cert333) (fuel := 1) (by decide +kernel)
#print axioms bounded333

private def cert336 : Certificate := .bands [(2788,3092,106),(3103,5086,683),(5098,6871,611),(6883,10382,1204)]
theorem bounded336 : Bounded primes 10 4423 domain336 :=
  sound (cert := cert336) (fuel := 1) (by decide +kernel)
#print axioms bounded336

private def cert337 : Certificate := .bands [(2788,3869,372),(3881,5867,681),(5878,7067,412),(7078,9077,686),(9088,10382,449)]
theorem bounded337 : Bounded primes 10 4423 domain337 :=
  sound (cert := cert337) (fuel := 1) (by decide +kernel)
#print axioms bounded337

private def cert338 : Certificate := .bands [(2788,4079,444),(4091,4099,6),(4111,5297,409),(5309,7292,685),(7303,9497,754),(9508,10382,302)]
theorem bounded338 : Bounded primes 10 4423 domain338 :=
  sound (cert := cert338) (fuel := 1) (by decide +kernel)
#print axioms bounded338

private def cert339 : Certificate := .bands [(2788,5507,935),(5518,9329,1310),(9341,9707,130),(9718,9874,57),(9886,10382,172)]
theorem bounded339 : Bounded primes 10 4423 domain339 :=
  sound (cert := cert339) (fuel := 1) (by decide +kernel)
#print axioms bounded339

private def cert340 : Certificate := .bands [(2788,3722,323),(3733,3932,71),(3943,7652,1272),(7663,9521,640),(9532,10382,293)]
theorem bounded340 : Bounded primes 10 4423 domain340 :=
  sound (cert := cert340) (fuel := 1) (by decide +kernel)
#print axioms bounded340

private def cert341 : Certificate := .bands [(2788,5354,880),(5366,5758,138),(5771,8132,815),(8143,9917,610),(9928,10301,130),(10312,10382,27)]
theorem bounded341 : Bounded primes 10 4423 domain341 :=
  sound (cert := cert341) (fuel := 1) (by decide +kernel)
#print axioms bounded341

private def cert343 : Certificate := .bands [(2788,3554,267),(3566,4142,197)]
theorem bounded343 : Bounded primes 10 4423 domain343 :=
  sound (cert := cert343) (fuel := 1) (by decide +kernel)
#print axioms bounded343

private def cert345 : Certificate := .bands [(4153,4523,125),(4534,7262,898),(7274,7607,114),(7619,9839,735),(9851,10382,176)]
theorem bounded345 : Bounded primes 10 4423 domain345 :=
  sound (cert := cert345) (fuel := 1) (by decide +kernel)
#print axioms bounded345

private def cert346 : Certificate := .bands [(4153,4622,160),(4633,6137,492),(6148,6871,248),(6883,8552,547),(8563,9521,319),(9532,10382,280)]
theorem bounded346 : Bounded primes 10 4423 domain346 :=
  sound (cert := cert346) (fuel := 1) (by decide +kernel)
#print axioms bounded346

private def cert347 : Certificate := .bands [(4153,4691,181),(4702,5399,232),(5413,7652,738),(7664,9539,620),(9551,10232,223),(10243,10382,50)]
theorem bounded347 : Bounded primes 10 4423 domain347 :=
  sound (cert := cert347) (fuel := 1) (by decide +kernel)
#print axioms bounded347

private def cert348 : Certificate := .bands [(4153,6917,911),(6928,7544,207),(7556,9332,584),(9343,9497,53),(9508,10382,292)]
theorem bounded348 : Bounded primes 10 4423 domain348 :=
  sound (cert := cert348) (fuel := 1) (by decide +kernel)
#print axioms bounded348

private def cert349 : Certificate := .bands [(4153,5354,400),(5366,8072,892),(8083,8417,112),(8429,9979,512),(9991,10382,130)]
theorem bounded349 : Bounded primes 10 4423 domain349 :=
  sound (cert := cert349) (fuel := 1) (by decide +kernel)
#print axioms bounded349

private def cert350 : Certificate := .bands [(4153,6026,616),(6037,6346,107),(6359,7961,526),(7972,8761,264),(8773,10382,531)]
theorem bounded350 : Bounded primes 10 4423 domain350 :=
  sound (cert := cert350) (fuel := 1) (by decide +kernel)
#print axioms bounded350

private def cert351 : Certificate := .bands [(4153,4877,243),(4891,6602,565),(6613,6806,67),(6817,9707,951),(9718,10382,220)]
theorem bounded351 : Bounded primes 10 4423 domain351 :=
  sound (cert := cert351) (fuel := 1) (by decide +kernel)
#print axioms bounded351

private def cert352 : Certificate := .bands [(4153,5867,566),(5878,7292,470),(7303,9872,845),(9883,10048,55),(10061,10382,111)]
theorem bounded352 : Bounded primes 10 4423 domain352 :=
  sound (cert := cert352) (fuel := 1) (by decide +kernel)
#print axioms bounded352

private def cert353 : Certificate := .bands [(4153,5794,541),(5806,7067,420),(7078,10382,1085)]
theorem bounded353 : Bounded primes 10 4423 domain353 :=
  sound (cert := cert353) (fuel := 1) (by decide +kernel)
#print axioms bounded353

private def cert354 : Certificate := .bands [(4153,4372,78),(4384,5086,231),(5099,8237,1036),(8248,8927,225),(8938,10379,474)]
theorem bounded354 : Bounded primes 10 4423 domain354 :=
  sound (cert := cert354) (fuel := 1) (by decide +kernel)
#print axioms bounded354

private def cert355 : Certificate := .bands [(4153,4624,162),(4636,6053,469),(6064,6767,234),(6778,7223,150),(7234,9917,885),(9928,9941,7),(9952,10382,142)]
theorem bounded355 : Bounded primes 10 4423 domain355 :=
  sound (cert := cert355) (fuel := 1) (by decide +kernel)
#print axioms bounded355

private def cert356 : Certificate := .bands [(4153,4352,71),(4363,8447,1339),(8458,10382,634)]
theorem bounded356 : Bounded primes 10 4423 domain356 :=
  sound (cert := cert356) (fuel := 1) (by decide +kernel)
#print axioms bounded356

private def cert357 : Certificate := .bands [(4153,4261,41),(4273,5758,489),(5771,7547,587),(7558,10126,843),(10138,10382,86)]
theorem bounded357 : Bounded primes 10 4423 domain357 :=
  sound (cert := cert357) (fuel := 1) (by decide +kernel)
#print axioms bounded357

private def cert358 : Certificate := .bands [(4154,5297,380),(5309,8194,951),(8207,8401,66),(8413,8909,168),(8923,10382,481)]
theorem bounded358 : Bounded primes 10 4423 domain358 :=
  sound (cert := cert358) (fuel := 1) (by decide +kernel)
#print axioms bounded358

end Fleet687.Component.Case10
