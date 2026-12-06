import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert702 : Certificate := .residue 53 [.bands [(6596,7729,325),(7747,8629,248),(8641,9962,374),(9974,10697,196),(10708,11057,103)],.bands [(6596,8741,608),(8753,9326,162),(9337,10172,233),(10183,11057,246)],.bands [(6596,8102,429),(8116,8584,135),(8597,10862,630),(10873,10966,29),(10981,11057,23)],.bands [(6596,7261,191),(7274,9587,647),(9598,10382,221),(10393,11057,188)],.bands [(6596,6836,73),(6847,7894,296),(7906,9803,531),(9817,11057,347)],.bands [(6596,7526,269),(7537,7844,87),(7856,9062,338),(9073,10489,393),(10501,10649,43),(10664,11057,115)],.bands [(6596,7367,226),(7379,9649,628),(9661,10547,247),(10558,11057,147)],.bands [(6596,8432,520),(8443,9014,166),(9026,10442,393),(10453,11057,172)],.bands [(6596,8746,608),(8758,9439,191),(9452,11057,451)],.bands [(6596,7738,329),(7751,8168,119),(8179,9329,325),(9341,11057,477)],.bands [(6596,7583,287),(7594,8912,369),(8924,9173,71),(9188,9227,13),(9239,9964,206),(9976,10019,14),(10034,11057,288)],.bands [(6596,8588,564),(8599,8804,60),(8816,10394,442),(10408,11057,183)],.bands [(6596,8066,419),(8077,8966,253),(8977,9809,233),(9824,9917,30),(9928,11057,312)],.bands [(6596,7264,193),(7277,7957,196),(7972,8597,173),(8608,9707,310),(9718,10924,340),(10936,11057,36)],.bands [(6596,8488,538),(8501,10502,556),(10513,11057,155)],.bands [(6596,9497,814),(9509,9602,27),(9613,11057,408)],.bands [(6596,9017,685),(9028,11057,561)],.bands [(6596,6899,94),(6913,8171,354),(8182,9287,313),(9298,10027,205),(10042,11057,281)],.bands [(6596,9442,802),(9454,11057,450)],.bands [(6596,9179,727),(9193,10508,363),(10522,11057,154)],.bands [(6596,8914,660),(8927,8969,15),(8986,10399,389),(10412,11057,185)],.bands [(6596,6746,46),(6761,7382,182),(7393,8068,192),(8083,9134,296),(9146,9344,56),(9356,10084,206),(10096,11057,270)],.bands [(6596,7652,305),(7663,7963,87),(7976,8599,174),(8612,11057,682)],.bands [(6596,7543,276),(7556,8761,337),(8773,9874,310),(9887,10886,282),(10897,11057,44)],.bands [(6598,6803,63),(6817,7757,267),(7768,8552,224),(8563,8654,27),(8669,9454,220),(9467,11057,447)],.bands [(6596,7123,160),(7136,10034,808),(10046,10832,220),(10844,11057,62)],.bands [(6596,6697,34),(6709,9557,795),(9571,11057,417)],.bands [(6596,7067,140),(7078,7706,179),(7717,11057,926)],.bands [(6596,8132,437),(8147,8236,26),(8248,10198,548),(10211,10357,46),(10369,11057,192)],.bands [(6596,7232,189),(7246,8026,223),(8038,8977,265),(8989,9881,248),(9892,10574,186),(10586,11057,140)],.bands [(6596,6752,47),(6763,8663,539),(8674,9137,135),(9148,11057,527)],.bands [(6596,7817,352),(7831,7922,29),(7933,9248,368),(9259,11057,500)],.bands [(6596,7181,173),(7192,7712,147),(7723,9407,469),(9418,10523,305),(10534,10837,92),(10849,10888,16),(10904,11057,43)],.bands [(6596,6808,64),(6821,7769,270),(7781,8507,206),(8521,9458,260),(9469,10471,282),(10484,11056,163)],.bands [(6596,7127,158),(7141,7607,135),(7619,8401,220),(8413,8453,15),(8464,8717,75),(8728,11057,645)],.bands [(6596,6602,4),(6613,7024,124),(7037,7396,104),(7408,11057,1016)],.bands [(6596,8194,453),(8207,9782,445),(9794,11057,351)],.bands [(6596,8089,425),(8102,9521,396),(9532,9994,133),(10006,10316,89),(10327,10369,14),(10382,11057,192)],.bands [(6596,8137,438),(8149,10742,719),(10754,11057,90)],.bands [(6596,6976,116),(6988,9839,795),(9851,10576,201),(10589,10897,92),(10909,11057,44)],.bands [(6596,7822,355),(7837,9418,437),(9431,10526,305),(10537,11057,152)],.bands [(6596,6712,37),(6728,6767,14),(6778,6872,32),(6883,7669,226),(7681,10106,673),(10117,11057,264)],.bands [(6596,7298,204),(7312,7937,182),(7949,8993,292),(9004,11057,571)],.bands [(6596,7508,266),(7519,7771,69),(7783,8252,131),(8263,8626,105),(8639,10474,515),(10487,11057,162)],.bands [(6596,7726,327),(7738,10694,818),(10706,10904,60),(10916,11057,43)],.bands [(6596,8198,454),(8209,10319,588),(10331,11057,204)],.bands [(6596,8093,427),(8111,8786,193),(8797,9368,160),(9379,10217,234),(10228,11012,222),(11023,11057,11)],.bands [(6596,9584,839),(9596,10372,221),(10391,11057,189)],.bands [(6596,7247,190),(7261,10487,898),(10499,10744,72),(10756,10799,17),(10814,11057,71)],.bands [(6596,10643,1133),(10658,11057,118)],.bands [(6596,6719,39),(6731,7412,200),(7424,9421,554),(9433,11057,454)],.bands [(6596,8209,457),(8221,11057,792)],.bands [(6596,7939,388),(7951,8791,235),(8803,8948,46),(8959,11057,581)]]
theorem bounded702 : Bounded primes 10 4423 domain702 :=
  sound (cert := cert702) (fuel := 2) (by decide +kernel)
#print axioms bounded702

private def cert703 : Certificate := .bands [(6596,6602,4),(6613,7181,173),(7192,7264,21),(7277,7298,10),(7312,7729,122),(7747,8432,198),(8443,8599,46),(8612,8948,104),(8959,9649,191),(9661,10316,188),(10327,10744,117),(10756,11057,91)]
theorem bounded703 : Bounded primes 10 4423 domain703 :=
  sound (cert := cert703) (fuel := 1) (by decide +kernel)
#print axioms bounded703

private def cert704 : Certificate := .bands [(6596,9419,809),(9431,9557,39),(9571,9994,126),(10006,10694,191),(10706,11057,105)]
theorem bounded704 : Bounded primes 10 4423 domain704 :=
  sound (cert := cert704) (fuel := 1) (by decide +kernel)
#print axioms bounded704

private def cert705 : Certificate := .bands [(6596,6836,74),(6847,7963,323),(7976,8488,151),(8501,8717,63),(8728,9707,277),(9718,10399,194),(10412,10547,38),(10558,11057,146)]
theorem bounded705 : Bounded primes 10 4423 domain705 :=
  sound (cert := cert705) (fuel := 1) (by decide +kernel)
#print axioms bounded705

private def cert706 : Certificate := .bands [(6596,7652,309),(7663,8401,209),(8413,8663,75),(8674,9014,102),(9026,9964,267),(9976,10172,54),(10183,10837,190),(10849,10924,23),(10936,11057,37)]
theorem bounded706 : Bounded primes 10 4423 domain706 :=
  sound (cert := cert706) (fuel := 1) (by decide +kernel)
#print axioms bounded706

private def cert707 : Certificate := .bands [(6596,7769,344),(7781,8027,75),(8038,10084,579),(10096,10523,118),(10534,11057,154)]
theorem bounded707 : Bounded primes 10 4423 domain707 :=
  sound (cert := cert707) (fuel := 1) (by decide +kernel)
#print axioms bounded707

private def cert708 : Certificate := .bands [(6421,9137,803),(9148,9917,230),(9928,11057,331)]
theorem bounded708 : Bounded primes 10 4423 domain708 :=
  sound (cert := cert708) (fuel := 1) (by decide +kernel)
#print axioms bounded708

private def cert709 : Certificate := .bands [(6421,7961,458),(7972,8102,39),(8114,8993,266),(9004,10547,449),(10558,11057,151)]
theorem bounded709 : Bounded primes 10 4423 domain709 :=
  sound (cert := cert709) (fuel := 1) (by decide +kernel)
#print axioms bounded709

private def cert710 : Certificate := .bands [(6421,7067,198),(7078,7181,34),(7192,8401,355),(8413,11057,778)]
theorem bounded710 : Bounded primes 10 4423 domain710 :=
  sound (cert := cert710) (fuel := 1) (by decide +kernel)
#print axioms bounded710

private def cert711 : Certificate := .bands [(6421,7367,288),(7379,7922,160),(7933,8552,184),(8563,10106,459),(10117,10217,32),(10228,10886,194),(10897,11057,47)]
theorem bounded711 : Bounded primes 10 4423 domain711 :=
  sound (cert := cert711) (fuel := 1) (by decide +kernel)
#print axioms bounded711

private def cert712 : Certificate := .bands [(6421,7771,400),(7783,8072,90),(8083,8663,170),(8674,9962,387),(9974,9994,7),(10006,11057,309)]
theorem bounded712 : Bounded primes 10 4423 domain712 :=
  sound (cert := cert712) (fuel := 1) (by decide +kernel)
#print axioms bounded712

private def cert713 : Certificate := .bands [(6421,7261,253),(7274,9811,752),(9824,10369,163),(10382,11057,198)]
theorem bounded713 : Bounded primes 10 4423 domain713 :=
  sound (cert := cert713) (fuel := 1) (by decide +kernel)
#print axioms bounded713

private def cert714 : Certificate := .bands [(6421,6553,39),(6568,8588,599),(8599,9368,230),(9379,10697,386),(10708,11057,108)]
theorem bounded714 : Bounded primes 10 4423 domain714 :=
  sound (cert := cert714) (fuel := 1) (by decide +kernel)
#print axioms bounded714

private def cert715 : Certificate := .bands [(6421,7298,264),(7312,7669,107),(7681,7739,20),(7751,8741,296),(8752,10442,502),(10453,10742,85),(10754,11057,93)]
theorem bounded715 : Bounded primes 10 4423 domain715 :=
  sound (cert := cert715) (fuel := 1) (by decide +kernel)
#print axioms bounded715

private def cert716 : Certificate := .bands [(6421,6518,30),(6529,7817,388),(7831,8597,223),(8608,8966,114),(8977,9407,128),(9418,9521,31),(9532,10034,153),(10046,11057,295)]
theorem bounded716 : Bounded primes 10 4423 domain716 :=
  sound (cert := cert716) (fuel := 1) (by decide +kernel)
#print axioms bounded716

private def cert719 : Certificate := .bands [(6421,7067,191),(7078,10372,937),(10391,10897,147),(10909,10924,7)]
theorem bounded719 : Bounded primes 10 4423 domain719 :=
  sound (cert := cert719) (fuel := 1) (by decide +kernel)
#print axioms bounded719

private def cert720 : Certificate := .bands [(6421,7822,402),(7837,8171,98),(8182,10489,659),(10501,10924,121)]
theorem bounded720 : Bounded primes 10 4423 domain720 :=
  sound (cert := cert720) (fuel := 1) (by decide +kernel)
#print axioms bounded720

private def cert721 : Certificate := .bands [(6421,6518,29),(6529,7127,180),(7141,7334,58),(7346,7562,64),(7573,8089,148),(8102,8552,132),(8566,9134,165),(9146,9248,31),(9259,10924,471)]
theorem bounded721 : Bounded primes 10 4423 domain721 :=
  sound (cert := cert721) (fuel := 1) (by decide +kernel)
#print axioms bounded721

private def cert722 : Certificate := .bands [(6421,7708,374),(7723,7939,64),(7951,10319,679),(10331,10924,167)]
theorem bounded722 : Bounded primes 10 4423 domain722 :=
  sound (cert := cert722) (fuel := 1) (by decide +kernel)
#print axioms bounded722

private def cert723 : Certificate := .bands [(6421,6668,73),(6679,6752,22),(6763,7739,282),(7751,8584,237),(8597,8786,58),(8797,9454,191),(9467,10924,414)]
theorem bounded723 : Bounded primes 10 4423 domain723 :=
  sound (cert := cert723) (fuel := 1) (by decide +kernel)
#print axioms bounded723

private def cert724 : Certificate := .bands [(6421,6872,131),(6883,6899,8),(6913,9917,861),(9928,10697,216),(10708,10904,59),(10916,10924,6)]
theorem bounded724 : Bounded primes 10 4423 domain724 :=
  sound (cert := cert724) (fuel := 1) (by decide +kernel)
#print axioms bounded724

private def cert725 : Certificate := .bands [(6421,7247,241),(7258,8209,267),(8221,9109,258),(9122,9421,86),(9433,10148,208),(10162,10643,138),(10658,10924,79)]
theorem bounded725 : Bounded primes 10 4423 domain725 :=
  sound (cert := cert725) (fuel := 1) (by decide +kernel)
#print axioms bounded725

private def cert726 : Certificate := .bands [(6421,7367,277),(7382,7396,5),(7408,8236,237),(8248,9017,225),(9028,9368,99),(9379,10526,324),(10537,10924,113)]
theorem bounded726 : Bounded primes 10 4423 domain726 :=
  sound (cert := cert726) (fuel := 1) (by decide +kernel)
#print axioms bounded726

private def cert727 : Certificate := .bands [(6421,6553,39),(6568,8966,686),(8977,10034,304),(10046,10442,113),(10453,10924,135)]
theorem bounded727 : Bounded primes 10 4423 domain727 :=
  sound (cert := cert727) (fuel := 1) (by decide +kernel)
#print axioms bounded727

private def cert728 : Certificate := .bands [(6421,6584,48),(6596,7543,278),(7556,7771,59),(7783,8993,348),(9004,9602,171),(9613,10382,223),(10393,10924,153)]
theorem bounded728 : Bounded primes 10 4423 domain728 :=
  sound (cert := cert728) (fuel := 1) (by decide +kernel)
#print axioms bounded728

private def cert729 : Certificate := .bands [(6421,8761,666),(8773,8791,8),(8803,9227,127),(9239,10502,358),(10513,10924,118)]
theorem bounded729 : Bounded primes 10 4423 domain729 :=
  sound (cert := cert729) (fuel := 1) (by decide +kernel)
#print axioms bounded729

private def cert730 : Certificate := .bands [(6421,7922,428),(7933,8093,46),(8111,8557,130),(8572,8912,103),(8923,9137,63),(9148,9344,59),(9356,10924,447)]
theorem bounded730 : Bounded primes 10 4423 domain730 :=
  sound (cert := cert730) (fuel := 1) (by decide +kernel)
#print axioms bounded730

private def cert731 : Certificate := .bands [(6427,9259,811),(9271,9521,72),(9532,10924,395)]
theorem bounded731 : Bounded primes 10 4423 domain731 :=
  sound (cert := cert731) (fuel := 1) (by decide +kernel)
#print axioms bounded731

private def cert732 : Certificate := .bands [(6421,7024,176),(7036,7894,244),(7906,8588,195),(8599,9458,251),(9469,10886,403),(10897,10924,9)]
theorem bounded732 : Bounded primes 10 4423 domain732 :=
  sound (cert := cert732) (fuel := 1) (by decide +kernel)
#print axioms bounded732

private def cert733 : Certificate := .bands [(6421,7261,244),(7274,8447,334),(8461,9664,347),(9676,10217,159),(10229,10742,145),(10754,10924,53)]
theorem bounded733 : Bounded primes 10 4423 domain733 :=
  sound (cert := cert733) (fuel := 1) (by decide +kernel)
#print axioms bounded733

private def cert734 : Certificate := .bands [(6421,6767,102),(6778,7607,239),(7619,7726,34),(7738,8072,98),(8083,8597,144),(8608,9782,342),(9794,9811,7),(9824,10477,191),(10489,10508,5),(10522,10649,39),(10664,10924,76)]
theorem bounded734 : Bounded primes 10 4423 domain734 :=
  sound (cert := cert734) (fuel := 1) (by decide +kernel)
#print axioms bounded734

private def cert735 : Certificate := .bands [(6421,7232,237),(7244,7373,39),(7388,8507,319),(8521,8969,130),(8984,9112,41),(9127,10924,513)]
theorem bounded735 : Bounded primes 10 4423 domain735 :=
  sound (cert := cert735) (fuel := 1) (by decide +kernel)
#print axioms bounded735

private def cert736 : Certificate := .bands [(6421,7669,361),(7681,7961,82),(7972,8132,48),(8143,8741,172),(8752,9407,193),(9418,9962,161),(9974,10924,265)]
theorem bounded736 : Bounded primes 10 4423 domain736 :=
  sound (cert := cert736) (fuel := 1) (by decide +kernel)
#print axioms bounded736

end Fleet687.Component.Case10
