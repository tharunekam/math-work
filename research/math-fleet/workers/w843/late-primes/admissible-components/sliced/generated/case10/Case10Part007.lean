import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert132 : Certificate := .bands [(4633,6092,481),(6106,6602,168),(6614,6808,66),(6821,9706,951),(9718,10861,380)]
theorem bounded132 : Bounded primes 10 4423 domain132 :=
  sound (cert := cert132) (fuel := 1) (by decide +kernel)
#print axioms bounded132

private def cert133 : Certificate := .bands [(4633,4877,86),(4889,7457,843),(7468,9244,587),(9257,10742,489),(10754,10862,41)]
theorem bounded133 : Bounded primes 10 4423 domain133 :=
  sound (cert := cert133) (fuel := 1) (by decide +kernel)
#print axioms bounded133

private def cert134 : Certificate := .bands [(4633,6557,634),(6568,10652,1339),(10663,10862,71)]
theorem bounded134 : Bounded primes 10 4423 domain134 :=
  sound (cert := cert134) (fuel := 1) (by decide +kernel)
#print axioms bounded134

private def cert135 : Certificate := .bands [(4633,5063,142),(5074,5087,7),(5098,7781,885),(7792,8237,150),(8248,8951,234),(8962,10379,469),(10391,10862,162)]
theorem bounded135 : Bounded primes 10 4423 domain135 :=
  sound (cert := cert135) (fuel := 1) (by decide +kernel)
#print axioms bounded135

private def cert136 : Certificate := .bands [(4636,6077,474),(6088,6767,225),(6778,9916,1036),(9929,10631,231),(10643,10862,78)]
theorem bounded136 : Bounded primes 10 4423 domain136 :=
  sound (cert := cert136) (fuel := 1) (by decide +kernel)
#print axioms bounded136

private def cert137 : Certificate := .bands [(4633,7937,1085),(7948,9209,420),(9221,10862,541)]
theorem bounded137 : Bounded primes 10 4423 domain137 :=
  sound (cert := cert137) (fuel := 1) (by decide +kernel)
#print axioms bounded137

private def cert138 : Certificate := .bands [(4633,4954,111),(4967,5132,55),(5143,7712,845),(7723,9137,470),(9148,10862,566)]
theorem bounded138 : Bounded primes 10 4423 domain138 :=
  sound (cert := cert138) (fuel := 1) (by decide +kernel)
#print axioms bounded138

private def cert139 : Certificate := .bands [(4633,5297,220),(5308,8198,951),(8209,8402,67),(8413,10124,565),(10138,10862,243)]
theorem bounded139 : Bounded primes 10 4423 domain139 :=
  sound (cert := cert139) (fuel := 1) (by decide +kernel)
#print axioms bounded139

private def cert140 : Certificate := .bands [(4633,6242,531),(6254,7043,264),(7054,8656,526),(8669,8978,107),(8989,10862,616)]
theorem bounded140 : Bounded primes 10 4423 domain140 :=
  sound (cert := cert140) (fuel := 1) (by decide +kernel)
#print axioms bounded140

private def cert141 : Certificate := .bands [(4633,5024,130),(5036,6586,512),(6598,6932,112),(6943,9649,892),(9661,10862,400)]
theorem bounded141 : Bounded primes 10 4423 domain141 :=
  sound (cert := cert141) (fuel := 1) (by decide +kernel)
#print axioms bounded141

private def cert142 : Certificate := .bands [(4633,5507,292),(5518,5672,53),(5683,7459,584),(7471,8087,207),(8098,10862,911)]
theorem bounded142 : Bounded primes 10 4423 domain142 :=
  sound (cert := cert142) (fuel := 1) (by decide +kernel)
#print axioms bounded142

private def cert143 : Certificate := .bands [(4633,4772,50),(4783,5464,223),(5476,7351,620),(7363,9602,738),(9616,10313,232),(10324,10862,181)]
theorem bounded143 : Bounded primes 10 4423 domain143 :=
  sound (cert := cert143) (fuel := 1) (by decide +kernel)
#print axioms bounded143

private def cert144 : Certificate := .bands [(4633,5483,280),(5494,6452,319),(6463,8132,547),(8144,8867,248),(8878,10382,492),(10393,10862,160)]
theorem bounded144 : Bounded primes 10 4423 domain144 :=
  sound (cert := cert144) (fuel := 1) (by decide +kernel)
#print axioms bounded144

private def cert145 : Certificate := .bands [(4633,5164,176),(5176,7396,735),(7408,7741,114),(7753,10481,898),(10492,10862,125)]
theorem bounded145 : Bounded primes 10 4423 domain145 :=
  sound (cert := cert145) (fuel := 1) (by decide +kernel)
#print axioms bounded145

private def cert146 : Certificate := .bands [(4633,4703,25),(4714,6662,641),(6673,8597,636),(8608,9056,151),(9067,10862,594)]
theorem bounded146 : Bounded primes 10 4423 domain146 :=
  sound (cert := cert146) (fuel := 1) (by decide +kernel)
#print axioms bounded146

private def cert147 : Certificate := .bands [(4633,5444,271),(5458,5926,158),(5938,8201,743),(8212,9211,335),(9223,9242,9),(9253,10067,270),(10078,10862,262)]
theorem bounded147 : Bounded primes 10 4423 domain147 :=
  sound (cert := cert147) (fuel := 1) (by decide +kernel)
#print axioms bounded147

private def cert148 : Certificate := .bands [(4633,4957,111),(4969,6407,477),(6418,6641,71),(6652,8342,561),(8353,10862,827)]
theorem bounded148 : Bounded primes 10 4423 domain148 :=
  sound (cert := cert148) (fuel := 1) (by decide +kernel)
#print axioms bounded148

private def cert149 : Certificate := .bands [(10873,11449,197),(11461,12227,267)]
theorem bounded149 : Bounded primes 10 4423 domain149 :=
  sound (cert := cert149) (fuel := 1) (by decide +kernel)
#print axioms bounded149

private def cert151 : Certificate := .bands [(2788,2987,75),(2998,3869,318),(3881,5402,554)]
theorem bounded151 : Bounded primes 10 4423 domain151 :=
  sound (cert := cert151) (fuel := 1) (by decide +kernel)
#print axioms bounded151

private def cert154 : Certificate := .bands [(5413,5483,27),(5494,6872,478),(6883,10046,1086),(10057,12062,686)]
theorem bounded154 : Bounded primes 10 4423 domain154 :=
  sound (cert := cert154) (fuel := 1) (by decide +kernel)
#print axioms bounded154

private def cert155 : Certificate := .cut 11072 (.residue 23 [.bands [(5413,7607,721),(7619,10046,798),(10057,10502,152),(10513,10709,64),(10721,11072,118)],.bands [(5413,6872,479),(6883,7352,155),(7363,7496,46),(7507,8486,327),(8497,8549,18),(8563,9287,242),(9298,11072,582)],.bands [(5413,5584,61),(5596,8089,819),(8101,8207,36),(8219,9587,452),(9598,10301,236),(10312,10963,215),(10979,11072,32)],.bands [(5413,7082,547),(7093,9017,633),(9029,9497,157),(9508,11072,512)],.bands [(5413,5867,153),(5878,6113,82),(6124,9224,1016),(9236,11072,603)],.bands [(5413,6833,468),(6844,7037,66),(7048,8761,566),(8774,9818,345),(9829,11072,407)],.bands [(5413,6602,397),(6616,8509,622),(8521,9707,392),(9718,11014,429),(11026,11072,15)],.bands [(5413,6557,377),(6568,7292,247),(7303,8258,312),(8269,8599,110),(8611,9872,419),(9883,10904,335),(10916,11072,54)],.bands [(5414,8972,1169),(8984,11072,680)],.bands [(5413,8168,903),(8179,8237,22),(8248,10379,702),(10391,11071,224)],.bands [(5413,6766,445),(6778,8488,565),(8504,9917,470),(9928,11072,374)],.cut 10862 (.residue 29 [.bands [(5413,6836,452),(6847,7067,73),(7078,8201,358),(8213,8488,92),(8504,9017,164),(9029,10379,433),(10391,10862,151)],.bands [(5413,7186,564),(7198,10697,1108),(10708,10862,51)],.bands [(5413,6521,350),(6532,7478,303),(7489,8549,341),(8563,9248,220),(9259,10862,512)],.bands [(5413,5507,33),(5518,6113,190),(6124,7247,360),(7258,9536,723),(9547,10841,408),(10852,10862,7)],.bands [(5413,6607,384),(6619,10757,1311),(10768,10862,32)],.bands [(5413,5597,60),(5608,6872,405),(6883,9077,693),(9088,9224,50),(9236,9917,219),(9928,10862,299)],.bands [(5413,6031,199),(6044,6494,143),(6506,8033,488),(8044,8207,51),(8219,10862,841)],.bands [(5413,6407,317),(6418,6932,166),(6943,7393,145),(7408,8089,220),(8101,8237,45),(8248,8791,177),(8803,10862,656)],.bands [(5413,6557,363),(6568,10862,1360)],.bands [(5413,7109,538),(7121,9601,785),(9613,10382,249),(10393,10862,150)],.bands [(5413,5483,25),(5494,8761,1038),(8776,9019,76),(9032,10862,585)],.bands [(5413,5659,80),(5671,5867,67),(5878,7082,382),(7093,9056,618),(9067,10126,343),(10138,10301,54),(10312,10792,156),(10804,10862,21)],.bands [(5413,6242,264),(6254,6418,54),(6431,9259,899),(9271,10862,507)],.bands [(5413,6011,190),(6022,7459,457),(7471,9287,577),(9298,10502,387),(10513,10862,111)],.bands [(5413,8447,958),(8458,9227,249),(9238,9872,205),(9883,10862,313)],.bands [(5413,6766,432),(6778,7607,266),(7619,8597,311),(8609,10862,716)],.bands [(5413,6794,438),(6806,7376,181),(7387,7757,122),(7768,10861,980)],.bands [(5413,7496,661),(7507,7577,27),(7589,8132,176),(8143,8972,264),(8984,9409,140),(9421,10046,198),(10057,10709,209),(10721,10862,48)],.bands [(5413,6218,257),(6229,6304,26),(6316,9001,853),(9013,10862,588)],.bands [(5414,7292,597),(7303,7901,189),(7912,8509,194),(8522,9497,315),(9508,10862,430)],.bands [(5413,5756,107),(5767,6452,219),(6463,6914,149),(6926,8486,497),(8497,9524,331),(9536,10862,420)],.bands [(5413,6833,448),(6844,9209,753),(9221,10862,521)],.bands [(5413,6421,320),(6434,7937,480),(7948,10862,925)],.bands [(5413,5584,57),(5596,9182,1134),(9193,9587,126),(9598,9874,94),(9886,10862,308)],.bands [(5413,6602,377),(6616,7352,236),(7363,8341,311),(8353,9532,379),(9544,9818,90),(9829,10838,322),(10849,10862,8)],.bands [(5413,6514,348),(6527,7037,168),(7048,8168,355),(8179,8599,137),(8611,9413,261),(9424,10862,454)],.bands [(5413,8719,1052),(8731,9707,310),(9718,10862,363)],.bands [(5413,7391,626),(7402,7823,136),(7834,8087,84),(8098,8402,100),(8413,10862,777)],.bands [(5413,6374,306),(6386,8258,596),(8269,10862,822)]]) (.bands [(10873,11072,66)]),.bands [(5413,5756,113),(5767,6514,249),(6527,8033,497),(8044,10126,683),(10138,11072,307)],.bands [(5413,5597,64),(5608,6836,403),(6847,8402,512),(8413,9019,201),(9032,9227,69),(9238,11072,601)],.bands [(5413,6242,275),(6254,9533,1074),(9544,11072,500)],.bands [(5413,6607,396),(6619,7067,150),(7078,10961,1275),(10973,11072,34)],.bands [(5413,5507,34),(5518,8087,843),(8098,9874,587),(9886,11072,387)],.bands [(5413,5483,24),(5494,7187,563),(7198,9259,674),(9271,9602,112),(9613,11072,478)],.bands [(5413,6452,344),(6463,6521,21),(6532,7901,451),(7912,8132,77),(8143,10382,737),(10393,10891,167),(10903,11072,56)],.bands [(5413,7394,652),(7408,7577,61),(7589,8201,203),(8213,11072,938)],.bands [(5413,8597,1042),(8609,9056,149),(9067,9077,6),(9088,11012,638),(11023,11072,17)],.bands [(5413,8341,956),(8353,11072,896)],.bands [(5413,6407,332),(6418,6914,164),(6926,7376,149),(7387,9536,708),(9547,10757,402),(10768,11057,96),(11069,11072,3)]]) (.bands [(11083,12062,339)])
theorem bounded155 : Bounded primes 10 4423 domain155 :=
  sound (cert := cert155) (fuel := 5) (by decide +kernel)
#print axioms bounded155

private def cert156 : Certificate := .bands [(5413,9227,1309),(9238,9497,93),(9508,10709,416),(10721,12062,459)]
theorem bounded156 : Bounded primes 10 4423 domain156 :=
  sound (cert := cert156) (fuel := 1) (by decide +kernel)
#print axioms bounded156

private def cert157 : Certificate := .bands [(5413,5507,34),(5518,7901,818),(7912,9707,622),(9718,10904,408),(10916,12062,393)]
theorem bounded157 : Bounded primes 10 4423 domain157 :=
  sound (cert := cert157) (fuel := 1) (by decide +kernel)
#print axioms bounded157

private def cert158 : Certificate := .bands [(5413,8089,918),(8101,11134,1042),(11146,11912,267),(11923,12062,49)]
theorem bounded158 : Bounded primes 10 4423 domain158 :=
  sound (cert := cert158) (fuel := 1) (by decide +kernel)
#print axioms bounded158

private def cert159 : Certificate := .bands [(5413,8132,937),(8143,9917,609),(9928,10126,70),(10138,12062,663)]
theorem bounded159 : Bounded primes 10 4423 domain159 :=
  sound (cert := cert159) (fuel := 1) (by decide +kernel)
#print axioms bounded159

private def cert160 : Certificate := .bands [(5413,8342,1006),(8353,12062,1272)]
theorem bounded160 : Bounded primes 10 4423 domain160 :=
  sound (cert := cert160) (fuel := 1) (by decide +kernel)
#print axioms bounded160

private def cert161 : Certificate := .bands [(5413,6557,395),(6568,8551,681),(8563,12062,1198)]
theorem bounded161 : Bounded primes 10 4423 domain161 :=
  sound (cert := cert161) (fuel := 1) (by decide +kernel)
#print axioms bounded161

private def cert162 : Certificate := .bands [(5413,6766,472),(6778,10301,1205),(10312,10379,25),(10391,12062,577)]
theorem bounded162 : Bounded primes 10 4423 domain162 :=
  sound (cert := cert162) (fuel := 1) (by decide +kernel)
#print axioms bounded162

private def cert163 : Certificate := .bands [(5413,8761,1148),(8774,10757,684),(10768,12062,446)]
theorem bounded163 : Bounded primes 10 4423 domain163 :=
  sound (cert := cert163) (fuel := 1) (by decide +kernel)
#print axioms bounded163

private def cert164 : Certificate := .bands [(5413,6521,380),(6532,7376,293),(7387,8402,352),(8413,8972,196),(8984,9259,95),(9271,10891,561),(10903,10964,22),(10979,11521,191),(11533,12062,187)]
theorem bounded164 : Bounded primes 10 4423 domain164 :=
  sound (cert := cert164) (fuel := 1) (by decide +kernel)
#print axioms bounded164

private def cert165 : Certificate := .bands [(5413,7187,612),(7198,7394,69),(7408,8597,410),(8608,12062,1186)]
theorem bounded165 : Bounded primes 10 4423 domain165 :=
  sound (cert := cert165) (fuel := 1) (by decide +kernel)
#print axioms bounded165

private def cert166 : Certificate := .bands [(5413,9224,1306),(9236,11201,677),(11212,12062,293)]
theorem bounded166 : Bounded primes 10 4423 domain166 :=
  sound (cert := cert166) (fuel := 1) (by decide +kernel)
#print axioms bounded166

private def cert167 : Certificate := .bands [(5413,6407,346),(6418,7037,216),(7048,7496,157),(7507,7607,37),(7619,9602,679),(9613,12062,841)]
theorem bounded167 : Bounded primes 10 4423 domain167 :=
  sound (cert := cert167) (fuel := 1) (by decide +kernel)
#print axioms bounded167

private def cert168 : Certificate := .bands [(5413,6602,409),(6613,8087,508),(8098,12017,1347),(12028,12032,4),(12043,12062,9)]
theorem bounded168 : Bounded primes 10 4423 domain168 :=
  sound (cert := cert168) (fuel := 1) (by decide +kernel)
#print axioms bounded168

private def cert169 : Certificate := .bands [(5413,6242,290),(6254,9056,958),(9067,12062,1028)]
theorem bounded169 : Bounded primes 10 4423 domain169 :=
  sound (cert := cert169) (fuel := 1) (by decide +kernel)
#print axioms bounded169

private def cert170 : Certificate := .bands [(5413,8237,967),(8248,12059,1310)]
theorem bounded170 : Bounded primes 10 4423 domain170 :=
  sound (cert := cert170) (fuel := 1) (by decide +kernel)
#print axioms bounded170

private def cert171 : Certificate := .bands [(5414,6452,357),(6463,10382,1344),(10393,12062,574)]
theorem bounded171 : Bounded primes 10 4423 domain171 :=
  sound (cert := cert171) (fuel := 1) (by decide +kernel)
#print axioms bounded171

end Fleet687.Component.Case10
