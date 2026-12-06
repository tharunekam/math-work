import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert944 : Certificate := .residue 31 [.bands [(6254,7772,485),(7783,10799,958)],.bands [(6254,6719,150),(6731,7157,137),(7171,7187,7),(7198,8552,437),(8563,10442,595),(10453,10799,116)],.bands [(6254,7439,375),(7451,8087,206),(8098,8336,79),(8347,10694,751),(10706,10799,35)],.bands [(6254,8027,564),(8038,9917,597),(9928,10799,281)],.bands [(6254,6416,54),(6427,6602,59),(6613,10799,1331)],.bands [(6254,7967,545),(7978,9017,334),(9028,10574,494),(10586,10799,71)],.bands [(6254,8431,695),(8443,10382,617),(10393,10631,79),(10643,10799,53)],.bands [(6254,8402,687),(8416,9209,255),(9221,10799,504)],.bands [(6254,6701,146),(6712,9454,872),(9466,10232,244),(10246,10799,180)],.bands [(6254,9707,1097),(9718,10477,242),(10489,10799,105)],.bands [(6254,6451,64),(6463,7162,226),(7174,7262,31),(7274,8588,421),(8599,9056,148),(9067,10799,554)],.bands [(6254,7442,379),(7453,10697,1033),(10708,10798,32)],.bands [(6254,8597,745),(8608,10799,700)],.bands [(6254,6829,185),(6841,10799,1259)],.bands [(6254,6767,167),(6781,7232,144),(7243,8656,451),(8669,10019,434),(10033,10799,245)],.bands [(6254,8132,598),(8143,9248,353),(9259,10576,422),(10588,10799,71)],.bands [(6254,6704,146),(6716,7669,303),(7681,9497,585),(9508,10799,413)],.bands [(6254,8912,847),(8923,9374,145),(9388,10799,453)],.bands [(6254,7298,333),(7309,7607,98),(7619,9437,584),(9448,9557,36),(9571,10399,264),(10411,10799,128)],.bands [(6254,7114,274),(7127,10337,1025),(10349,10799,147)],.bands [(6254,7264,320),(7276,10121,904),(10132,10799,218)],.bands [(6254,6833,186),(6844,9811,945),(9824,10799,312)],.bands [(6254,7922,532),(7933,10799,912)],.bands [(6256,9874,1152),(9887,10709,263),(10721,10799,31)],.bands [(6254,7396,364),(7408,8824,450),(8836,10799,628)],.bands [(6254,6808,178),(6821,8978,689),(8989,10799,577)],.bands [(6254,7459,383),(7471,8761,412),(8773,10403,521),(10414,10799,126)],.bands [(6254,6872,199),(6883,7894,325),(7906,9014,354),(9026,10799,568)],.bands [(6254,7118,277),(7129,7649,169),(7661,8236,185),(8248,8948,229),(8959,10378,451),(10391,10799,134)],.bands [(6254,9602,1064),(9613,9881,88),(9892,10628,238),(10639,10799,55)],.bands [(6254,6407,54),(6421,9452,961),(9463,10474,325),(10487,10799,101)]]
theorem bounded944 : Bounded primes 10 4423 domain944 :=
  sound (cert := cert944) (fuel := 2) (by decide +kernel)
#print axioms bounded944

private def cert945 : Certificate := .bands [(6254,9602,1100),(9613,10799,392)]
theorem bounded945 : Bounded primes 10 4423 domain945 :=
  sound (cert := cert945) (fuel := 1) (by decide +kernel)
#print axioms bounded945

private def cert946 : Certificate := .bands [(6254,6451,65),(6463,8132,550),(8143,8588,153),(8599,9377,257),(9388,10382,328),(10393,10799,139)]
theorem bounded946 : Bounded primes 10 4423 domain946 :=
  sound (cert := cert946) (fuel := 1) (by decide +kernel)
#print axioms bounded946

private def cert947 : Certificate := .bands [(6254,7262,335),(7274,7396,44),(7408,8824,464),(8836,9811,327),(9824,10574,250),(10586,10799,76)]
theorem bounded947 : Bounded primes 10 4423 domain947 :=
  sound (cert := cert947) (fuel := 1) (by decide +kernel)
#print axioms bounded947

private def cert948 : Certificate := .bands [(6254,8597,768),(8608,10799,724)]
theorem bounded948 : Bounded primes 10 4423 domain948 :=
  sound (cert := cert948) (fuel := 1) (by decide +kernel)
#print axioms bounded948

private def cert949 : Certificate := .bands [(6256,9557,1080),(9571,10799,408)]
theorem bounded949 : Bounded primes 10 4423 domain949 :=
  sound (cert := cert949) (fuel := 1) (by decide +kernel)
#print axioms bounded949

private def cert950 : Certificate := .bands [(6254,6407,54),(6421,7442,335),(7453,10019,846),(10033,10477,149),(10489,10799,107)]
theorem bounded950 : Bounded primes 10 4423 domain950 :=
  sound (cert := cert950) (fuel := 1) (by decide +kernel)
#print axioms bounded950

private def cert951 : Certificate := .bands [(10811,12059,427)]
theorem bounded951 : Bounded primes 10 4423 domain951 :=
  sound (cert := cert951) (fuel := 1) (by decide +kernel)
#print axioms bounded951

private def cert952 : Certificate := .bands [(5098,7264,747),(7276,7669,137),(7681,7894,77),(7906,8236,115),(8248,11749,1207),(11761,12059,104)]
theorem bounded952 : Bounded primes 10 4423 domain952 :=
  sound (cert := cert952) (fuel := 1) (by decide +kernel)
#print axioms bounded952

private def cert953 : Certificate := .bands [(5098,6451,465),(6463,7232,270),(7243,10382,1075),(10393,10442,19),(10453,12059,554)]
theorem bounded953 : Bounded primes 10 4423 domain953 :=
  sound (cert := cert953) (fuel := 1) (by decide +kernel)
#print axioms bounded953

private def cert954 : Certificate := .bands [(5098,5444,122),(5458,6416,333),(6427,8656,766),(8669,10862,758),(10873,12059,405)]
theorem bounded954 : Bounded primes 10 4423 domain954 :=
  sound (cert := cert954) (fuel := 1) (by decide +kernel)
#print axioms bounded954

private def cert955 : Certificate := .bands [(12071,12227,62)]
theorem bounded955 : Bounded primes 10 4423 domain955 :=
  sound (cert := cert955) (fuel := 1) (by decide +kernel)
#print axioms bounded955

private def cert956 : Certificate := .bands [(2788,3932,417),(3943,6872,1063),(6883,8402,552),(8413,12227,1381)]
theorem bounded956 : Bounded primes 10 4423 domain956 :=
  sound (cert := cert956) (fuel := 1) (by decide +kernel)
#print axioms bounded956

private def cert957 : Certificate := .bands [(2788,6602,1381),(6613,8132,552),(8143,11072,1063),(11083,12227,417)]
theorem bounded957 : Bounded primes 10 4423 domain957 :=
  sound (cert := cert957) (fuel := 1) (by decide +kernel)
#print axioms bounded957

private def cert959 : Certificate := .bands [(2788,2944,62)]
theorem bounded959 : Bounded primes 10 4423 domain959 :=
  sound (cert := cert959) (fuel := 1) (by decide +kernel)
#print axioms bounded959

private def cert962 : Certificate := .bands [(2956,5087,731),(5098,6872,610),(6883,9917,1046)]
theorem bounded962 : Bounded primes 10 4423 domain962 :=
  sound (cert := cert962) (fuel := 1) (by decide +kernel)
#print axioms bounded962

private def cert964 : Certificate := .bands [(2956,3869,314),(3881,3947,25)]
theorem bounded964 : Bounded primes 10 4423 domain964 :=
  sound (cert := cert964) (fuel := 1) (by decide +kernel)
#print axioms bounded964

private def cert966 : Certificate := .bands [(3958,5191,409),(5204,7607,789),(7619,7741,45),(7754,9917,714)]
theorem bounded966 : Bounded primes 10 4423 domain966 :=
  sound (cert := cert966) (fuel := 1) (by decide +kernel)
#print axioms bounded966

private def cert967 : Certificate := .bands [(3958,4622,221),(4633,6416,586),(6427,6872,150),(6883,7352,154),(7363,8486,375),(8497,8552,20),(8564,9287,243),(9298,9917,205)]
theorem bounded967 : Bounded primes 10 4423 domain967 :=
  sound (cert := cert967) (fuel := 1) (by decide +kernel)
#print axioms bounded967

private def cert968 : Certificate := .bands [(3959,4919,316),(4931,5402,158),(5413,9407,1314),(9418,9917,166)]
theorem bounded968 : Bounded primes 10 4423 domain968 :=
  sound (cert := cert968) (fuel := 1) (by decide +kernel)
#print axioms bounded968

private def cert969 : Certificate := .bands [(3958,7082,1021),(7093,9017,636),(9028,9497,156),(9508,9917,138)]
theorem bounded969 : Bounded primes 10 4423 domain969 :=
  sound (cert := cert969) (fuel := 1) (by decide +kernel)
#print axioms bounded969

private def cert970 : Certificate := .bands [(3958,5354,460),(5366,5867,169),(5878,6346,156),(6359,7771,467),(7783,9916,703)]
theorem bounded970 : Bounded primes 10 4423 domain970 :=
  sound (cert := cert970) (fuel := 1) (by decide +kernel)
#print axioms bounded970

private def cert971 : Certificate := .bands [(3958,4898,311),(4909,6833,630),(6844,7064,73),(7076,7334,91),(7346,8761,468),(8773,9917,381)]
theorem bounded971 : Bounded primes 10 4423 domain971 :=
  sound (cert := cert971) (fuel := 1) (by decide +kernel)
#print axioms bounded971

private def cert972 : Certificate := .bands [(3958,6092,702),(6103,6602,168),(6614,9707,1017),(9718,9917,67)]
theorem bounded972 : Bounded primes 10 4423 domain972 :=
  sound (cert := cert972) (fuel := 1) (by decide +kernel)
#print axioms bounded972

private def cert973 : Certificate := .bands [(3958,7109,1033),(7121,7292,62),(7303,8599,425),(8611,9871,418),(9883,9917,15)]
theorem bounded973 : Bounded primes 10 4423 domain973 :=
  sound (cert := cert973) (fuel := 1) (by decide +kernel)
#print axioms bounded973

end Fleet687.Component.Case10
