import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert996 : Certificate := .cut 4351 (.bands [(3958,4351,130)]) (.residue 29 [.bands [(4363,6836,752),(6847,7066,68),(7078,7622,171),(7633,7879,78),(7892,8198,97),(8212,8488,91),(8501,9017,161),(9028,9524,158)],.bands [(4363,5128,232),(5141,6346,369),(6361,9187,873),(9199,9524,103)],.bands [(4363,4516,48),(4528,8552,1232),(8564,9248,214),(9259,9524,87)],.bands [(4363,4898,162),(4909,5507,187),(5518,7247,533),(7258,9524,697)],.bands [(4363,6521,655),(6532,9524,926)],.bands [(4363,5042,203),(5053,5596,171),(5608,6263,203),(6274,6872,188),(6883,7334,139),(7346,7421,24),(7432,9077,510),(9088,9524,140)],.bands [(4363,6029,507),(6044,6494,138),(6508,7771,390),(7783,9524,542)],.bands [(4363,4493,45),(4507,5191,207),(5204,5312,37),(5323,5744,133),(5756,6407,200),(6418,6932,158),(6943,7396,144),(7408,8237,254),(8248,8791,170),(8803,9524,230)],.bands [(4363,5776,432),(5788,7741,600),(7754,9524,547)],.bands [(4363,6416,626),(6427,7109,209),(7121,9524,741)],.bands [(4363,5483,343),(5494,8069,789),(8081,8588,158),(8599,8761,52),(8773,9524,237)],.bands [(4363,5867,462),(5878,6092,67),(6103,6907,248),(6922,7082,49),(7093,9524,749)],.bands [(4363,4502,44),(4513,6212,517),(6224,6242,8),(6254,9523,1005)],.bands [(4366,4622,81),(4633,4937,92),(4948,5402,142),(5413,6011,186),(6022,7232,374),(7243,7459,64),(7471,7979,159),(7991,9287,402),(9298,9407,37),(9419,9524,37)],.bands [(4363,4562,62),(4573,5749,360),(5762,8447,819),(8458,8909,141),(8923,9524,193)],.bands [(4363,5029,202),(5041,5987,292),(5998,6767,242),(6779,7607,254),(7619,8594,302),(8609,9377,238),(9388,9524,48)],.bands [(4363,5314,291),(5326,6794,452),(6808,7757,289),(7768,9524,548)],.bands [(4363,5087,218),(5098,5779,213),(5791,8132,716),(8143,9524,431)],.bands [(4363,6218,563),(6229,6418,61),(6431,9524,954)],.bands [(4363,7064,821),(7076,7292,72),(7303,8072,238),(8083,9497,439),(9508,9524,10)],.bands [(4363,5756,423),(5767,6452,207),(6463,6913,145),(6926,7874,293),(7888,8102,68),(8116,8194,29),(8207,8486,92),(8497,9524,321)],.bands [(4363,4514,48),(4526,6833,703),(6844,7181,105),(7192,9122,592),(9133,9208,28),(9221,9524,97)],.bands [(4363,4624,81),(4639,6802,664),(6814,7937,343),(7948,9524,492)],.bands [(4363,4919,170),(4931,6977,623),(6988,9182,679),(9194,9409,67),(9421,9524,37)],.bands [(4363,5123,231),(5134,5989,266),(6001,6602,186),(6614,7352,228),(7363,9524,669)],.bands [(4363,5297,284),(5308,6514,368),(6529,8168,507),(8179,8599,131),(8611,9524,290)],.bands [(4363,5444,330),(5458,6026,176),(6038,7331,400),(7342,7418,23),(7429,8719,400),(8731,9524,250)],.bands [(4363,5354,301),(5366,6056,210),(6067,7738,515),(7751,7823,24),(7834,8402,179),(8413,9524,346)],.bands [(4363,8258,1188),(8269,9524,390)]])
theorem bounded996 : Bounded primes 10 4423 domain996 :=
  sound (cert := cert996) (fuel := 3) (by decide +kernel)
#print axioms bounded996

private def cert997 : Certificate := .bands [(3958,6212,714),(6224,7607,440),(7619,9524,612)]
theorem bounded997 : Bounded primes 10 4423 domain997 :=
  sound (cert := cert997) (fuel := 1) (by decide +kernel)
#print axioms bounded997

private def cert998 : Certificate := .bands [(3958,7082,987),(7093,9524,781)]
theorem bounded998 : Bounded primes 10 4423 domain998 :=
  sound (cert := cert998) (fuel := 1) (by decide +kernel)
#print axioms bounded998

private def cert1001 : Certificate := .bands [(3958,4624,206),(4643,7292,822),(7303,9377,649)]
theorem bounded1001 : Bounded primes 10 4423 domain1001 :=
  sound (cert := cert1001) (fuel := 1) (by decide +kernel)
#print axioms bounded1001

private def cert1002 : Certificate := .bands [(3958,7622,1129),(7633,8486,271),(8497,9377,276)]
theorem bounded1002 : Bounded primes 10 4423 domain1002 :=
  sound (cert := cert1002) (fuel := 1) (by decide +kernel)
#print axioms bounded1002

private def cert1003 : Certificate := .bands [(3958,6514,787),(6527,7741,381),(7754,8237,151),(8248,9377,357)]
theorem bounded1003 : Bounded primes 10 4423 domain1003 :=
  sound (cert := cert1003) (fuel := 1) (by decide +kernel)
#print axioms bounded1003

private def cert1004 : Certificate := .bands [(3958,5987,627),(5998,7334,416),(7346,8402,332),(8413,9182,241),(9193,9377,60)]
theorem bounded1004 : Bounded primes 10 4423 domain1004 :=
  sound (cert := cert1004) (fuel := 1) (by decide +kernel)
#print axioms bounded1004

private def cert1005 : Certificate := .bands [(3958,4307,111),(4318,4919,185),(4931,7459,785),(7471,7706,77),(7717,9377,520)]
theorem bounded1005 : Bounded primes 10 4423 domain1005 :=
  sound (cert := cert1005) (fuel := 1) (by decide +kernel)
#print axioms bounded1005

private def cert1006 : Certificate := .bands [(3958,7421,1068),(7432,9377,609)]
theorem bounded1006 : Bounded primes 10 4423 domain1006 :=
  sound (cert := cert1006) (fuel := 1) (by decide +kernel)
#print axioms bounded1006

private def cert1007 : Certificate := .bands [(3958,4099,49),(4111,4514,126),(4526,5867,416),(5878,6602,226),(6614,9377,862)]
theorem bounded1007 : Bounded primes 10 4423 domain1007 :=
  sound (cert := cert1007) (fuel := 1) (by decide +kernel)
#print axioms bounded1007

private def cert1008 : Certificate := .bands [(3958,4142,60),(4153,4261,37),(4273,6767,774),(6779,7874,337),(7888,8201,102),(8212,8447,81),(8458,9224,240),(9236,9377,47)]
theorem bounded1008 : Bounded primes 10 4423 domain1008 :=
  sound (cert := cert1008) (fuel := 1) (by decide +kernel)
#print axioms bounded1008

private def cert1009 : Certificate := .bands [(3958,5041,334),(5053,5087,13),(5098,5659,179),(5671,9377,1150)]
theorem bounded1009 : Bounded primes 10 4423 domain1009 :=
  sound (cert := cert1009) (fuel := 1) (by decide +kernel)
#print axioms bounded1009

private def cert1010 : Certificate := .bands [(3958,6932,919),(6943,7178,77),(7192,9377,681)]
theorem bounded1010 : Bounded primes 10 4423 domain1010 :=
  sound (cert := cert1010) (fuel := 1) (by decide +kernel)
#print axioms bounded1010

private def cert1011 : Certificate := .bands [(3958,4633,209),(4646,7757,963),(7768,8488,231),(8501,9377,273)]
theorem bounded1011 : Bounded primes 10 4423 domain1011 :=
  sound (cert := cert1011) (fuel := 1) (by decide +kernel)
#print axioms bounded1011

private def cert1012 : Certificate := .bands [(3958,4106,50),(4117,4351,77),(4363,6031,515),(6044,6403,117),(6416,7264,264),(7276,9377,655)]
theorem bounded1012 : Bounded primes 10 4423 domain1012 :=
  sound (cert := cert1012) (fuel := 1) (by decide +kernel)
#print axioms bounded1012

private def cert1013 : Certificate := .bands [(3958,5009,324),(5021,5989,304),(6001,9377,1047)]
theorem bounded1013 : Bounded primes 10 4423 domain1013 :=
  sound (cert := cert1013) (fuel := 1) (by decide +kernel)
#print axioms bounded1013

private def cert1014 : Certificate := .bands [(3958,4309,111),(4321,6977,821),(6988,9377,743)]
theorem bounded1014 : Bounded primes 10 4423 domain1014 :=
  sound (cert := cert1014) (fuel := 1) (by decide +kernel)
#print axioms bounded1014

private def cert1015 : Certificate := .bands [(3958,5297,413),(5308,7064,544),(7076,9377,715)]
theorem bounded1015 : Bounded primes 10 4423 domain1015 :=
  sound (cert := cert1015) (fuel := 1) (by decide +kernel)
#print axioms bounded1015

private def cert1016 : Certificate := .bands [(3958,5869,592),(5881,6242,114),(6254,8168,590),(8179,9377,379)]
theorem bounded1016 : Bounded primes 10 4423 domain1016 :=
  sound (cert := cert1016) (fuel := 1) (by decide +kernel)
#print axioms bounded1016

private def cert1017 : Certificate := .bands [(3958,4516,175),(4528,4562,13),(4573,7879,1019),(7892,9377,467)]
theorem bounded1017 : Bounded primes 10 4423 domain1017 :=
  sound (cert := cert1017) (fuel := 1) (by decide +kernel)
#print axioms bounded1017

private def cert1020 : Certificate := .bands [(3958,4034,25),(4049,6011,592),(6022,7421,424),(7432,8909,455)]
theorem bounded1020 : Bounded primes 10 4423 domain1020 :=
  sound (cert := cert1020) (fuel := 1) (by decide +kernel)
#print axioms bounded1020

private def cert1021 : Certificate := .bands [(3958,6572,789),(6583,8909,707)]
theorem bounded1021 : Bounded primes 10 4423 domain1021 :=
  sound (cert := cert1021) (fuel := 1) (by decide +kernel)
#print axioms bounded1021

private def cert1022 : Certificate := .bands [(3958,5402,436),(5413,5546,42),(5557,7184,495),(7198,8909,521)]
theorem bounded1022 : Bounded primes 10 4423 domain1022 :=
  sound (cert := cert1022) (fuel := 1) (by decide +kernel)
#print axioms bounded1022

private def cert1023 : Certificate := .bands [(3958,5869,577),(5881,8552,817),(8564,8909,105)]
theorem bounded1023 : Bounded primes 10 4423 domain1023 :=
  sound (cert := cert1023) (fuel := 1) (by decide +kernel)
#print axioms bounded1023

private def cert1024 : Certificate := .bands [(3958,4514,167),(4526,6767,686),(6779,6907,40),(6922,7706,238),(7717,7757,14),(7768,8909,350)]
theorem bounded1024 : Bounded primes 10 4423 domain1024 :=
  sound (cert := cert1024) (fuel := 1) (by decide +kernel)
#print axioms bounded1024

private def cert1025 : Certificate := .bands [(3958,5354,420),(5366,8786,1039),(8803,8909,36)]
theorem bounded1025 : Bounded primes 10 4423 domain1025 :=
  sound (cert := cert1025) (fuel := 1) (by decide +kernel)
#print axioms bounded1025

private def cert1026 : Certificate := .bands [(3958,7234,990),(7246,8132,268),(8143,8909,236)]
theorem bounded1026 : Bounded primes 10 4423 domain1026 :=
  sound (cert := cert1026) (fuel := 1) (by decide +kernel)
#print axioms bounded1026

private def cert1027 : Certificate := .bands [(3958,6346,721),(6361,8909,776)]
theorem bounded1027 : Bounded primes 10 4423 domain1027 :=
  sound (cert := cert1027) (fuel := 1) (by decide +kernel)
#print axioms bounded1027

private def cert1028 : Certificate := .bands [(3958,4562,183),(4573,8599,1220),(8611,8909,93)]
theorem bounded1028 : Bounded primes 10 4423 domain1028 :=
  sound (cert := cert1028) (fuel := 1) (by decide +kernel)
#print axioms bounded1028

private def cert1029 : Certificate := .bands [(3958,5597,493),(5608,8909,1003)]
theorem bounded1029 : Bounded primes 10 4423 domain1029 :=
  sound (cert := cert1029) (fuel := 1) (by decide +kernel)
#print axioms bounded1029

private def cert1030 : Certificate := .bands [(3959,5221,376),(5233,7334,643),(7346,8419,329),(8431,8909,145)]
theorem bounded1030 : Bounded primes 10 4423 domain1030 :=
  sound (cert := cert1030) (fuel := 1) (by decide +kernel)
#print axioms bounded1030

private def cert1031 : Certificate := .bands [(3958,5548,481),(5561,8909,1012)]
theorem bounded1031 : Bounded primes 10 4423 domain1031 :=
  sound (cert := cert1031) (fuel := 1) (by decide +kernel)
#print axioms bounded1031

private def cert1032 : Certificate := .bands [(3958,4142,57),(4153,5039,266),(5051,8909,1174)]
theorem bounded1032 : Bounded primes 10 4423 domain1032 :=
  sound (cert := cert1032) (fuel := 1) (by decide +kernel)
#print axioms bounded1032

private def cert1033 : Certificate := .bands [(3958,6913,896),(6926,7292,113),(7303,7622,99),(7633,8909,389)]
theorem bounded1033 : Bounded primes 10 4423 domain1033 :=
  sound (cert := cert1033) (fuel := 1) (by decide +kernel)
#print axioms bounded1033

private def cert1034 : Certificate := .bands [(3958,4516,171),(4528,5506,297),(5518,6212,213),(6224,8909,818)]
theorem bounded1034 : Bounded primes 10 4423 domain1034 :=
  sound (cert := cert1034) (fuel := 1) (by decide +kernel)
#print axioms bounded1034

private def cert1035 : Certificate := .bands [(3958,6403,740),(6416,7247,254),(7258,8909,501)]
theorem bounded1035 : Bounded primes 10 4423 domain1035 :=
  sound (cert := cert1035) (fuel := 1) (by decide +kernel)
#print axioms bounded1035

private def cert1036 : Certificate := .bands [(3958,4478,162),(4489,4898,122),(4909,5087,53),(5098,6494,429),(6508,6872,114),(6883,7064,56),(7076,8909,558)]
theorem bounded1036 : Bounded primes 10 4423 domain1036 :=
  sound (cert := cert1036) (fuel := 1) (by decide +kernel)
#print axioms bounded1036

private def cert1037 : Certificate := .bands [(3958,4099,46),(4111,7109,906),(7121,8909,543)]
theorem bounded1037 : Bounded primes 10 4423 domain1037 :=
  sound (cert := cert1037) (fuel := 1) (by decide +kernel)
#print axioms bounded1037

private def cert1038 : Certificate := .bands [(3958,4622,202),(4633,6263,494),(6274,8237,597),(8248,8909,201)]
theorem bounded1038 : Bounded primes 10 4423 domain1038 :=
  sound (cert := cert1038) (fuel := 1) (by decide +kernel)
#print axioms bounded1038

private def cert1039 : Certificate := .bands [(3958,6452,751),(6463,8909,744)]
theorem bounded1039 : Bounded primes 10 4423 domain1039 :=
  sound (cert := cert1039) (fuel := 1) (by decide +kernel)
#print axioms bounded1039

private def cert1040 : Certificate := .bands [(3958,5987,611),(5998,6218,71),(6229,8909,814)]
theorem bounded1040 : Bounded primes 10 4423 domain1040 :=
  sound (cert := cert1040) (fuel := 1) (by decide +kernel)
#print axioms bounded1040

private def cert1041 : Certificate := .bands [(3958,6833,867),(6844,8909,629)]
theorem bounded1041 : Bounded primes 10 4423 domain1041 :=
  sound (cert := cert1041) (fuel := 1) (by decide +kernel)
#print axioms bounded1041

private def cert1042 : Certificate := .bands [(3958,4106,47),(4118,5041,276),(5053,6031,301),(6046,8909,871)]
theorem bounded1042 : Bounded primes 10 4423 domain1042 :=
  sound (cert := cert1042) (fuel := 1) (by decide +kernel)
#print axioms bounded1042

private def cert1043 : Certificate := .bands [(3958,7396,1037),(7408,7771,112),(7783,8909,347)]
theorem bounded1043 : Bounded primes 10 4423 domain1043 :=
  sound (cert := cert1043) (fuel := 1) (by decide +kernel)
#print axioms bounded1043

private def cert1044 : Certificate := .bands [(3958,4481,162),(4492,6407,580),(6418,8102,507),(8116,8663,171),(8674,8909,74)]
theorem bounded1044 : Bounded primes 10 4423 domain1044 :=
  sound (cert := cert1044) (fuel := 1) (by decide +kernel)
#print axioms bounded1044

private def cert1045 : Certificate := .cut 4204 (.bands [(3958,4204,78)]) (.residue 29 [.bands [(4216,6836,760),(6847,7066,68),(7078,7622,165),(7633,7879,74),(7892,8147,81),(8158,8201,15),(8212,8488,88),(8501,8909,119)],.bands [(4216,6346,621),(6361,7184,245),(7198,8663,434),(8674,8909,71)],.bands [(4216,4516,90),(4528,7421,846),(7432,8552,334),(8564,8909,102)],.bands [(4216,4633,123),(4646,4898,76),(4909,5506,178),(5518,7247,510),(7258,8726,433),(8737,8909,49)],.bands [(4216,5801,461),(5812,8909,911)],.bands [(4216,5041,239),(5053,5597,163),(5608,6263,194),(6274,6872,179),(6883,7334,136),(7346,8909,461)],.bands [(4216,6031,531),(6046,6494,133),(6508,7771,373),(7783,8906,333)],.bands [(4216,4351,43),(4366,4493,42),(4507,5191,201),(5204,5221,7),(5233,6407,347),(6418,6932,150),(6943,7396,139),(7408,8237,245),(8248,8786,163),(8803,8909,33)],.bands [(4216,4261,18),(4273,5944,488),(5956,6791,247),(6802,7741,279),(7754,8909,340)],.bands [(4216,5546,388),(5557,6416,257),(6427,7109,201),(7121,8909,523)],.bands [(4216,5483,369),(5494,8588,910),(8599,8761,50),(8773,8909,40)],.bands [(4217,5659,422),(5671,5867,61),(5878,6092,64),(6103,6907,240),(6922,7082,49),(7093,8909,533)],.bands [(4216,4502,86),(4513,6212,495),(6224,6242,7),(6254,6649,119),(6661,8909,660)],.bands [(4216,4622,123),(4633,5402,227),(5413,6011,175),(6022,7232,360),(7244,7459,61),(7471,8419,284),(8431,8909,140)],.bands [(4216,4562,103),(4573,4969,116),(4981,6038,311),(6049,8447,707),(8458,8909,133)],.bands [(4216,4478,81),(4489,5987,432),(5998,6767,233),(6779,7607,245),(7619,7636,6),(7648,8594,285),(8609,8909,89)],.bands [(4216,4357,45),(4369,6794,707),(6806,7757,281),(7768,8909,337)],.bands [(4216,4307,30),(4318,5087,223),(5098,5234,43),(5246,7496,662),(7507,8102,176),(8116,8132,9),(8143,8909,225)],.bands [(4216,5548,386),(5561,6218,195),(6232,6418,60),(6431,6509,24),(6521,7264,223),(7276,8252,288),(8263,8909,189)],.bands [(4216,4684,136),(4696,5468,230),(5479,7064,464),(7076,7292,68),(7303,8909,474)],.bands [(4216,5612,408),(5624,5756,41),(5767,5869,31),(5881,6452,169),(6463,6913,135),(6926,7442,155),(7453,7873,126),(7888,8486,184),(8497,8909,120)],.bands [(4216,4514,90),(4526,6833,672),(6844,7178,104),(7193,8909,504)],.bands [(4216,4624,123),(4643,7937,962),(7948,8909,287)],.bands [(4216,4481,82),(4492,4919,124),(4931,6977,596),(6988,7234,79),(7246,8909,489)],.bands [(4216,5039,241),(5051,5989,277),(6001,6602,179),(6614,7352,220),(7363,8909,455)],.bands [(4216,5297,316),(5308,6514,351),(6527,8168,485),(8179,8599,127),(8611,8909,89)],.bands [(4216,4309,31),(4321,5009,198),(5021,5237,66),(5249,5444,65),(5458,6224,225),(6236,8719,733),(8732,8909,52)],.bands [(4216,4259,16),(4271,4688,122),(4699,5354,194),(5366,5471,33),(5482,6056,166),(6067,6403,108),(6416,6572,45),(6583,7706,334),(7717,7738,10),(7751,7823,22),(7834,8402,174),(8413,8867,134),(8878,8909,11)],.bands [(4216,5942,507),(5953,8783,833),(8794,8909,34)]])
theorem bounded1045 : Bounded primes 10 4423 domain1045 :=
  sound (cert := cert1045) (fuel := 3) (by decide +kernel)
#print axioms bounded1045

private def cert1046 : Certificate := .bands [(3958,5659,514),(5671,6416,228),(6427,7066,197),(7078,7823,226),(7834,8761,289),(8773,8908,42)]
theorem bounded1046 : Bounded primes 10 4423 domain1046 :=
  sound (cert := cert1046) (fuel := 1) (by decide +kernel)
#print axioms bounded1046

private def cert1047 : Certificate := .bands [(3958,4624,200),(4643,6602,596),(6614,6977,112),(6988,8909,585)]
theorem bounded1047 : Bounded primes 10 4423 domain1047 :=
  sound (cert := cert1047) (fuel := 1) (by decide +kernel)
#print axioms bounded1047

private def cert1048 : Certificate := .bands [(3958,5191,372),(5204,5756,171),(5767,7636,566),(7648,8486,261),(8497,8909,126)]
theorem bounded1048 : Bounded primes 10 4423 domain1048 :=
  sound (cert := cert1048) (fuel := 1) (by decide +kernel)
#print axioms bounded1048

private def cert1049 : Certificate := .bands [(3958,4111,48),(4127,5989,563),(6001,6836,258),(6847,6932,28),(6943,7352,129),(7363,8201,256),(8212,8252,16),(8263,8909,200)]
theorem bounded1049 : Bounded primes 10 4423 domain1049 :=
  sound (cert := cert1049) (fuel := 1) (by decide +kernel)
#print axioms bounded1049

private def cert1050 : Certificate := .bands [(3958,6038,625),(6049,7264,374),(7276,7874,179),(7888,8909,315)]
theorem bounded1050 : Bounded primes 10 4423 domain1050 :=
  sound (cert := cert1050) (fuel := 1) (by decide +kernel)
#print axioms bounded1050

end Fleet687.Component.Case10
