import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert1139 : Certificate := .bands [(3958,4478,153),(4489,5198,193),(5212,5636,125),(5647,5987,96),(5998,6767,227),(6779,7607,236),(7619,7636,6),(7648,8419,230)]
theorem bounded1139 : Bounded primes 10 4423 domain1139 :=
  sound (cert := cert1139) (fuel := 1) (by decide +kernel)
#print axioms bounded1139

private def cert1140 : Certificate := .bands [(3958,4357,118),(4372,5582,342),(5594,6794,342),(6806,6938,37),(6949,7754,232),(7768,8419,194)]
theorem bounded1140 : Bounded primes 10 4423 domain1140 :=
  sound (cert := cert1140) (fuel := 1) (by decide +kernel)
#print axioms bounded1140

private def cert1141 : Certificate := .bands [(3958,4099,43),(4111,4307,60),(4318,4531,62),(4544,5087,152),(5098,7496,682),(7507,8102,175),(8116,8132,9),(8143,8306,50),(8318,8419,34)]
theorem bounded1141 : Bounded primes 10 4423 domain1141 :=
  sound (cert := cert1141) (fuel := 1) (by decide +kernel)
#print axioms bounded1141

private def cert1142 : Certificate := .bands [(3958,5548,447),(5561,6218,187),(6229,6418,58),(6431,7264,240),(7277,8252,284),(8263,8419,49)]
theorem bounded1142 : Bounded primes 10 4423 domain1142 :=
  sound (cert := cert1142) (fuel := 1) (by decide +kernel)
#print axioms bounded1142

private def cert1143 : Certificate := .bands [(3958,4684,203),(4696,7064,672),(7076,7292,65),(7303,8419,329)]
theorem bounded1143 : Bounded primes 10 4423 domain1143 :=
  sound (cert := cert1143) (fuel := 1) (by decide +kernel)
#print axioms bounded1143

private def cert1144 : Certificate := .bands [(3958,5756,503),(5767,5869,30),(5881,6452,165),(6463,6913,134),(6926,7874,271),(7888,8194,96),(8207,8419,66)]
theorem bounded1144 : Bounded primes 10 4423 domain1144 :=
  sound (cert := cert1144) (fuel := 1) (by decide +kernel)
#print axioms bounded1144

private def cert1145 : Certificate := .bands [(3958,4514,162),(4526,6833,650),(6844,7178,98),(7193,8419,359)]
theorem bounded1145 : Bounded primes 10 4423 domain1145 :=
  sound (cert := cert1145) (fuel := 1) (by decide +kernel)
#print axioms bounded1145

private def cert1146 : Certificate := .bands [(3958,4106,45),(4118,4624,148),(4643,4973,95),(4987,7937,838),(7948,8419,145)]
theorem bounded1146 : Bounded primes 10 4423 domain1146 :=
  sound (cert := cert1146) (fuel := 1) (by decide +kernel)
#print axioms bounded1146

private def cert1147 : Certificate := .bands [(3958,4481,154),(4492,4919,118),(4931,6977,579),(6988,7234,75),(7246,8419,344)]
theorem bounded1147 : Bounded primes 10 4423 domain1147 :=
  sound (cert := cert1147) (fuel := 1) (by decide +kernel)
#print axioms bounded1147

private def cert1148 : Certificate := .bands [(3958,4079,37),(4091,4166,23),(4178,4832,190),(4843,5039,54),(5051,5989,267),(6001,6341,102),(6352,6602,75),(6614,7352,209),(7363,8419,309)]
theorem bounded1148 : Bounded primes 10 4423 domain1148 :=
  sound (cert := cert1148) (fuel := 1) (by decide +kernel)
#print axioms bounded1148

private def cert1149 : Certificate := .bands [(3958,4457,146),(4468,4603,38),(4616,5297,194),(5308,6287,277),(6298,6514,63),(6527,7039,151),(7052,8168,323),(8179,8419,74)]
theorem bounded1149 : Bounded primes 10 4423 domain1149 :=
  sound (cert := cert1149) (fuel := 1) (by decide +kernel)
#print axioms bounded1149

private def cert1150 : Certificate := .bands [(3958,4309,105),(4321,5009,191),(5021,5444,126),(5458,5584,39),(5596,8419,809)]
theorem bounded1150 : Bounded primes 10 4423 domain1150 :=
  sound (cert := cert1150) (fuel := 1) (by decide +kernel)
#print axioms bounded1150

private def cert1151 : Certificate := .bands [(3958,4259,91),(4271,4688,117),(4699,5354,188),(5366,6056,191),(6067,6403,104),(6416,6572,46),(6583,7268,198),(7286,7703,122),(7717,7738,10),(7751,7823,21),(7834,8402,173),(8413,8419,4)]
theorem bounded1151 : Bounded primes 10 4423 domain1151 :=
  sound (cert := cert1151) (fuel := 1) (by decide +kernel)
#print axioms bounded1151

private def cert1152 : Certificate := .residue 53 [.bands [(3958,5987,561),(5998,8419,685)],.bands [(3958,5402,408),(5413,5506,27),(5518,8419,814)],.bands [(3958,4502,155),(4513,6514,556),(6527,8419,538)],.bands [(3958,4079,36),(4091,5297,340),(5308,6407,310),(6418,7043,173),(7058,7738,196),(7751,8419,193)],.bands [(3958,5087,312),(5098,5191,30),(5206,6038,233),(6049,6938,253),(6949,8419,419)],.bands [(3958,4607,183),(4621,6199,442),(6211,6416,60),(6427,8419,564)],.bands [(3958,4981,288),(4996,5039,14),(5051,5776,206),(5788,5827,13),(5842,6091,71),(6103,7421,369),(7432,8419,287)],.bands [(3958,5674,477),(5686,6836,325),(6847,7264,119),(7277,8419,329)],.bands [(3958,5563,451),(5576,6257,191),(6269,8419,608)],.bands [(3958,4562,172),(4573,5989,393),(6001,6572,166),(6583,8419,520)],.bands [(3958,4457,147),(4468,5354,247),(5366,7636,628),(7648,8419,226)],.bands [(3958,4351,115),(4366,4514,43),(4526,5942,393),(5953,7159,338),(7171,7478,87),(7489,8419,269)],.bands [(3958,5198,347),(5212,7109,531),(7121,8168,296),(8179,8419,73)],.bands [(3958,4622,188),(4633,5417,221),(5428,7741,647),(7754,8419,191)],.bands [(3958,4034,23),(4049,4142,29),(4153,6418,630),(6431,6899,135),(6913,8419,429)],.bands [(3958,4832,246),(4843,5678,233),(5689,6262,162),(6274,8419,608)],.bands [(3958,4307,103),(4318,5041,196),(5053,6374,374),(6386,7268,248),(7286,8419,325)],.bands [(3958,6056,581),(6067,6212,46),(6224,7064,235),(7076,8419,388)],.bands [(3958,6794,792),(6806,8419,457)],.bands [(3958,5582,454),(5594,7591,554),(7603,8284,200),(8296,8419,39)],.bands [(3958,4357,118),(4372,8419,1133)],.bands [(3958,4201,71),(4216,4259,17),(4271,4516,72),(4528,7754,898),(7768,8419,190)],.bands [(3958,4624,189),(4643,5419,221),(5431,8419,839)],.bands [(3958,3992,11),(4003,4787,222),(4798,5636,234),(5647,6218,160),(6229,6904,193),(6922,8419,427)],.bands [(3958,4684,204),(4696,6806,588),(6817,8419,454)],.bands [(3958,4099,43),(4111,4309,60),(4321,7277,818),(7289,8419,327)],.bands [(3958,4528,162),(4541,6376,515),(6389,6752,105),(6763,7232,131),(7244,7496,69),(7507,8419,266)],.bands [(3958,6011,571),(6022,7066,292),(7078,7703,182),(7717,8419,204)],.bands [(3958,4898,264),(4909,7334,673),(7346,8132,226),(8143,8237,32),(8248,8287,14),(8303,8419,37)],.bands [(3958,4478,152),(4489,5584,305),(5597,7178,437),(7193,8419,355)],.bands [(3958,4106,44),(4118,4426,92),(4439,5164,201),(5176,8027,795),(8039,8419,116)],.bands [(3958,4261,90),(4273,6866,719),(6878,8419,438)],.bands [(3958,4633,192),(4646,4688,14),(4699,5009,89),(5021,5483,133),(5494,6913,396),(6926,8419,425)],.bands [(3958,5221,351),(5233,6808,445),(6821,8419,453)],.bands [(3958,7607,1016),(7619,7978,104),(7991,8402,124),(8413,8419,4)],.bands [(3958,6287,645),(6298,6551,75),(6562,6602,15),(6614,7396,220),(7408,7874,135),(7888,8419,158)],.bands [(3959,4531,163),(4544,5546,282),(5557,6494,260),(6508,7234,206),(7246,8194,270),(8207,8419,64)],.bands [(3958,4111,43),(4127,4166,16),(4178,4481,92),(4492,5597,305),(5608,7292,469),(7303,7823,147),(7834,8419,173)],.bands [(3958,5756,500),(5767,7082,368),(7093,7184,29),(7198,8419,352)],.bands [(3958,5867,527),(5878,6341,135),(6352,8252,539),(8263,8419,47)],.bands [(3958,4429,140),(4441,5123,186),(5134,6026,248),(6038,6977,265),(6989,7769,223),(7783,8419,189)],.bands [(3958,4646,192),(4658,4804,46),(4817,6767,548),(6779,6868,26),(6883,8419,437)],.bands [(3958,7298,926),(7309,7937,179),(7948,8419,140)],.bands [(3958,5444,417),(5458,8306,795),(8318,8419,34)],.bands [(3958,4171,62),(4183,4969,220),(4981,7879,808),(7892,8419,160)],.bands [(3958,5548,447),(5561,6346,220),(6361,6452,27),(6463,7247,224),(7258,8198,267),(8212,8417,63)],.bands [(3958,4118,44),(4129,5128,282),(5141,6242,310),(6254,7459,337),(7472,8419,276)],.bands [(3958,6403,682),(6416,7039,174),(7052,7352,87),(7363,8419,305)],.bands [(3958,4919,270),(4931,5659,206),(5671,5869,56),(5881,6932,296),(6947,7622,192),(7633,8254,182),(8269,8419,46)],.bands [(3958,4603,185),(4616,6029,389),(6046,6088,15),(6101,8419,660)],.bands [(3958,4493,154),(4507,5822,363),(5836,8419,727)],.bands [(3958,5561,450),(5573,8419,802)],.bands [(3958,4973,281),(4988,5717,205),(5728,6833,313),(6844,8102,354),(8116,8419,94)]]
theorem bounded1152 : Bounded primes 10 4423 domain1152 :=
  sound (cert := cert1152) (fuel := 2) (by decide +kernel)
#print axioms bounded1152

private def cert1153 : Certificate := .bands [(8431,8488,20),(8501,8594,28)]
theorem bounded1153 : Bounded primes 10 4423 domain1153 :=
  sound (cert := cert1153) (fuel := 1) (by decide +kernel)
#print axioms bounded1153

private def cert1154 : Certificate := .bands [(3958,4493,163),(4507,6346,541),(6361,8594,661)]
theorem bounded1154 : Bounded primes 10 4423 domain1154 :=
  sound (cert := cert1154) (fuel := 1) (by decide +kernel)
#print axioms bounded1154

private def cert1155 : Certificate := .bands [(3958,4309,106),(4321,4684,106),(4696,6418,511),(6431,7421,291),(7432,7757,99),(7768,8453,213),(8464,8594,39)]
theorem bounded1155 : Bounded primes 10 4423 domain1155 :=
  sound (cert := cert1155) (fuel := 1) (by decide +kernel)
#print axioms bounded1155

private def cert1156 : Certificate := .bands [(3958,4204,74),(4216,5756,453),(5767,6494,219),(6508,6977,142),(6988,8594,478)]
theorem bounded1156 : Bounded primes 10 4423 domain1156 :=
  sound (cert := cert1156) (fuel := 1) (by decide +kernel)
#print axioms bounded1156

private def cert1157 : Certificate := .bands [(3958,4351,122),(4366,6056,491),(6067,6833,233),(6844,7607,227),(7619,8594,292)]
theorem bounded1157 : Bounded primes 10 4423 domain1157 :=
  sound (cert := cert1157) (fuel := 1) (by decide +kernel)
#print axioms bounded1157

private def cert1158 : Certificate := .bands [(3958,7234,965),(7246,7459,63),(7472,7979,154),(7991,8237,80),(8248,8594,105)]
theorem bounded1158 : Bounded primes 10 4423 domain1158 :=
  sound (cert := cert1158) (fuel := 1) (by decide +kernel)
#print axioms bounded1158

private def cert1159 : Certificate := .bands [(3958,4502,164),(4513,8201,1081),(8212,8594,117)]
theorem bounded1159 : Bounded primes 10 4423 domain1159 :=
  sound (cert := cert1159) (fuel := 1) (by decide +kernel)
#print axioms bounded1159

private def cert1160 : Certificate := .bands [(3958,6242,674),(6254,6794,163),(6806,6904,33),(6922,8594,497)]
theorem bounded1160 : Bounded primes 10 4423 domain1160 :=
  sound (cert := cert1160) (fuel := 1) (by decide +kernel)
#print axioms bounded1160

private def cert1161 : Certificate := .bands [(3958,5869,562),(5881,5987,34),(5998,6572,174),(6583,8594,594)]
theorem bounded1161 : Bounded primes 10 4423 domain1161 :=
  sound (cert := cert1161) (fuel := 1) (by decide +kernel)
#print axioms bounded1161

private def cert1162 : Certificate := .bands [(3958,6092,624),(6103,6872,230),(6883,8594,507)]
theorem bounded1162 : Bounded primes 10 4423 domain1162 :=
  sound (cert := cert1162) (fuel := 1) (by decide +kernel)
#print axioms bounded1162

private def cert1163 : Certificate := .bands [(3958,4171,66),(4183,4688,148),(4699,5582,263),(5594,7277,498),(7289,8132,253),(8143,8168,11),(8179,8594,125)]
theorem bounded1163 : Bounded primes 10 4423 domain1163 :=
  sound (cert := cert1163) (fuel := 1) (by decide +kernel)
#print axioms bounded1163

private def cert1164 : Certificate := .bands [(3958,5354,411),(5366,5546,56),(5557,7352,528),(7363,7874,151),(7888,8594,214)]
theorem bounded1164 : Bounded primes 10 4423 domain1164 :=
  sound (cert := cert1164) (fuel := 1) (by decide +kernel)
#print axioms bounded1164

private def cert1165 : Certificate := .bands [(3959,4099,45),(4111,4622,149),(4633,6287,489),(6298,6836,161),(6847,7064,65),(7076,8594,451)]
theorem bounded1165 : Bounded primes 10 4423 domain1165 :=
  sound (cert := cert1165) (fuel := 1) (by decide +kernel)
#print axioms bounded1165

private def cert1166 : Certificate := .bands [(8609,8909,94)]
theorem bounded1166 : Bounded primes 10 4423 domain1166 :=
  sound (cert := cert1166) (fuel := 1) (by decide +kernel)
#print axioms bounded1166

private def cert1167 : Certificate := .bands [(3958,7607,1102),(7619,8909,395)]
theorem bounded1167 : Bounded primes 10 4423 domain1167 :=
  sound (cert := cert1167) (fuel := 1) (by decide +kernel)
#print axioms bounded1167

private def cert1168 : Certificate := .bands [(8923,9377,147)]
theorem bounded1168 : Bounded primes 10 4423 domain1168 :=
  sound (cert := cert1168) (fuel := 1) (by decide +kernel)
#print axioms bounded1168

private def cert1169 : Certificate := .bands [(3958,7232,1010),(7244,9377,665)]
theorem bounded1169 : Bounded primes 10 4423 domain1169 :=
  sound (cert := cert1169) (fuel := 1) (by decide +kernel)
#print axioms bounded1169

private def cert1170 : Certificate := .bands [(3958,5506,477),(5518,8132,810),(8143,9377,389)]
theorem bounded1170 : Bounded primes 10 4423 domain1170 :=
  sound (cert := cert1170) (fuel := 1) (by decide +kernel)
#print axioms bounded1170

private def cert1171 : Certificate := .bands [(3958,6407,759),(6418,8791,734),(8803,9377,184)]
theorem bounded1171 : Bounded primes 10 4423 domain1171 :=
  sound (cert := cert1171) (fuel := 1) (by decide +kernel)
#print axioms bounded1171

private def cert1172 : Certificate := .bands [(3958,6452,768),(6463,7109,206),(7121,8663,481),(8674,9077,127),(9088,9377,95)]
theorem bounded1172 : Bounded primes 10 4423 domain1172 :=
  sound (cert := cert1172) (fuel := 1) (by decide +kernel)
#print axioms bounded1172

private def cert1173 : Certificate := .bands [(3959,5756,556),(5767,6416,202),(6427,7352,291),(7363,7396,12),(7408,9377,614)]
theorem bounded1173 : Bounded primes 10 4423 domain1173 :=
  sound (cert := cert1173) (fuel := 1) (by decide +kernel)
#print axioms bounded1173

end Fleet687.Component.Case10
