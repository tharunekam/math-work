import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert1217 : Certificate := .bands [(2956,3932,336),(3943,5987,703),(5998,9407,1168),(9418,9917,175)]
theorem bounded1217 : Bounded primes 10 4423 domain1217 :=
  sound (cert := cert1217) (fuel := 1) (by decide +kernel)
#print axioms bounded1217

private def cert1218 : Certificate := .bands [(2956,4309,461),(4321,5756,496),(5767,8132,813),(8143,9917,611)]
theorem bounded1218 : Bounded primes 10 4423 domain1218 :=
  sound (cert := cert1218) (fuel := 1) (by decide +kernel)
#print axioms bounded1218

private def cert1219 : Certificate := .bands [(2956,4142,405),(4153,6346,758),(6359,8588,766),(8599,9557,333),(9571,9917,122)]
theorem bounded1219 : Bounded primes 10 4423 domain1219 :=
  sound (cert := cert1219) (fuel := 1) (by decide +kernel)
#print axioms bounded1219

private def cert1220 : Certificate := .bands [(2956,4562,554),(4573,4622,19),(4633,7772,1075),(7783,8552,270),(8564,9917,465)]
theorem bounded1220 : Bounded primes 10 4423 domain1220 :=
  sound (cert := cert1220) (fuel := 1) (by decide +kernel)
#print axioms bounded1220

private def cert1221 : Certificate := .bands [(2956,3254,104),(3266,6767,1207),(6779,7109,115),(7121,7334,77),(7346,7739,137),(7751,9917,747)]
theorem bounded1221 : Bounded primes 10 4423 domain1221 :=
  sound (cert := cert1221) (fuel := 1) (by decide +kernel)
#print axioms bounded1221

private def cert1223 : Certificate := .bands [(2956,4204,427)]
theorem bounded1223 : Bounded primes 10 4423 domain1223 :=
  sound (cert := cert1223) (fuel := 1) (by decide +kernel)
#print axioms bounded1223

private def cert1226 : Certificate := .bands [(4216,4429,76),(4441,5191,250),(5204,6179,327),(6191,7607,464),(7619,7741,44),(7753,8761,335)]
theorem bounded1226 : Bounded primes 10 4423 domain1226 :=
  sound (cert := cert1226) (fuel := 1) (by decide +kernel)
#print axioms bounded1226

private def cert1227 : Certificate := .bands [(4216,4622,139),(4633,5627,328),(5638,6416,257),(6427,6872,153),(6883,8552,550),(8564,8761,65)]
theorem bounded1227 : Bounded primes 10 4423 domain1227 :=
  sound (cert := cert1227) (fuel := 1) (by decide +kernel)
#print axioms bounded1227

private def cert1228 : Certificate := .bands [(4216,5402,392),(5413,8761,1100)]
theorem bounded1228 : Bounded primes 10 4423 domain1228 :=
  sound (cert := cert1228) (fuel := 1) (by decide +kernel)
#print axioms bounded1228

private def cert1229 : Certificate := .residue 31 [.bands [(4217,4307,32),(4318,7562,1033),(7573,8761,379)],.bands [(4216,5948,554),(5959,6416,148),(6427,7741,421),(7753,7841,31),(7853,8552,226),(8564,8761,64)],.bands [(4216,4526,105),(4538,5297,242),(5308,8761,1097)],.bands [(4216,4769,180),(4783,5549,244),(5561,8303,872),(8314,8761,146)],.bands [(4216,5794,504),(5806,6599,255),(6613,8761,687)],.bands [(4216,4372,53),(4384,4622,79),(4633,6572,617),(6584,8761,695)],.bands [(4216,4429,71),(4441,5987,494),(5998,7037,334),(7048,8761,545)],.bands [(4216,8402,1331),(8413,8588,59),(8599,8761,54)],.bands [(4216,5087,281),(5098,6977,597),(6988,8761,564)],.bands [(4216,4309,35),(4321,6668,751),(6679,6917,79),(6928,7564,206),(7576,8761,375)],.bands [(4216,4562,116),(4573,6452,595),(6463,7817,437),(7828,7844,7),(7858,8284,137),(8296,8761,150)],.bands [(4216,7232,958),(7243,8761,485)],.bands [(4216,4528,101),(4541,5552,325),(5563,8594,961),(8608,8761,54)],.bands [(4216,4376,55),(4387,5123,238),(5134,5402,88),(5413,8761,1064)],.bands [(4216,4624,134),(4637,6056,451),(6067,6767,229),(6779,7354,185),(7366,7886,169),(7897,8761,277)],.bands [(4216,5989,568),(6001,7109,354),(7121,8132,325),(8143,8761,199)],.bands [(4216,4601,126),(4612,6242,521),(6254,7544,412),(7556,8761,383)],.bands [(4216,6026,577),(6037,8194,689),(8207,8761,178)],.bands [(4216,6179,628),(6191,7607,450),(7619,8761,364)],.bands [(4216,4294,31),(4306,5128,263),(5141,8759,1152)],.bands [(4216,7082,912),(7093,8761,532)],.bands [(4216,5191,312),(5204,8171,945),(8182,8761,186)],.bands [(4216,4883,218),(4894,7739,904),(7751,8761,320)],.bands [(4216,4666,147),(4678,7888,1025),(7901,8761,274)],.bands [(4216,4604,128),(4616,5444,264),(5458,5567,36),(5578,7396,584),(7408,7706,98),(7717,8761,333)],.bands [(4216,5627,453),(5641,6092,145),(6103,8761,847)],.bands [(4216,5507,413),(5518,7334,585),(7346,8299,303),(8311,8761,146)],.bands [(4216,4427,71),(4439,5756,422),(5767,6872,353),(6883,8761,598)],.bands [(4216,4982,245),(4996,6346,434),(6359,7772,451),(7783,8234,144),(8248,8761,167)],.bands [(4216,8174,1259),(8186,8761,185)],.bands [(4216,6407,700),(6418,8761,745)]]
theorem bounded1229 : Bounded primes 10 4423 domain1229 :=
  sound (cert := cert1229) (fuel := 2) (by decide +kernel)
#print axioms bounded1229

private def cert1230 : Certificate := .bands [(4216,6346,699),(6359,7772,471),(7783,8761,319)]
theorem bounded1230 : Bounded primes 10 4423 domain1230 :=
  sound (cert := cert1230) (fuel := 1) (by decide +kernel)
#print axioms bounded1230

private def cert1231 : Certificate := .bands [(4216,5794,518),(5806,7037,409),(7048,7334,96),(7346,8761,469)]
theorem bounded1231 : Bounded primes 10 4423 domain1231 :=
  sound (cert := cert1231) (fuel := 1) (by decide +kernel)
#print axioms bounded1231

private def cert1232 : Certificate := .bands [(4216,4373,57),(4384,6092,560),(6103,6599,166),(6613,7564,320),(7576,8761,386)]
theorem bounded1232 : Bounded primes 10 4423 domain1232 :=
  sound (cert := cert1232) (fuel := 1) (by decide +kernel)
#print axioms bounded1232

private def cert1233 : Certificate := .bands [(4217,4528,106),(4541,7109,843),(7121,8284,385),(8296,8761,154)]
theorem bounded1233 : Bounded primes 10 4423 domain1233 :=
  sound (cert := cert1233) (fuel := 1) (by decide +kernel)
#print axioms bounded1233

private def cert1234 : Certificate := .cut 4307 (.bands [(4216,4307,34)]) (.residue 31 [.bands [(4318,5822,480),(5833,7562,553),(7573,8761,380)],.bands [(4318,5948,520),(5959,6416,148),(6427,7741,422),(7753,8552,260),(8566,8761,61)],.bands [(4318,4526,70),(4538,5297,243),(5308,5449,48),(5461,7247,572),(7258,7591,109),(7603,8761,367)],.bands [(4318,4768,147),(4783,5549,244),(5561,8761,1021)],.bands [(4318,5794,470),(5806,6599,256),(6613,8651,653),(8662,8761,34)],.bands [(4318,4373,22),(4384,4622,79),(4633,8761,1311)],.bands [(4318,4429,40),(4441,5987,494),(5998,7037,333),(7048,8306,401),(8317,8761,143)],.bands [(4318,8402,1296),(8413,8588,58),(8599,8761,54)],.bands [(4318,5087,250),(5098,6976,596),(6988,7066,28),(7078,8761,537)],.bands [(4321,7564,1036),(7576,8761,375)],.bands [(4318,4561,83),(4573,6452,597),(6463,7846,444),(7858,8284,138),(8296,8557,87),(8572,8761,61)],.bands [(4318,7232,926),(7243,8761,484)],.bands [(4318,4528,68),(4541,5552,325),(5563,6581,325),(6592,7757,375),(7768,8594,263),(8608,8761,53)],.bands [(4318,4376,23),(4387,5402,324),(5414,8761,1063)],.bands [(4318,4624,103),(4637,6056,453),(6067,6767,227),(6779,8761,631)],.bands [(4318,5989,535),(6001,7109,354),(7121,8132,324),(8143,8761,199)],.bands [(4318,6242,616),(6254,8761,794)],.bands [(4318,8072,1196),(8083,8194,38),(8207,8761,176)],.bands [(4318,6179,596),(6191,7607,449),(7619,7888,88),(7901,8761,276)],.bands [(4318,4787,151),(4798,8759,1260)],.residue 29 [.bands [(4318,4982,206),(4996,7066,637),(7078,8761,515)],.bands [(4318,4604,89),(4616,5794,362),(5806,6346,170),(6359,6581,69),(6593,8663,639),(8674,8761,29)],.bands [(4318,4429,40),(4441,5479,314),(5491,7421,594),(7432,8287,270),(8299,8552,83),(8566,8761,59)],.bands [(4318,5506,364),(5518,8759,997)],.bands [(4318,4526,66),(4538,5657,345),(5669,7564,587),(7576,7888,96),(7901,8174,89),(8186,8761,177)],.bands [(4318,4376,23),(4387,5567,357),(5578,6872,402),(6883,7334,138),(7346,8761,438)],.bands [(4318,5449,347),(5461,6497,318),(6508,7247,231),(7258,7772,159),(7783,8761,302)],.bands [(4318,5191,271),(5204,6407,373),(6418,7396,300),(7408,8237,259),(8248,8761,159)],.bands [(4318,4787,146),(4798,5948,357),(5959,6554,188),(6568,7741,360),(7753,8761,311)],.bands [(4318,6416,645),(6427,7109,212),(7121,8761,504)],.bands [(4318,5627,402),(5638,6179,173),(6191,6584,120),(6596,8588,615),(8599,8761,50)],.bands [(4318,6092,548),(6106,7082,302),(7093,8557,452),(8572,8651,25),(8662,8761,33)],.bands [(4318,4766,139),(4777,6242,452),(6254,8303,629),(8314,8761,140)],.bands [(4318,4622,96),(4633,5402,241),(5416,5549,42),(5561,7232,517),(7244,7892,197),(7906,8761,266)],.bands [(4318,4528,67),(4541,4561,10),(4573,5659,333),(5672,8447,856),(8458,8761,91)],.bands [(4318,5987,514),(5998,6212,72),(6224,6767,168),(6779,7607,256),(7619,8072,142),(8083,8594,161),(8608,8761,49)],.bands [(4318,4853,168),(4864,8761,1190)],.bands [(4318,4883,176),(4894,5087,64),(5098,8102,918),(8114,8132,9),(8143,8761,193)],.bands [(4318,7264,904),(7277,8761,456)],.bands [(4318,7064,842),(7076,7757,211),(7768,8761,309)],.bands [(4318,5756,442),(5767,6452,213),(6463,8306,570),(8317,8761,140)],.bands [(4318,4427,40),(4439,4768,100),(4783,8077,1012),(8089,8761,212)],.bands [(4318,4624,96),(4637,5552,284),(5563,8284,838),(8296,8761,144)],.bands [(4318,6311,610),(6322,6976,205),(6988,7234,76),(7246,7846,189),(7858,8194,108),(8207,8761,172)],.bands [(4318,5989,515),(6001,6599,187),(6613,7178,179),(7192,7562,118),(7573,8761,364)],.bands [(4318,5297,305),(5308,6284,303),(6296,7037,230),(7048,8171,347),(8182,8761,178)],.bands [(4321,4373,21),(4384,5444,325),(5458,8761,1013)],.bands [(4318,6056,534),(6067,6403,108),(6416,7268,262),(7279,7706,136),(7717,7738,8),(7751,8402,206),(8413,8761,107)],.bands [(4318,5822,462),(5833,7591,543),(7603,8761,355)]],.bands [(4318,5191,280),(5204,6212,328),(6224,6554,106),(6568,8171,513),(8182,8761,184)],.bands [(4318,4883,182),(4894,7739,907),(7751,8761,320)],.bands [(4318,8077,1198),(8089,8761,213)],.bands [(4318,4604,95),(4616,5444,264),(5458,7396,619),(7408,8761,434)],.bands [(4318,4766,147),(4777,5627,273),(5638,6092,147),(6106,8761,844)],.bands [(4318,5507,380),(5518,7181,534),(7192,7334,48),(7346,8761,452)],.bands [(4318,4427,40),(4439,5479,329),(5491,5756,89),(5767,6284,170),(6296,6872,186),(6883,7892,322),(7906,8761,276)],.bands [(4318,4982,213),(4996,6346,434),(6359,7772,452),(7783,8237,146),(8248,8761,165)],.bands [(4318,7064,877),(7076,8174,353),(8186,8303,39),(8314,8761,144)],.bands [(4318,6407,667),(6418,8761,745)]])
theorem bounded1234 : Bounded primes 10 4423 domain1234 :=
  sound (cert := cert1234) (fuel := 4) (by decide +kernel)
#print axioms bounded1234

private def cert1235 : Certificate := .bands [(4216,5087,289),(5098,5549,151),(5561,5987,143),(5998,8171,717),(8182,8237,20),(8248,8761,171)]
theorem bounded1235 : Bounded primes 10 4423 domain1235 :=
  sound (cert := cert1235) (fuel := 1) (by decide +kernel)
#print axioms bounded1235

private def cert1236 : Certificate := .bands [(4216,4624,139),(4637,6056,469),(6067,6767,232),(6779,7846,356),(7858,8761,296)]
theorem bounded1236 : Bounded primes 10 4423 domain1236 :=
  sound (cert := cert1236) (fuel := 1) (by decide +kernel)
#print axioms bounded1236

private def cert1238 : Certificate := .bands [(4216,4696,158),(4709,5507,255),(5518,8761,1036)]
theorem bounded1238 : Bounded primes 10 4423 domain1238 :=
  sound (cert := cert1238) (fuel := 1) (by decide +kernel)
#print axioms bounded1238

private def cert1239 : Certificate := .bands [(4216,6767,815),(6779,7247,153),(7258,8761,482)]
theorem bounded1239 : Bounded primes 10 4423 domain1239 :=
  sound (cert := cert1239) (fuel := 1) (by decide +kernel)
#print axioms bounded1239

private def cert1240 : Certificate := .bands [(4216,5549,429),(5561,6212,212),(6224,7396,373),(7408,8761,437)]
theorem bounded1240 : Bounded primes 10 4423 domain1240 :=
  sound (cert := cert1240) (fuel := 1) (by decide +kernel)
#print axioms bounded1240

private def cert1242 : Certificate := .bands [(4217,4307,31),(4318,7562,1004),(7573,8761,370)]
theorem bounded1242 : Bounded primes 10 4423 domain1242 :=
  sound (cert := cert1242) (fuel := 1) (by decide +kernel)
#print axioms bounded1242

private def cert1243 : Certificate := .bands [(4216,5948,541),(5959,6416,143),(6427,7622,371),(7633,7741,38),(7753,8552,251),(8564,8761,62)]
theorem bounded1243 : Bounded primes 10 4423 domain1243 :=
  sound (cert := cert1243) (fuel := 1) (by decide +kernel)
#print axioms bounded1243

private def cert1244 : Certificate := .bands [(4216,4526,100),(4538,4922,123),(4934,5297,113),(5308,6011,224),(6022,8761,843)]
theorem bounded1244 : Bounded primes 10 4423 domain1244 :=
  sound (cert := cert1244) (fuel := 1) (by decide +kernel)
#print axioms bounded1244

private def cert1245 : Certificate := .bands [(4216,4769,176),(4783,5549,239),(5561,7937,736),(7948,8306,114),(8317,8761,141)]
theorem bounded1245 : Bounded primes 10 4423 domain1245 :=
  sound (cert := cert1245) (fuel := 1) (by decide +kernel)
#print axioms bounded1245

private def cert1246 : Certificate := .bands [(4216,5794,493),(5806,6599,249),(6613,6913,98),(6926,8026,342),(8039,8761,225)]
theorem bounded1246 : Bounded primes 10 4423 domain1246 :=
  sound (cert := cert1246) (fuel := 1) (by decide +kernel)
#print axioms bounded1246

private def cert1247 : Certificate := .bands [(4216,4373,52),(4384,4622,76),(4633,7874,1003),(7886,8761,272)]
theorem bounded1247 : Bounded primes 10 4423 domain1247 :=
  sound (cert := cert1247) (fuel := 1) (by decide +kernel)
#print axioms bounded1247

private def cert1248 : Certificate := .bands [(4216,4429,68),(4441,4586,50),(4597,5987,433),(5998,7037,323),(7048,8761,531)]
theorem bounded1248 : Bounded primes 10 4423 domain1248 :=
  sound (cert := cert1248) (fuel := 1) (by decide +kernel)
#print axioms bounded1248

private def cert1249 : Certificate := .bands [(4216,4492,90),(4504,8401,1204),(8413,8588,57),(8599,8761,53)]
theorem bounded1249 : Bounded primes 10 4423 domain1249 :=
  sound (cert := cert1249) (fuel := 1) (by decide +kernel)
#print axioms bounded1249

private def cert1250 : Certificate := .bands [(4216,5087,274),(5098,6977,582),(6988,8761,549)]
theorem bounded1250 : Bounded primes 10 4423 domain1250 :=
  sound (cert := cert1250) (fuel := 1) (by decide +kernel)
#print axioms bounded1250

private def cert1251 : Certificate := .bands [(4216,4309,34),(4321,5801,458),(5813,7564,550),(7576,7757,57),(7768,8761,309)]
theorem bounded1251 : Bounded primes 10 4423 domain1251 :=
  sound (cert := cert1251) (fuel := 1) (by decide +kernel)
#print axioms bounded1251

private def cert1252 : Certificate := .bands [(4216,4562,112),(4573,6418,571),(6434,6452,8),(6463,7846,434),(7858,8284,133),(8296,8761,146)]
theorem bounded1252 : Bounded primes 10 4423 domain1252 :=
  sound (cert := cert1252) (fuel := 1) (by decide +kernel)
#print axioms bounded1252

private def cert1253 : Certificate := .bands [(4216,7232,936),(7243,8761,470)]
theorem bounded1253 : Bounded primes 10 4423 domain1253 :=
  sound (cert := cert1253) (fuel := 1) (by decide +kernel)
#print axioms bounded1253

private def cert1254 : Certificate := .bands [(4216,4528,97),(4541,5552,319),(5563,8252,830),(8263,8594,105),(8608,8761,53)]
theorem bounded1254 : Bounded primes 10 4423 domain1254 :=
  sound (cert := cert1254) (fuel := 1) (by decide +kernel)
#print axioms bounded1254

private def cert1255 : Certificate := .bands [(4216,4376,54),(4387,5402,316),(5413,6917,468),(6928,8761,566)]
theorem bounded1255 : Bounded primes 10 4423 domain1255 :=
  sound (cert := cert1255) (fuel := 1) (by decide +kernel)
#print axioms bounded1255

private def cert1256 : Certificate := .bands [(4216,4624,130),(4637,6056,442),(6067,6767,222),(6779,8761,612)]
theorem bounded1256 : Bounded primes 10 4423 domain1256 :=
  sound (cert := cert1256) (fuel := 1) (by decide +kernel)
#print axioms bounded1256

private def cert1257 : Certificate := .bands [(4216,5624,441),(5636,5989,114),(6001,7109,345),(7121,8132,313),(8144,8719,180),(8731,8761,13)]
theorem bounded1257 : Bounded primes 10 4423 domain1257 :=
  sound (cert := cert1257) (fuel := 1) (by decide +kernel)
#print axioms bounded1257

private def cert1258 : Certificate := .bands [(4216,6242,633),(6254,8761,771)]
theorem bounded1258 : Bounded primes 10 4423 domain1258 :=
  sound (cert := cert1258) (fuel := 1) (by decide +kernel)
#print axioms bounded1258

private def cert1259 : Certificate := .bands [(4216,4352,49),(4363,8194,1181),(8207,8761,174)]
theorem bounded1259 : Bounded primes 10 4423 domain1259 :=
  sound (cert := cert1259) (fuel := 1) (by decide +kernel)
#print axioms bounded1259

private def cert1260 : Certificate := .bands [(4216,4696,151),(4709,6179,462),(6191,6212,9),(6224,7607,427),(7619,8761,354)]
theorem bounded1260 : Bounded primes 10 4423 domain1260 :=
  sound (cert := cert1260) (fuel := 1) (by decide +kernel)
#print axioms bounded1260

end Fleet687.Component.Case10
