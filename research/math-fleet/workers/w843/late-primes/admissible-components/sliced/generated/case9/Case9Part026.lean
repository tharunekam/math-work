import Case9Data

namespace Fleet687.Component.Case9
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert162 : Certificate := .bands [(12703,13378,224),(13388,14704,432),(14717,16966,744),(16976,17327,116)]
theorem bounded162 : Bounded primes 9 3454 domain162 :=
  sound (cert := cert162) (fuel := 1) (by decide +kernel)
#print axioms bounded162

private def cert163 : Certificate := .bands [(12703,14089,457),(14099,14569,156),(14579,15424,283),(15434,15878,148),(15892,16847,316),(16859,17327,156)]
theorem bounded163 : Bounded primes 9 3454 domain163 :=
  sound (cert := cert163) (fuel := 1) (by decide +kernel)
#print axioms bounded163

private def cert164 : Certificate := .bands [(12703,13697,327),(13708,14177,158),(14188,16112,640),(16123,17327,391)]
theorem bounded164 : Bounded primes 9 3454 domain164 :=
  sound (cert := cert164) (fuel := 1) (by decide +kernel)
#print axioms bounded164

private def cert165 : Certificate := .bands [(12703,14824,698),(14834,14986,56),(14998,15032,10),(15044,16486,481),(16496,17327,274)]
theorem bounded165 : Bounded primes 9 3454 domain165 :=
  sound (cert := cert165) (fuel := 1) (by decide +kernel)
#print axioms bounded165

private def cert166 : Certificate := .bands [(12703,13834,371),(13844,13907,20),(13918,14363,153),(14374,15842,488),(15853,16186,111),(16196,16322,46),(16333,17327,329)]
theorem bounded166 : Bounded primes 9 3454 domain166 :=
  sound (cert := cert166) (fuel := 1) (by decide +kernel)
#print axioms bounded166

private def cert167 : Certificate := .bands [(12703,13171,157),(13183,14138,316),(14149,14596,149),(14611,17327,894)]
theorem bounded167 : Bounded primes 9 3454 domain167 :=
  sound (cert := cert167) (fuel := 1) (by decide +kernel)
#print axioms bounded167

private def cert168 : Certificate := .bands [(12703,15586,950),(15599,17327,567)]
theorem bounded168 : Bounded primes 9 3454 domain168 :=
  sound (cert := cert168) (fuel := 1) (by decide +kernel)
#print axioms bounded168

private def cert169 : Certificate := .bands [(17338,17792,158)]
theorem bounded169 : Bounded primes 9 3454 domain169 :=
  sound (cert := cert169) (fuel := 1) (by decide +kernel)
#print axioms bounded169

private def cert170 : Certificate := .bands [(12238,14327,722),(14338,16322,683),(16333,16909,197),(16921,17063,54),(17074,17792,251)]
theorem bounded170 : Bounded primes 9 3454 domain170 :=
  sound (cert := cert170) (fuel := 1) (by decide +kernel)
#print axioms bounded170

private def cert171 : Certificate := .cut 12332 (.bands [(12238,12332,34)]) (.cut 15844 (.residue 31 [.bands [(12343,14159,612),(14171,15124,317),(15137,15217,32),(15227,15586,122),(15599,15844,87)],.bands [(12343,13109,263),(13121,13669,183),(13679,13697,8),(13708,14041,116),(14051,15844,595)],.bands [(12343,13172,285),(13183,14596,467),(14611,15062,154),(15073,15844,260)],.bands [(12343,12709,129),(12721,14999,758),(15011,15034,7),(15044,15842,271)],.bands [(12343,14537,731),(14548,15844,433)],.bands [(12344,13396,356),(13406,14138,246),(14149,15844,565)],.bands [(12343,13984,552),(13996,15751,580),(15761,15844,31)],.bands [(12343,15349,1005),(15361,15844,160)],.bands [(12343,13021,235),(13031,13114,30),(13124,14044,307),(14054,15844,593)],.bands [(12343,15128,926),(15139,15844,240)],.bands [(12343,14176,616),(14186,14327,48),(14338,14603,92),(14614,15844,412)],.bands [(12343,12812,164),(12823,13681,284),(13691,15844,720)],.bands [(12343,13648,438),(13658,14269,203),(14279,15107,277),(15118,15413,103),(15424,15692,91),(15703,15844,51)],.bands [(12343,12377,16),(12388,12842,159),(12853,13802,317),(13813,14141,111),(14152,14824,225),(14834,15754,308),(15766,15844,29)],.bands [(12343,13397,360),(13408,15844,806)],.bands [(12343,13987,557),(13997,14671,222),(14681,15383,237),(15394,15844,153)],.bands [(12343,13339,342),(13352,14057,234),(14068,15352,431),(15362,15844,162)],.bands [(12343,14704,791),(14717,15844,377)],.bands [(12343,12692,124),(12703,15482,921),(15493,15844,120)],.bands [(12343,13591,424),(13604,14089,160),(14099,14177,30),(14188,14986,270),(14996,15019,7),(15032,15844,275)],.bands [(12343,12814,167),(12827,13682,283),(13693,14957,426),(14968,15424,152),(15434,15844,140)],.bands [(12343,15109,922),(15121,15844,244)],.bands [(12343,13346,341),(13357,15844,826)],.bands [(12343,13037,240),(13049,15844,926)],.bands [(12343,12542,73),(12553,15844,1094)],.bands [(12343,14059,577),(14071,15844,589)],.bands [(12343,13228,302),(13238,14996,584),(15007,15844,279)],.bands [(12343,13381,354),(13393,13942,186),(13952,15844,625)],.bands [(12343,12886,188),(12898,15023,706),(15034,15182,53),(15193,15844,218)],.bands [(12343,13477,385),(13487,15844,782)],.bands [(12343,14194,620),(14204,14566,121),(14576,15844,424)]]) (.bands [(15854,17792,667)]))
theorem bounded171 : Bounded primes 9 3454 domain171 :=
  sound (cert := cert171) (fuel := 4) (by decide +kernel)
#print axioms bounded171

private def cert172 : Certificate := .bands [(12238,12812,202),(12823,13339,179),(13352,14059,248),(14071,14537,160),(14548,16741,757),(16754,17791,356)]
theorem bounded172 : Bounded primes 9 3454 domain172 :=
  sound (cert := cert172) (fuel := 1) (by decide +kernel)
#print axioms bounded172

private def cert173 : Certificate := .bands [(12238,13037,281),(13049,14957,657),(14968,15034,21),(15044,17767,937),(17777,17792,9)]
theorem bounded173 : Bounded primes 9 3454 domain173 :=
  sound (cert := cert173) (fuel := 1) (by decide +kernel)
#print axioms bounded173

private def cert174 : Certificate := .bands [(12238,13172,326),(13183,14671,511),(14681,16384,589),(16396,17506,383),(17516,17729,77),(17741,17792,20)]
theorem bounded174 : Bounded primes 9 3454 domain174 :=
  sound (cert := cert174) (fuel := 1) (by decide +kernel)
#print axioms bounded174

private def cert175 : Certificate := .bands [(12238,12886,225),(12898,13114,77),(13124,13669,189),(13679,14596,316),(14611,14824,77),(14834,17792,1018)]
theorem bounded175 : Bounded primes 9 3454 domain175 :=
  sound (cert := cert175) (fuel := 1) (by decide +kernel)
#print axioms bounded175

private def cert176 : Certificate := .bands [(12238,13381,395),(13393,13592,75),(13604,14177,199),(14188,17372,1091),(17383,17792,145)]
theorem bounded176 : Bounded primes 9 3454 domain176 :=
  sound (cert := cert176) (fuel := 1) (by decide +kernel)
#print axioms bounded176

private def cert177 : Certificate := .bands [(12238,12377,52),(12388,15019,907),(15032,15586,192),(15599,15877,100),(15887,17792,655)]
theorem bounded177 : Bounded primes 9 3454 domain177 :=
  sound (cert := cert177) (fuel := 1) (by decide +kernel)
#print axioms bounded177

private def cert178 : Certificate := .bands [(12238,13346,383),(13357,13802,157),(13813,14089,97),(14099,16486,820),(16496,17203,247),(17216,17792,198)]
theorem bounded178 : Bounded primes 9 3454 domain178 :=
  sound (cert := cert178) (fuel := 1) (by decide +kernel)
#print axioms bounded178

private def cert179 : Certificate := .bands [(12238,14566,799),(14576,17792,1103)]
theorem bounded179 : Bounded primes 9 3454 domain179 :=
  sound (cert := cert179) (fuel := 1) (by decide +kernel)
#print axioms bounded179

private def cert180 : Certificate := .bands [(12238,14999,951),(15011,17792,954)]
theorem bounded180 : Bounded primes 9 3454 domain180 :=
  sound (cert := cert180) (fuel := 1) (by decide +kernel)
#print axioms bounded180

private def cert181 : Certificate := .bands [(12238,12814,204),(12827,15842,1034),(15853,16427,200),(16438,16637,74),(16648,17792,392)]
theorem bounded181 : Bounded primes 9 3454 domain181 :=
  sound (cert := cert181) (fuel := 1) (by decide +kernel)
#print axioms bounded181

private def cert182 : Certificate := .bands [(12238,14057,630),(14068,15424,468),(15434,16351,318),(16361,16906,188),(16916,17792,300)]
theorem bounded182 : Bounded primes 9 3454 domain182 :=
  sound (cert := cert182) (fuel := 1) (by decide +kernel)
#print axioms bounded182

private def cert183 : Certificate := .bands [(12238,13669,518),(13679,16351,970),(16361,17792,518)]
theorem bounded183 : Bounded primes 9 3454 domain183 :=
  sound (cert := cert183) (fuel := 1) (by decide +kernel)
#print axioms bounded183

private def cert185 : Certificate := .bands [(12238,12289,20),(12301,12514,77),(12524,13634,383),(13646,15349,589),(15359,16847,511),(16858,17792,326)]
theorem bounded185 : Bounded primes 9 3454 domain185 :=
  sound (cert := cert185) (fuel := 1) (by decide +kernel)
#print axioms bounded185

private def cert186 : Certificate := .bands [(12238,12253,9),(12263,14986,937),(14996,15062,21),(15073,16981,657),(16993,17792,281)]
theorem bounded186 : Bounded primes 9 3454 domain186 :=
  sound (cert := cert186) (fuel := 1) (by decide +kernel)
#print axioms bounded186

private def cert187 : Certificate := .bands [(12239,13276,356),(13289,15482,757),(15493,15959,160),(15971,16678,248),(16691,17207,179),(17218,17792,202)]
theorem bounded187 : Bounded primes 9 3454 domain187 :=
  sound (cert := cert187) (fuel := 1) (by decide +kernel)
#print axioms bounded187

private def cert188 : Certificate := .cut 14176 (.bands [(12238,14176,667)]) (.cut 17687 (.residue 31 [.bands [(14186,16673,826),(16684,17687,341)],.bands [(14186,14909,244),(14921,17687,922)],.bands [(14186,14596,140),(14606,15062,152),(15073,16337,426),(16348,17203,283),(17216,17687,167)],.bands [(14186,14998,275),(15011,15034,7),(15044,15842,270),(15853,15931,30),(15941,16426,160),(16439,17687,424)],.bands [(14186,14537,120),(14548,17327,921),(17338,17687,124)],.bands [(14186,15313,377),(15326,17687,791)],.bands [(14186,14668,162),(14678,15962,431),(15973,16678,234),(16691,17687,342)],.bands [(14186,14636,153),(14647,15349,237),(15359,16033,222),(16043,17687,557)],.bands [(14186,16622,806),(16633,17687,360)],.bands [(14186,14264,29),(14276,15196,308),(15206,15878,225),(15889,16217,111),(16228,17177,317),(17188,17642,159),(17653,17687,16)],.bands [(14186,14327,51),(14338,14606,91),(14617,14912,103),(14923,15751,277),(15761,16372,203),(16382,17687,438)],.bands [(14186,16339,720),(16349,17207,284),(17218,17687,164)],.bands [(14186,15416,412),(15427,15692,92),(15703,15844,48),(15854,17687,616)],.bands [(14186,14891,240),(14902,17687,926)],.bands [(14186,15976,593),(15986,16906,307),(16916,16999,30),(17009,17687,235)],.bands [(14186,14669,160),(14681,17687,1005)],.bands [(14186,14269,31),(14279,16034,580),(16046,17687,552)],.bands [(14186,15881,565),(15892,16624,246),(16634,17686,356)],.bands [(14186,15482,433),(15493,17687,731)],.bands [(14188,14986,271),(14996,15019,7),(15031,17309,758),(17321,17687,129)],.bands [(14186,14957,260),(14968,15419,154),(15434,16847,467),(16858,17687,285)],.bands [(14186,15979,595),(15989,16322,116),(16333,16351,8),(16361,16909,183),(16921,17687,263)],.bands [(14186,14431,87),(14444,14803,122),(14813,14893,32),(14906,15859,317),(15871,17687,612)],.bands [(14186,15454,424),(15464,15826,121),(15836,17687,620)],.bands [(14186,16543,782),(16553,17687,385)],.bands [(14186,14837,218),(14848,14996,53),(15007,17132,706),(17144,17687,188)],.bands [(14186,16078,625),(16088,16637,186),(16649,17687,354)],.bands [(14186,15023,279),(15034,16792,584),(16802,17687,302)],.bands [(14186,15959,589),(15971,17687,577)],.bands [(14186,17477,1094),(17488,17687,73)],.bands [(14186,16981,926),(16993,17687,240)]]) (.bands [(17698,17792,34)]))
theorem bounded188 : Bounded primes 9 3454 domain188 :=
  sound (cert := cert188) (fuel := 4) (by decide +kernel)
#print axioms bounded188

private def cert189 : Certificate := .bands [(12238,12956,251),(12967,13109,54),(13121,13697,197),(13708,15692,683),(15703,17792,722)]
theorem bounded189 : Bounded primes 9 3454 domain189 :=
  sound (cert := cert189) (fuel := 1) (by decide +kernel)
#print axioms bounded189

private def cert191 : Certificate := .bands [(12238,12692,158)]
theorem bounded191 : Bounded primes 9 3454 domain191 :=
  sound (cert := cert191) (fuel := 1) (by decide +kernel)
#print axioms bounded191

private def cert194 : Certificate := .bands [(12703,15332,865),(15343,15959,204),(15971,17327,446)]
theorem bounded194 : Bounded primes 9 3454 domain194 :=
  sound (cert := cert194) (fuel := 1) (by decide +kernel)
#print axioms bounded194

private def cert195 : Certificate := .bands [(12703,14117,467),(14128,14689,183),(14699,17327,867)]
theorem bounded195 : Bounded primes 9 3454 domain195 :=
  sound (cert := cert195) (fuel := 1) (by decide +kernel)
#print axioms bounded195

private def cert196 : Certificate := .bands [(12703,13382,225),(13393,14992,528),(15007,16969,645),(16979,17132,53),(17144,17327,63)]
theorem bounded196 : Bounded primes 9 3454 domain196 :=
  sound (cert := cert196) (fuel := 1) (by decide +kernel)
#print axioms bounded196

private def cert197 : Certificate := .bands [(12703,13634,305),(13646,14327,225),(14338,15062,242),(15073,16673,527),(16684,17203,172),(17216,17327,42)]
theorem bounded197 : Bounded primes 9 3454 domain197 :=
  sound (cert := cert197) (fuel := 1) (by decide +kernel)
#print axioms bounded197

private def cert198 : Certificate := .bands [(12703,13109,136),(13121,13592,158),(13603,14671,350),(14681,15019,116),(15031,15658,211),(15668,16187,173),(16199,16399,70),(16409,16906,165),(16916,17327,139)]
theorem bounded198 : Bounded primes 9 3454 domain198 :=
  sound (cert := cert198) (fuel := 1) (by decide +kernel)
#print axioms bounded198

private def cert199 : Certificate := .bands [(12703,15454,903),(15464,15619,55),(15629,16351,242),(16361,16697,108),(16708,17327,209)]
theorem bounded199 : Bounded primes 9 3454 domain199 :=
  sound (cert := cert199) (fuel := 1) (by decide +kernel)
#print axioms bounded199

private def cert200 : Certificate := .bands [(12703,13847,377),(13859,14194,113),(14204,15844,541),(15854,17327,485)]
theorem bounded200 : Bounded primes 9 3454 domain200 :=
  sound (cert := cert200) (fuel := 1) (by decide +kernel)
#print axioms bounded200

private def cert201 : Certificate := .bands [(12706,13228,175),(13238,14143,297),(14153,14537,129),(14548,16078,507),(16088,16217,43),(16228,17327,364)]
theorem bounded201 : Bounded primes 9 3454 domain201 :=
  sound (cert := cert201) (fuel := 1) (by decide +kernel)
#print axioms bounded201

private def cert202 : Certificate := .bands [(12703,15317,862),(15328,15482,53),(15493,16931,469),(16942,17326,131)]
theorem bounded202 : Bounded primes 9 3454 domain202 :=
  sound (cert := cert202) (fuel := 1) (by decide +kernel)
#print axioms bounded202

private def cert203 : Certificate := .bands [(12703,14176,484),(14186,15416,409),(15427,15826,133),(15836,15962,44),(15973,16129,55),(16139,16171,13),(16183,16678,163),(16691,17327,216)]
theorem bounded203 : Bounded primes 9 3454 domain203 :=
  sound (cert := cert203) (fuel := 1) (by decide +kernel)
#print axioms bounded203

private def cert204 : Certificate := .cut 13669 (.bands [(12703,12814,39),(12827,13532,234),(13543,13669,42)]) (.residue 29 [.bands [(13679,14117,146),(14128,14143,6),(14153,15332,382),(15343,16322,311),(16333,16931,189),(16942,17327,126)],.bands [(13679,13831,54),(13841,15019,378),(15031,15482,147),(15493,17327,583)],.bands [(13679,15251,506),(15263,16351,349),(16361,16906,171),(16916,17327,136)],.bands [(13679,15196,488),(15206,16673,465),(16684,17327,206)],.bands [(13679,13714,16),(13726,14671,304),(14681,15454,250),(15464,16267,258),(16277,16847,181),(16859,17327,151)],.bands [(13679,14177,163),(14188,14992,261),(15007,15313,103),(15326,15572,82),(15583,16186,191),(16196,16358,55),(16369,16642,86),(16652,17327,217)],.bands [(13679,14327,211),(14338,16817,784),(16829,17327,164)],.bands [(13679,15112,459),(15122,15371,87),(15382,15658,90),(15668,17327,524)],.bands [(13679,13834,55),(13844,14474,205),(14486,16129,524),(16139,17327,375)],.bands [(13679,15256,509),(15266,15692,139),(15703,16678,306),(16691,16909,71),(16921,17327,134)],.bands [(13679,15842,693),(15853,17203,425),(17216,17327,40)],.bands [(13679,14012,109),(14023,15349,429),(15359,16217,272),(16228,16969,233),(16979,17327,113)],.bands [(13679,15959,732),(15971,17327,431)],.bands [(13679,13987,103),(13997,16013,644),(16024,16361,110),(16372,16538,54),(16552,17327,248)],.bands [(13679,13786,40),(13796,13873,24),(13883,14537,214),(14548,14566,9),(14576,14998,139),(15011,15317,104),(15329,16187,273),(16199,17326,359)],.bands [(13679,13697,10),(13708,14687,314),(14698,15902,388),(15913,17327,449)],.bands [(13679,14194,172),(14204,14596,125),(14606,14888,96),(14899,15032,42),(15044,15931,286),(15941,17327,439)],.bands [(13679,15062,444),(15073,15094,11),(15104,17327,706)],.bands [(13679,14401,237),(14411,16078,533),(16088,16399,100),(16411,17327,291)],.bands [(13679,13847,57),(13859,15844,635),(15854,16426,183),(16438,17207,244),(17218,17327,41)],.bands [(13681,14138,151),(14152,14747,194),(14758,15331,189),(15341,15416,26),(15427,15619,63),(15629,17327,536)],.bands [(13679,13876,64),(13886,13907,9),(13918,15734,587),(15746,15962,68),(15973,17327,431)],.bands [(13679,16543,914),(16553,16981,135),(16993,17327,112)],.bands [(13679,14636,309),(14647,16112,469),(16123,16286,52),(16297,16748,142),(16759,17327,184)],.bands [(13679,14429,243),(14444,14689,79),(14699,15097,132),(15107,15881,251),(15892,17327,454)],.bands [(13679,14176,166),(14186,16171,633),(16183,16637,143),(16651,17327,218)],.bands [(13679,15451,568),(15461,16403,300),(16414,16816,126),(16826,17327,165)],.bands [(13679,14402,236),(14414,14957,179),(14968,15622,210),(15632,15656,10),(15667,17132,462),(17144,17327,61)],.bands [(13679,14986,424),(14998,15419,135),(15434,15826,126),(15836,16697,275),(16711,17161,145),(17174,17327,53)]])
theorem bounded204 : Bounded primes 9 3454 domain204 :=
  sound (cert := cert204) (fuel := 3) (by decide +kernel)
#print axioms bounded204

private def cert205 : Certificate := .bands [(12703,13114,138),(13124,13207,31),(13217,13621,134),(13631,13831,70),(13841,14636,262),(14647,14998,121),(15011,15349,115),(15359,16426,350),(16438,16909,158),(16921,17327,136)]
theorem bounded205 : Bounded primes 9 3454 domain205 :=
  sound (cert := cert205) (fuel := 1) (by decide +kernel)
#print axioms bounded205

private def cert206 : Certificate := .bands [(12703,13276,192),(13289,14957,553),(14968,15622,218),(15632,15692,22),(15703,17207,491),(17218,17327,40)]
theorem bounded206 : Bounded primes 9 3454 domain206 :=
  sound (cert := cert206) (fuel := 1) (by decide +kernel)
#print axioms bounded206

end Fleet687.Component.Case9
