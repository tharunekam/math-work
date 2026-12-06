import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1

/-! The last forward bound for the counterexample of Khai-Hoan Nguyen-Dang. We reuse @tharunekam's certified slope-18 survivor boundary and @tushargupta-hy's segmented sieve for @Wrosoly's reduction. -/

namespace W854.LastRank19
open H2Masks H2SegT H2TargetOrd H2TargetRank W854.RankBlocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def primesTable : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesTable_eq : primesTable = primes 24298 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeList : PrimeList (24299 - 1) primesTable := by
  rw [primesTable_eq]
  exact primes_ok (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basePrimes : Nat.primeCounting (24299-1) = 2700 :=
  (primeCount_list primeList).trans (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Checked (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesTable) base queries = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary {start base stop endCount : ℕ} {queries : List (ℕ × ℕ)}
    (anchor : Fc 24299 start = base) (ok : Checked start base queries)
    (row : (262144, endCount) ∈ queries := by decide)
    (index : start + 262144 = stop := by decide) : Fc 24299 stop = endCount := by
  rw [← index]
  exact readBlock primeList (by decide) (by decide) anchor ok (262144, endCount) row

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point {start base arg n : ℕ} {queries : List (ℕ × ℕ)} (t f : ℕ)
    (anchor : Fc 24299 start = base) (ok : Checked start base queries)
    (row : (t, f) ∈ queries := by decide)
    (index : start + t = arg / 2 := by decide) (pos : 0 < arg := by decide)
    (lower : 24299 ≤ arg := by decide) (upper : arg - 1 < 24299^2 := by decide)
    (count : f + 2700 - 1 = n := by decide) : Nat.primeCounting' arg = n := by
  have hf : Fc 24299 (arg / 2) = f := index ▸ readBlock primeList (by decide) (by decide)
    anchor ok (t, f) row
  exact (strictRank (k := 24299) (by decide) pos upper lower hf basePrimes).trans count

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary0 : Fc 24299 119013376 = 13056615 := by
  have old : Nat.primeCounting' 238026753 = 13059314 :=
    strictRank (k := 15430) (arg := 238026753) (r := 13057513) (n := 1802)
      (by decide) (by decide) (by decide) (by decide) W854.SingleRank18.boundary454 W854.SingleRank18.basePrimes
  have fresh : Nat.primeCounting' 238026753 = Fc 24299 119013376 + 2700 - 1 :=
    strictRank (k := 24299) (arg := 238026753) (r := Fc 24299 119013376) (n := 2700)
      (by decide) (by decide) (by decide) (by decide) rfl basePrimes
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early1 : PLift (W854.SingleRank18.Checked 2097152 294146 [(29179,297961)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank1 : Nat.primeCounting' 4252662 = 299762 :=
  W854.SingleRank18.point 29179 297961 W854.SingleRank18.boundary8 early1.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early2 : PLift (W854.SingleRank18.Checked 4718592 627885 [(255478,659608)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank2 : Nat.primeCounting' 9948140 = 661409 :=
  W854.SingleRank18.point 255478 659608 W854.SingleRank18.boundary18 early2.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early3 : PLift (W854.SingleRank18.Checked 8388608 1076070 [(21108,1078648)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank3 : Nat.primeCounting' 16819433 = 1080449 :=
  W854.SingleRank18.point 21108 1078648 W854.SingleRank18.boundary32 early3.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early4 : PLift (W854.SingleRank18.Checked 12320768 1543077 [(69828,1551366)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank4 : Nat.primeCounting' 24781193 = 1553167 :=
  W854.SingleRank18.point 69828 1551366 W854.SingleRank18.boundary47 early4.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early5 : PLift (W854.SingleRank18.Checked 16777216 2061888 [(104201,2073924)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank5 : Nat.primeCounting' 33762835 = 2075725 :=
  W854.SingleRank18.point 104201 2073924 W854.SingleRank18.boundary64 early5.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early6 : PLift (W854.SingleRank18.Checked 21757952 2632104 [(87766,2642023)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank6 : Nat.primeCounting' 43691437 = 2643824 :=
  W854.SingleRank18.point 87766 2642023 W854.SingleRank18.boundary83 early6.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early7 : PLift (W854.SingleRank18.Checked 27000832 3224488 [(241827,3251528)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank7 : Nat.primeCounting' 54485318 = 3253329 :=
  W854.SingleRank18.point 241827 3251528 W854.SingleRank18.boundary103 early7.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early8 : PLift (W854.SingleRank18.Checked 33030144 3897708 [(2812,3898040)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank8 : Nat.primeCounting' 66065913 = 3899841 :=
  W854.SingleRank18.point 2812 3898040 W854.SingleRank18.boundary126 early8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early9 : PLift (W854.SingleRank18.Checked 39059456 4564306 [(115364,4576909)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank9 : Nat.primeCounting' 78349641 = 4578710 :=
  W854.SingleRank18.point 115364 4576909 W854.SingleRank18.boundary149 early9.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early10 : PLift (W854.SingleRank18.Checked 45613056 5282235 [(11020,5283441)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank10 : Nat.primeCounting' 91248152 = 5285242 :=
  W854.SingleRank18.point 11020 5283441 W854.SingleRank18.boundary174 early10.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early11 : PLift (W854.SingleRank18.Checked 52166656 5994842 [(169474,6013166)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank11 : Nat.primeCounting' 104672260 = 6014967 :=
  W854.SingleRank18.point 169474 6013166 W854.SingleRank18.boundary199 early11.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early12 : PLift (W854.SingleRank18.Checked 59244544 6758754 [(23973,6761329)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank12 : Nat.primeCounting' 118537035 = 6763130 :=
  W854.SingleRank18.point 23973 6761329 W854.SingleRank18.boundary226 early12.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early13 : PLift (W854.SingleRank18.Checked 66322432 7517807 [(53634,7523539)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank13 : Nat.primeCounting' 132752132 = 7525340 :=
  W854.SingleRank18.point 53634 7523539 W854.SingleRank18.boundary253 early13.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early14 : PLift (W854.SingleRank18.Checked 73400320 8272627 [(216741,8295758)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank14 : Nat.primeCounting' 147234122 = 8297559 :=
  W854.SingleRank18.point 216741 8295758 W854.SingleRank18.boundary280 early14.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early15 : PLift (W854.SingleRank18.Checked 80740352 9050999 [(212789,9073479)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank15 : Nat.primeCounting' 161906283 = 9075280 :=
  W854.SingleRank18.point 212789 9073479 W854.SingleRank18.boundary308 early15.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early16 : PLift (W854.SingleRank18.Checked 88080384 9826228 [(261107,9853683)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16 : Nat.primeCounting' 176682982 = 9855484 :=
  W854.SingleRank18.point 261107 9853683 W854.SingleRank18.boundary336 early16.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early17 : PLift (W854.SingleRank18.Checked 95682560 10625108 [(70869,10632512)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17 : Nat.primeCounting' 191506858 = 10634313 :=
  W854.SingleRank18.point 70869 10632512 W854.SingleRank18.boundary365 early17.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early18 : PLift (W854.SingleRank18.Checked 103022592 11393187 [(129712,11406765)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18 : Nat.primeCounting' 206304609 = 11408566 :=
  W854.SingleRank18.point 129712 11406765 W854.SingleRank18.boundary393 early18.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early19 : PLift (W854.SingleRank18.Checked 110362624 12158424 [(145084,12173526)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19 : Nat.primeCounting' 221015416 = 12175327 :=
  W854.SingleRank18.point 145084 12173526 W854.SingleRank18.boundary421 early19.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def early20 : PLift (W854.SingleRank18.Checked 117702656 12921333 [(89281,12930610)]) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank20 : Nat.primeCounting' 235583875 = 12932411 :=
  W854.SingleRank18.point 89281 12930610 W854.SingleRank18.boundary449 early20.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q0 : List (ℕ × ℕ) := [(262144,13083829)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed0 : PLift (Checked 119013376 13056615 q0) := ⟨by decide +kernel⟩

theorem ok0 : Checked 119013376 13056615 q0 := sealed0.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary1 : Fc 24299 119275520 = 13083829 := boundary boundary0 ok0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q1 : List (ℕ × ℕ) := [(262144,13110952)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed1 : PLift (Checked 119275520 13083829 q1) := ⟨by decide +kernel⟩

theorem ok1 : Checked 119275520 13083829 q1 := sealed1.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary2 : Fc 24299 119537664 = 13110952 := boundary boundary1 ok1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q2 : List (ℕ × ℕ) := [(262144,13138139)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed2 : PLift (Checked 119537664 13110952 q2) := ⟨by decide +kernel⟩

theorem ok2 : Checked 119537664 13110952 q2 := sealed2.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary3 : Fc 24299 119799808 = 13138139 := boundary boundary2 ok2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q3 : List (ℕ × ℕ) := [(262144,13165316)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed3 : PLift (Checked 119799808 13138139 q3) := ⟨by decide +kernel⟩

theorem ok3 : Checked 119799808 13138139 q3 := sealed3.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary4 : Fc 24299 120061952 = 13165316 := boundary boundary3 ok3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q4 : List (ℕ × ℕ) := [(262144,13192619)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed4 : PLift (Checked 120061952 13165316 q4) := ⟨by decide +kernel⟩

theorem ok4 : Checked 120061952 13165316 q4 := sealed4.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary5 : Fc 24299 120324096 = 13192619 := boundary boundary4 ok4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q5 : List (ℕ × ℕ) := [(262144,13219802)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed5 : PLift (Checked 120324096 13192619 q5) := ⟨by decide +kernel⟩

theorem ok5 : Checked 120324096 13192619 q5 := sealed5.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary6 : Fc 24299 120586240 = 13219802 := boundary boundary5 ok5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q6 : List (ℕ × ℕ) := [(262144,13246881)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed6 : PLift (Checked 120586240 13219802 q6) := ⟨by decide +kernel⟩

theorem ok6 : Checked 120586240 13219802 q6 := sealed6.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary7 : Fc 24299 120848384 = 13246881 := boundary boundary6 ok6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q7 : List (ℕ × ℕ) := [(262144,13274019)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed7 : PLift (Checked 120848384 13246881 q7) := ⟨by decide +kernel⟩

theorem ok7 : Checked 120848384 13246881 q7 := sealed7.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary8 : Fc 24299 121110528 = 13274019 := boundary boundary7 ok7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q8 : List (ℕ × ℕ) := [(262144,13301009)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed8 : PLift (Checked 121110528 13274019 q8) := ⟨by decide +kernel⟩

theorem ok8 : Checked 121110528 13274019 q8 := sealed8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary9 : Fc 24299 121372672 = 13301009 := boundary boundary8 ok8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q9 : List (ℕ × ℕ) := [(262144,13328218)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed9 : PLift (Checked 121372672 13301009 q9) := ⟨by decide +kernel⟩

theorem ok9 : Checked 121372672 13301009 q9 := sealed9.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary10 : Fc 24299 121634816 = 13328218 := boundary boundary9 ok9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q10 : List (ℕ × ℕ) := [(262144,13355270)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed10 : PLift (Checked 121634816 13328218 q10) := ⟨by decide +kernel⟩

theorem ok10 : Checked 121634816 13328218 q10 := sealed10.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary11 : Fc 24299 121896960 = 13355270 := boundary boundary10 ok10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q11 : List (ℕ × ℕ) := [(262144,13382387)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed11 : PLift (Checked 121896960 13355270 q11) := ⟨by decide +kernel⟩

theorem ok11 : Checked 121896960 13355270 q11 := sealed11.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary12 : Fc 24299 122159104 = 13382387 := boundary boundary11 ok11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q12 : List (ℕ × ℕ) := [(262144,13409776)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed12 : PLift (Checked 122159104 13382387 q12) := ⟨by decide +kernel⟩

theorem ok12 : Checked 122159104 13382387 q12 := sealed12.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary13 : Fc 24299 122421248 = 13409776 := boundary boundary12 ok12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q13 : List (ℕ × ℕ) := [(262144,13436984)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed13 : PLift (Checked 122421248 13409776 q13) := ⟨by decide +kernel⟩

theorem ok13 : Checked 122421248 13409776 q13 := sealed13.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary14 : Fc 24299 122683392 = 13436984 := boundary boundary13 ok13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q14 : List (ℕ × ℕ) := [(262144,13464093)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed14 : PLift (Checked 122683392 13436984 q14) := ⟨by decide +kernel⟩

theorem ok14 : Checked 122683392 13436984 q14 := sealed14.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary15 : Fc 24299 122945536 = 13464093 := boundary boundary14 ok14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q15 : List (ℕ × ℕ) := [(262144,13491086)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed15 : PLift (Checked 122945536 13464093 q15) := ⟨by decide +kernel⟩

theorem ok15 : Checked 122945536 13464093 q15 := sealed15.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary16 : Fc 24299 123207680 = 13491086 := boundary boundary15 ok15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q16 : List (ℕ × ℕ) := [(262144,13518277)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed16 : PLift (Checked 123207680 13491086 q16) := ⟨by decide +kernel⟩

theorem ok16 : Checked 123207680 13491086 q16 := sealed16.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary17 : Fc 24299 123469824 = 13518277 := boundary boundary16 ok16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q17 : List (ℕ × ℕ) := [(262144,13545382)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed17 : PLift (Checked 123469824 13518277 q17) := ⟨by decide +kernel⟩

theorem ok17 : Checked 123469824 13518277 q17 := sealed17.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary18 : Fc 24299 123731968 = 13545382 := boundary boundary17 ok17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q18 : List (ℕ × ℕ) := [(262144,13572447)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed18 : PLift (Checked 123731968 13545382 q18) := ⟨by decide +kernel⟩

theorem ok18 : Checked 123731968 13545382 q18 := sealed18.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary19 : Fc 24299 123994112 = 13572447 := boundary boundary18 ok18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q19 : List (ℕ × ℕ) := [(262144,13599667)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed19 : PLift (Checked 123994112 13572447 q19) := ⟨by decide +kernel⟩

theorem ok19 : Checked 123994112 13572447 q19 := sealed19.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary20 : Fc 24299 124256256 = 13599667 := boundary boundary19 ok19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q20 : List (ℕ × ℕ) := [(262144,13626772)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed20 : PLift (Checked 124256256 13599667 q20) := ⟨by decide +kernel⟩

theorem ok20 : Checked 124256256 13599667 q20 := sealed20.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary21 : Fc 24299 124518400 = 13626772 := boundary boundary20 ok20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q21 : List (ℕ × ℕ) := [(262144,13653946)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed21 : PLift (Checked 124518400 13626772 q21) := ⟨by decide +kernel⟩

theorem ok21 : Checked 124518400 13626772 q21 := sealed21.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary22 : Fc 24299 124780544 = 13653946 := boundary boundary21 ok21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q22 : List (ℕ × ℕ) := [(203691,13675015),(262144,13680992)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed22 : PLift (Checked 124780544 13653946 q22) := ⟨by decide +kernel⟩

theorem ok22 : Checked 124780544 13653946 q22 := sealed22.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary23 : Fc 24299 125042688 = 13680992 := boundary boundary22 ok22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q23 : List (ℕ × ℕ) := [(262144,13708152)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed23 : PLift (Checked 125042688 13680992 q23) := ⟨by decide +kernel⟩

theorem ok23 : Checked 125042688 13680992 q23 := sealed23.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary24 : Fc 24299 125304832 = 13708152 := boundary boundary23 ok23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q24 : List (ℕ × ℕ) := [(262144,13735305)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed24 : PLift (Checked 125304832 13708152 q24) := ⟨by decide +kernel⟩

theorem ok24 : Checked 125304832 13708152 q24 := sealed24.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary25 : Fc 24299 125566976 = 13735305 := boundary boundary24 ok24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q25 : List (ℕ × ℕ) := [(262144,13762474)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed25 : PLift (Checked 125566976 13735305 q25) := ⟨by decide +kernel⟩

theorem ok25 : Checked 125566976 13735305 q25 := sealed25.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary26 : Fc 24299 125829120 = 13762474 := boundary boundary25 ok25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q26 : List (ℕ × ℕ) := [(262144,13789462)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed26 : PLift (Checked 125829120 13762474 q26) := ⟨by decide +kernel⟩

theorem ok26 : Checked 125829120 13762474 q26 := sealed26.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary27 : Fc 24299 126091264 = 13789462 := boundary boundary26 ok26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q27 : List (ℕ × ℕ) := [(262144,13816523)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed27 : PLift (Checked 126091264 13789462 q27) := ⟨by decide +kernel⟩

theorem ok27 : Checked 126091264 13789462 q27 := sealed27.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary28 : Fc 24299 126353408 = 13816523 := boundary boundary27 ok27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q28 : List (ℕ × ℕ) := [(262144,13843573)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed28 : PLift (Checked 126353408 13816523 q28) := ⟨by decide +kernel⟩

theorem ok28 : Checked 126353408 13816523 q28 := sealed28.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary29 : Fc 24299 126615552 = 13843573 := boundary boundary28 ok28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q29 : List (ℕ × ℕ) := [(262144,13870672)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed29 : PLift (Checked 126615552 13843573 q29) := ⟨by decide +kernel⟩

theorem ok29 : Checked 126615552 13843573 q29 := sealed29.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary30 : Fc 24299 126877696 = 13870672 := boundary boundary29 ok29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q30 : List (ℕ × ℕ) := [(262144,13897803)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed30 : PLift (Checked 126877696 13870672 q30) := ⟨by decide +kernel⟩

theorem ok30 : Checked 126877696 13870672 q30 := sealed30.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary31 : Fc 24299 127139840 = 13897803 := boundary boundary30 ok30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q31 : List (ℕ × ℕ) := [(262144,13924953)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed31 : PLift (Checked 127139840 13897803 q31) := ⟨by decide +kernel⟩

theorem ok31 : Checked 127139840 13897803 q31 := sealed31.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary32 : Fc 24299 127401984 = 13924953 := boundary boundary31 ok31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q32 : List (ℕ × ℕ) := [(262144,13951990)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed32 : PLift (Checked 127401984 13924953 q32) := ⟨by decide +kernel⟩

theorem ok32 : Checked 127401984 13924953 q32 := sealed32.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary33 : Fc 24299 127664128 = 13951990 := boundary boundary32 ok32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q33 : List (ℕ × ℕ) := [(262144,13979208)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed33 : PLift (Checked 127664128 13951990 q33) := ⟨by decide +kernel⟩

theorem ok33 : Checked 127664128 13951990 q33 := sealed33.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary34 : Fc 24299 127926272 = 13979208 := boundary boundary33 ok33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q34 : List (ℕ × ℕ) := [(262144,14006214)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed34 : PLift (Checked 127926272 13979208 q34) := ⟨by decide +kernel⟩

theorem ok34 : Checked 127926272 13979208 q34 := sealed34.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary35 : Fc 24299 128188416 = 14006214 := boundary boundary34 ok34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q35 : List (ℕ × ℕ) := [(262144,14033116)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed35 : PLift (Checked 128188416 14006214 q35) := ⟨by decide +kernel⟩

theorem ok35 : Checked 128188416 14006214 q35 := sealed35.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary36 : Fc 24299 128450560 = 14033116 := boundary boundary35 ok35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q36 : List (ℕ × ℕ) := [(262144,14060297)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed36 : PLift (Checked 128450560 14033116 q36) := ⟨by decide +kernel⟩

theorem ok36 : Checked 128450560 14033116 q36 := sealed36.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary37 : Fc 24299 128712704 = 14060297 := boundary boundary36 ok36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q37 : List (ℕ × ℕ) := [(262144,14087403)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed37 : PLift (Checked 128712704 14060297 q37) := ⟨by decide +kernel⟩

theorem ok37 : Checked 128712704 14060297 q37 := sealed37.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary38 : Fc 24299 128974848 = 14087403 := boundary boundary37 ok37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q38 : List (ℕ × ℕ) := [(262144,14114421)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed38 : PLift (Checked 128974848 14087403 q38) := ⟨by decide +kernel⟩

theorem ok38 : Checked 128974848 14087403 q38 := sealed38.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary39 : Fc 24299 129236992 = 14114421 := boundary boundary38 ok38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q39 : List (ℕ × ℕ) := [(262144,14141517)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed39 : PLift (Checked 129236992 14114421 q39) := ⟨by decide +kernel⟩

theorem ok39 : Checked 129236992 14114421 q39 := sealed39.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary40 : Fc 24299 129499136 = 14141517 := boundary boundary39 ok39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q40 : List (ℕ × ℕ) := [(262144,14168662)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed40 : PLift (Checked 129499136 14141517 q40) := ⟨by decide +kernel⟩

theorem ok40 : Checked 129499136 14141517 q40 := sealed40.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary41 : Fc 24299 129761280 = 14168662 := boundary boundary40 ok40

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q41 : List (ℕ × ℕ) := [(262144,14195622)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed41 : PLift (Checked 129761280 14168662 q41) := ⟨by decide +kernel⟩

theorem ok41 : Checked 129761280 14168662 q41 := sealed41.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary42 : Fc 24299 130023424 = 14195622 := boundary boundary41 ok41

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q42 : List (ℕ × ℕ) := [(262144,14222638)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed42 : PLift (Checked 130023424 14195622 q42) := ⟨by decide +kernel⟩

theorem ok42 : Checked 130023424 14195622 q42 := sealed42.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary43 : Fc 24299 130285568 = 14222638 := boundary boundary42 ok42

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q43 : List (ℕ × ℕ) := [(262144,14249742)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed43 : PLift (Checked 130285568 14222638 q43) := ⟨by decide +kernel⟩

theorem ok43 : Checked 130285568 14222638 q43 := sealed43.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary44 : Fc 24299 130547712 = 14249742 := boundary boundary43 ok43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q44 : List (ℕ × ℕ) := [(262144,14276875)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed44 : PLift (Checked 130547712 14249742 q44) := ⟨by decide +kernel⟩

theorem ok44 : Checked 130547712 14249742 q44 := sealed44.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary45 : Fc 24299 130809856 = 14276875 := boundary boundary44 ok44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q45 : List (ℕ × ℕ) := [(262144,14303984)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed45 : PLift (Checked 130809856 14276875 q45) := ⟨by decide +kernel⟩

theorem ok45 : Checked 130809856 14276875 q45 := sealed45.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary46 : Fc 24299 131072000 = 14303984 := boundary boundary45 ok45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q46 : List (ℕ × ℕ) := [(262144,14331130)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed46 : PLift (Checked 131072000 14303984 q46) := ⟨by decide +kernel⟩

theorem ok46 : Checked 131072000 14303984 q46 := sealed46.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary47 : Fc 24299 131334144 = 14331130 := boundary boundary46 ok46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q47 : List (ℕ × ℕ) := [(262144,14358165)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed47 : PLift (Checked 131334144 14331130 q47) := ⟨by decide +kernel⟩

theorem ok47 : Checked 131334144 14331130 q47 := sealed47.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary48 : Fc 24299 131596288 = 14358165 := boundary boundary47 ok47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q48 : List (ℕ × ℕ) := [(262144,14384996)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed48 : PLift (Checked 131596288 14358165 q48) := ⟨by decide +kernel⟩

theorem ok48 : Checked 131596288 14358165 q48 := sealed48.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary49 : Fc 24299 131858432 = 14384996 := boundary boundary48 ok48

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q49 : List (ℕ × ℕ) := [(206182,14406131),(262144,14411969)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed49 : PLift (Checked 131858432 14384996 q49) := ⟨by decide +kernel⟩

theorem ok49 : Checked 131858432 14384996 q49 := sealed49.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary50 : Fc 24299 132120576 = 14411969 := boundary boundary49 ok49

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q50 : List (ℕ × ℕ) := [(262144,14438943)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed50 : PLift (Checked 132120576 14411969 q50) := ⟨by decide +kernel⟩

theorem ok50 : Checked 132120576 14411969 q50 := sealed50.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary51 : Fc 24299 132382720 = 14438943 := boundary boundary50 ok50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q51 : List (ℕ × ℕ) := [(262144,14466055)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed51 : PLift (Checked 132382720 14438943 q51) := ⟨by decide +kernel⟩

theorem ok51 : Checked 132382720 14438943 q51 := sealed51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary52 : Fc 24299 132644864 = 14466055 := boundary boundary51 ok51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q52 : List (ℕ × ℕ) := [(262144,14493299)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed52 : PLift (Checked 132644864 14466055 q52) := ⟨by decide +kernel⟩

theorem ok52 : Checked 132644864 14466055 q52 := sealed52.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary53 : Fc 24299 132907008 = 14493299 := boundary boundary52 ok52

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q53 : List (ℕ × ℕ) := [(262144,14520299)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed53 : PLift (Checked 132907008 14493299 q53) := ⟨by decide +kernel⟩

theorem ok53 : Checked 132907008 14493299 q53 := sealed53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary54 : Fc 24299 133169152 = 14520299 := boundary boundary53 ok53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q54 : List (ℕ × ℕ) := [(262144,14547098)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed54 : PLift (Checked 133169152 14520299 q54) := ⟨by decide +kernel⟩

theorem ok54 : Checked 133169152 14520299 q54 := sealed54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary55 : Fc 24299 133431296 = 14547098 := boundary boundary54 ok54

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q55 : List (ℕ × ℕ) := [(262144,14574111)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed55 : PLift (Checked 133431296 14547098 q55) := ⟨by decide +kernel⟩

theorem ok55 : Checked 133431296 14547098 q55 := sealed55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary56 : Fc 24299 133693440 = 14574111 := boundary boundary55 ok55

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q56 : List (ℕ × ℕ) := [(262144,14601167)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed56 : PLift (Checked 133693440 14574111 q56) := ⟨by decide +kernel⟩

theorem ok56 : Checked 133693440 14574111 q56 := sealed56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary57 : Fc 24299 133955584 = 14601167 := boundary boundary56 ok56

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q57 : List (ℕ × ℕ) := [(262144,14628144)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed57 : PLift (Checked 133955584 14601167 q57) := ⟨by decide +kernel⟩

theorem ok57 : Checked 133955584 14601167 q57 := sealed57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary58 : Fc 24299 134217728 = 14628144 := boundary boundary57 ok57

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q58 : List (ℕ × ℕ) := [(262144,14655245)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed58 : PLift (Checked 134217728 14628144 q58) := ⟨by decide +kernel⟩

theorem ok58 : Checked 134217728 14628144 q58 := sealed58.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary59 : Fc 24299 134479872 = 14655245 := boundary boundary58 ok58

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q59 : List (ℕ × ℕ) := [(262144,14682294)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed59 : PLift (Checked 134479872 14655245 q59) := ⟨by decide +kernel⟩

theorem ok59 : Checked 134479872 14655245 q59 := sealed59.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary60 : Fc 24299 134742016 = 14682294 := boundary boundary59 ok59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q60 : List (ℕ × ℕ) := [(262144,14709128)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed60 : PLift (Checked 134742016 14682294 q60) := ⟨by decide +kernel⟩

theorem ok60 : Checked 134742016 14682294 q60 := sealed60.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary61 : Fc 24299 135004160 = 14709128 := boundary boundary60 ok60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q61 : List (ℕ × ℕ) := [(262144,14736119)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed61 : PLift (Checked 135004160 14709128 q61) := ⟨by decide +kernel⟩

theorem ok61 : Checked 135004160 14709128 q61 := sealed61.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary62 : Fc 24299 135266304 = 14736119 := boundary boundary61 ok61

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q62 : List (ℕ × ℕ) := [(262144,14763027)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed62 : PLift (Checked 135266304 14736119 q62) := ⟨by decide +kernel⟩

theorem ok62 : Checked 135266304 14736119 q62 := sealed62.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary63 : Fc 24299 135528448 = 14763027 := boundary boundary62 ok62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q63 : List (ℕ × ℕ) := [(262144,14789875)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed63 : PLift (Checked 135528448 14763027 q63) := ⟨by decide +kernel⟩

theorem ok63 : Checked 135528448 14763027 q63 := sealed63.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary64 : Fc 24299 135790592 = 14789875 := boundary boundary63 ok63

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q64 : List (ℕ × ℕ) := [(262144,14816904)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed64 : PLift (Checked 135790592 14789875 q64) := ⟨by decide +kernel⟩

theorem ok64 : Checked 135790592 14789875 q64 := sealed64.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary65 : Fc 24299 136052736 = 14816904 := boundary boundary64 ok64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q65 : List (ℕ × ℕ) := [(262144,14844065)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed65 : PLift (Checked 136052736 14816904 q65) := ⟨by decide +kernel⟩

theorem ok65 : Checked 136052736 14816904 q65 := sealed65.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary66 : Fc 24299 136314880 = 14844065 := boundary boundary65 ok65

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q66 : List (ℕ × ℕ) := [(262144,14870933)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed66 : PLift (Checked 136314880 14844065 q66) := ⟨by decide +kernel⟩

theorem ok66 : Checked 136314880 14844065 q66 := sealed66.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary67 : Fc 24299 136577024 = 14870933 := boundary boundary66 ok66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q67 : List (ℕ × ℕ) := [(262144,14897896)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed67 : PLift (Checked 136577024 14870933 q67) := ⟨by decide +kernel⟩

theorem ok67 : Checked 136577024 14870933 q67 := sealed67.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary68 : Fc 24299 136839168 = 14897896 := boundary boundary67 ok67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q68 : List (ℕ × ℕ) := [(262144,14925007)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed68 : PLift (Checked 136839168 14897896 q68) := ⟨by decide +kernel⟩

theorem ok68 : Checked 136839168 14897896 q68 := sealed68.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary69 : Fc 24299 137101312 = 14925007 := boundary boundary68 ok68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q69 : List (ℕ × ℕ) := [(262144,14952116)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed69 : PLift (Checked 137101312 14925007 q69) := ⟨by decide +kernel⟩

theorem ok69 : Checked 137101312 14925007 q69 := sealed69.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary70 : Fc 24299 137363456 = 14952116 := boundary boundary69 ok69

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q70 : List (ℕ × ℕ) := [(262144,14979037)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed70 : PLift (Checked 137363456 14952116 q70) := ⟨by decide +kernel⟩

theorem ok70 : Checked 137363456 14952116 q70 := sealed70.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary71 : Fc 24299 137625600 = 14979037 := boundary boundary70 ok70

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q71 : List (ℕ × ℕ) := [(262144,15006102)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed71 : PLift (Checked 137625600 14979037 q71) := ⟨by decide +kernel⟩

theorem ok71 : Checked 137625600 14979037 q71 := sealed71.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary72 : Fc 24299 137887744 = 15006102 := boundary boundary71 ok71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q72 : List (ℕ × ℕ) := [(262144,15032991)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed72 : PLift (Checked 137887744 15006102 q72) := ⟨by decide +kernel⟩

theorem ok72 : Checked 137887744 15006102 q72 := sealed72.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary73 : Fc 24299 138149888 = 15032991 := boundary boundary72 ok72

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q73 : List (ℕ × ℕ) := [(262144,15060051)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed73 : PLift (Checked 138149888 15032991 q73) := ⟨by decide +kernel⟩

theorem ok73 : Checked 138149888 15032991 q73 := sealed73.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary74 : Fc 24299 138412032 = 15060051 := boundary boundary73 ok73

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q74 : List (ℕ × ℕ) := [(262144,15086968)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed74 : PLift (Checked 138412032 15060051 q74) := ⟨by decide +kernel⟩

theorem ok74 : Checked 138412032 15060051 q74 := sealed74.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary75 : Fc 24299 138674176 = 15086968 := boundary boundary74 ok74

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q75 : List (ℕ × ℕ) := [(262144,15114084)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed75 : PLift (Checked 138674176 15086968 q75) := ⟨by decide +kernel⟩

theorem ok75 : Checked 138674176 15086968 q75 := sealed75.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary76 : Fc 24299 138936320 = 15114084 := boundary boundary75 ok75

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q76 : List (ℕ × ℕ) := [(73896,15121619),(262144,15141005)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed76 : PLift (Checked 138936320 15114084 q76) := ⟨by decide +kernel⟩

theorem ok76 : Checked 138936320 15114084 q76 := sealed76.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary77 : Fc 24299 139198464 = 15141005 := boundary boundary76 ok76

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q77 : List (ℕ × ℕ) := [(262144,15167796)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed77 : PLift (Checked 139198464 15141005 q77) := ⟨by decide +kernel⟩

theorem ok77 : Checked 139198464 15141005 q77 := sealed77.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary78 : Fc 24299 139460608 = 15167796 := boundary boundary77 ok77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q78 : List (ℕ × ℕ) := [(262144,15194758)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed78 : PLift (Checked 139460608 15167796 q78) := ⟨by decide +kernel⟩

theorem ok78 : Checked 139460608 15167796 q78 := sealed78.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary79 : Fc 24299 139722752 = 15194758 := boundary boundary78 ok78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q79 : List (ℕ × ℕ) := [(262144,15221804)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed79 : PLift (Checked 139722752 15194758 q79) := ⟨by decide +kernel⟩

theorem ok79 : Checked 139722752 15194758 q79 := sealed79.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary80 : Fc 24299 139984896 = 15221804 := boundary boundary79 ok79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q80 : List (ℕ × ℕ) := [(262144,15248801)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed80 : PLift (Checked 139984896 15221804 q80) := ⟨by decide +kernel⟩

theorem ok80 : Checked 139984896 15221804 q80 := sealed80.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary81 : Fc 24299 140247040 = 15248801 := boundary boundary80 ok80

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q81 : List (ℕ × ℕ) := [(262144,15275711)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed81 : PLift (Checked 140247040 15248801 q81) := ⟨by decide +kernel⟩

theorem ok81 : Checked 140247040 15248801 q81 := sealed81.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary82 : Fc 24299 140509184 = 15275711 := boundary boundary81 ok81

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q82 : List (ℕ × ℕ) := [(262144,15302753)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed82 : PLift (Checked 140509184 15275711 q82) := ⟨by decide +kernel⟩

theorem ok82 : Checked 140509184 15275711 q82 := sealed82.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary83 : Fc 24299 140771328 = 15302753 := boundary boundary82 ok82

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q83 : List (ℕ × ℕ) := [(262144,15329679)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed83 : PLift (Checked 140771328 15302753 q83) := ⟨by decide +kernel⟩

theorem ok83 : Checked 140771328 15302753 q83 := sealed83.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary84 : Fc 24299 141033472 = 15329679 := boundary boundary83 ok83

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q84 : List (ℕ × ℕ) := [(262144,15356626)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed84 : PLift (Checked 141033472 15329679 q84) := ⟨by decide +kernel⟩

theorem ok84 : Checked 141033472 15329679 q84 := sealed84.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary85 : Fc 24299 141295616 = 15356626 := boundary boundary84 ok84

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q85 : List (ℕ × ℕ) := [(262144,15383519)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed85 : PLift (Checked 141295616 15356626 q85) := ⟨by decide +kernel⟩

theorem ok85 : Checked 141295616 15356626 q85 := sealed85.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary86 : Fc 24299 141557760 = 15383519 := boundary boundary85 ok85

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q86 : List (ℕ × ℕ) := [(262144,15410478)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed86 : PLift (Checked 141557760 15383519 q86) := ⟨by decide +kernel⟩

theorem ok86 : Checked 141557760 15383519 q86 := sealed86.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary87 : Fc 24299 141819904 = 15410478 := boundary boundary86 ok86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q87 : List (ℕ × ℕ) := [(262144,15437386)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed87 : PLift (Checked 141819904 15410478 q87) := ⟨by decide +kernel⟩

theorem ok87 : Checked 141819904 15410478 q87 := sealed87.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary88 : Fc 24299 142082048 = 15437386 := boundary boundary87 ok87

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q88 : List (ℕ × ℕ) := [(262144,15464200)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed88 : PLift (Checked 142082048 15437386 q88) := ⟨by decide +kernel⟩

theorem ok88 : Checked 142082048 15437386 q88 := sealed88.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary89 : Fc 24299 142344192 = 15464200 := boundary boundary88 ok88

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q89 : List (ℕ × ℕ) := [(262144,15490968)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed89 : PLift (Checked 142344192 15464200 q89) := ⟨by decide +kernel⟩

theorem ok89 : Checked 142344192 15464200 q89 := sealed89.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary90 : Fc 24299 142606336 = 15490968 := boundary boundary89 ok89

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q90 : List (ℕ × ℕ) := [(262144,15517959)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed90 : PLift (Checked 142606336 15490968 q90) := ⟨by decide +kernel⟩

theorem ok90 : Checked 142606336 15490968 q90 := sealed90.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary91 : Fc 24299 142868480 = 15517959 := boundary boundary90 ok90

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q91 : List (ℕ × ℕ) := [(262144,15544860)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed91 : PLift (Checked 142868480 15517959 q91) := ⟨by decide +kernel⟩

theorem ok91 : Checked 142868480 15517959 q91 := sealed91.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary92 : Fc 24299 143130624 = 15544860 := boundary boundary91 ok91

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q92 : List (ℕ × ℕ) := [(262144,15571682)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed92 : PLift (Checked 143130624 15544860 q92) := ⟨by decide +kernel⟩

theorem ok92 : Checked 143130624 15544860 q92 := sealed92.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary93 : Fc 24299 143392768 = 15571682 := boundary boundary92 ok92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q93 : List (ℕ × ℕ) := [(262144,15598749)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed93 : PLift (Checked 143392768 15571682 q93) := ⟨by decide +kernel⟩

theorem ok93 : Checked 143392768 15571682 q93 := sealed93.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary94 : Fc 24299 143654912 = 15598749 := boundary boundary93 ok93

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q94 : List (ℕ × ℕ) := [(262144,15625629)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed94 : PLift (Checked 143654912 15598749 q94) := ⟨by decide +kernel⟩

theorem ok94 : Checked 143654912 15598749 q94 := sealed94.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary95 : Fc 24299 143917056 = 15625629 := boundary boundary94 ok94

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q95 : List (ℕ × ℕ) := [(262144,15652479)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed95 : PLift (Checked 143917056 15625629 q95) := ⟨by decide +kernel⟩

theorem ok95 : Checked 143917056 15625629 q95 := sealed95.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary96 : Fc 24299 144179200 = 15652479 := boundary boundary95 ok95

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q96 : List (ℕ × ℕ) := [(262144,15679546)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed96 : PLift (Checked 144179200 15652479 q96) := ⟨by decide +kernel⟩

theorem ok96 : Checked 144179200 15652479 q96 := sealed96.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary97 : Fc 24299 144441344 = 15679546 := boundary boundary96 ok96

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q97 : List (ℕ × ℕ) := [(262144,15706379)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed97 : PLift (Checked 144441344 15679546 q97) := ⟨by decide +kernel⟩

theorem ok97 : Checked 144441344 15679546 q97 := sealed97.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary98 : Fc 24299 144703488 = 15706379 := boundary boundary97 ok97

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q98 : List (ℕ × ℕ) := [(262144,15733428)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed98 : PLift (Checked 144703488 15706379 q98) := ⟨by decide +kernel⟩

theorem ok98 : Checked 144703488 15706379 q98 := sealed98.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary99 : Fc 24299 144965632 = 15733428 := boundary boundary98 ok98

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q99 : List (ℕ × ℕ) := [(262144,15760173)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed99 : PLift (Checked 144965632 15733428 q99) := ⟨by decide +kernel⟩

theorem ok99 : Checked 144965632 15733428 q99 := sealed99.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary100 : Fc 24299 145227776 = 15760173 := boundary boundary99 ok99

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q100 : List (ℕ × ℕ) := [(262144,15787082)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed100 : PLift (Checked 145227776 15760173 q100) := ⟨by decide +kernel⟩

theorem ok100 : Checked 145227776 15760173 q100 := sealed100.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary101 : Fc 24299 145489920 = 15787082 := boundary boundary100 ok100

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q101 : List (ℕ × ℕ) := [(262144,15813981)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed101 : PLift (Checked 145489920 15787082 q101) := ⟨by decide +kernel⟩

theorem ok101 : Checked 145489920 15787082 q101 := sealed101.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary102 : Fc 24299 145752064 = 15813981 := boundary boundary101 ok101

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q102 : List (ℕ × ℕ) := [(55288,15819633),(262144,15840994)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed102 : PLift (Checked 145752064 15813981 q102) := ⟨by decide +kernel⟩

theorem ok102 : Checked 145752064 15813981 q102 := sealed102.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary103 : Fc 24299 146014208 = 15840994 := boundary boundary102 ok102

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q103 : List (ℕ × ℕ) := [(262144,15867920)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed103 : PLift (Checked 146014208 15840994 q103) := ⟨by decide +kernel⟩

theorem ok103 : Checked 146014208 15840994 q103 := sealed103.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary104 : Fc 24299 146276352 = 15867920 := boundary boundary103 ok103

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q104 : List (ℕ × ℕ) := [(262144,15894808)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed104 : PLift (Checked 146276352 15867920 q104) := ⟨by decide +kernel⟩

theorem ok104 : Checked 146276352 15867920 q104 := sealed104.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary105 : Fc 24299 146538496 = 15894808 := boundary boundary104 ok104

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q105 : List (ℕ × ℕ) := [(262144,15921639)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed105 : PLift (Checked 146538496 15894808 q105) := ⟨by decide +kernel⟩

theorem ok105 : Checked 146538496 15894808 q105 := sealed105.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary106 : Fc 24299 146800640 = 15921639 := boundary boundary105 ok105

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q106 : List (ℕ × ℕ) := [(262144,15948593)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed106 : PLift (Checked 146800640 15921639 q106) := ⟨by decide +kernel⟩

theorem ok106 : Checked 146800640 15921639 q106 := sealed106.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary107 : Fc 24299 147062784 = 15948593 := boundary boundary106 ok106

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q107 : List (ℕ × ℕ) := [(262144,15975552)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed107 : PLift (Checked 147062784 15948593 q107) := ⟨by decide +kernel⟩

theorem ok107 : Checked 147062784 15948593 q107 := sealed107.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary108 : Fc 24299 147324928 = 15975552 := boundary boundary107 ok107

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q108 : List (ℕ × ℕ) := [(262144,16002324)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed108 : PLift (Checked 147324928 15975552 q108) := ⟨by decide +kernel⟩

theorem ok108 : Checked 147324928 15975552 q108 := sealed108.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary109 : Fc 24299 147587072 = 16002324 := boundary boundary108 ok108

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q109 : List (ℕ × ℕ) := [(262144,16029171)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed109 : PLift (Checked 147587072 16002324 q109) := ⟨by decide +kernel⟩

theorem ok109 : Checked 147587072 16002324 q109 := sealed109.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary110 : Fc 24299 147849216 = 16029171 := boundary boundary109 ok109

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q110 : List (ℕ × ℕ) := [(262144,16056072)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed110 : PLift (Checked 147849216 16029171 q110) := ⟨by decide +kernel⟩

theorem ok110 : Checked 147849216 16029171 q110 := sealed110.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary111 : Fc 24299 148111360 = 16056072 := boundary boundary110 ok110

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q111 : List (ℕ × ℕ) := [(262144,16082984)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed111 : PLift (Checked 148111360 16056072 q111) := ⟨by decide +kernel⟩

theorem ok111 : Checked 148111360 16056072 q111 := sealed111.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary112 : Fc 24299 148373504 = 16082984 := boundary boundary111 ok111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q112 : List (ℕ × ℕ) := [(262144,16109873)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed112 : PLift (Checked 148373504 16082984 q112) := ⟨by decide +kernel⟩

theorem ok112 : Checked 148373504 16082984 q112 := sealed112.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary113 : Fc 24299 148635648 = 16109873 := boundary boundary112 ok112

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q113 : List (ℕ × ℕ) := [(262144,16136686)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed113 : PLift (Checked 148635648 16109873 q113) := ⟨by decide +kernel⟩

theorem ok113 : Checked 148635648 16109873 q113 := sealed113.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary114 : Fc 24299 148897792 = 16136686 := boundary boundary113 ok113

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q114 : List (ℕ × ℕ) := [(262144,16163559)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed114 : PLift (Checked 148897792 16136686 q114) := ⟨by decide +kernel⟩

theorem ok114 : Checked 148897792 16136686 q114 := sealed114.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary115 : Fc 24299 149159936 = 16163559 := boundary boundary114 ok114

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q115 : List (ℕ × ℕ) := [(262144,16190346)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed115 : PLift (Checked 149159936 16163559 q115) := ⟨by decide +kernel⟩

theorem ok115 : Checked 149159936 16163559 q115 := sealed115.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary116 : Fc 24299 149422080 = 16190346 := boundary boundary115 ok115

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q116 : List (ℕ × ℕ) := [(262144,16217184)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed116 : PLift (Checked 149422080 16190346 q116) := ⟨by decide +kernel⟩

theorem ok116 : Checked 149422080 16190346 q116 := sealed116.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary117 : Fc 24299 149684224 = 16217184 := boundary boundary116 ok116

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q117 : List (ℕ × ℕ) := [(262144,16244147)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed117 : PLift (Checked 149684224 16217184 q117) := ⟨by decide +kernel⟩

theorem ok117 : Checked 149684224 16217184 q117 := sealed117.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary118 : Fc 24299 149946368 = 16244147 := boundary boundary117 ok117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q118 : List (ℕ × ℕ) := [(262144,16271011)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed118 : PLift (Checked 149946368 16244147 q118) := ⟨by decide +kernel⟩

theorem ok118 : Checked 149946368 16244147 q118 := sealed118.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary119 : Fc 24299 150208512 = 16271011 := boundary boundary118 ok118

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q119 : List (ℕ × ℕ) := [(262144,16297965)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed119 : PLift (Checked 150208512 16271011 q119) := ⟨by decide +kernel⟩

theorem ok119 : Checked 150208512 16271011 q119 := sealed119.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary120 : Fc 24299 150470656 = 16297965 := boundary boundary119 ok119

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q120 : List (ℕ × ℕ) := [(262144,16324833)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed120 : PLift (Checked 150470656 16297965 q120) := ⟨by decide +kernel⟩

theorem ok120 : Checked 150470656 16297965 q120 := sealed120.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary121 : Fc 24299 150732800 = 16324833 := boundary boundary120 ok120

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q121 : List (ℕ × ℕ) := [(262144,16351676)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed121 : PLift (Checked 150732800 16324833 q121) := ⟨by decide +kernel⟩

theorem ok121 : Checked 150732800 16324833 q121 := sealed121.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary122 : Fc 24299 150994944 = 16351676 := boundary boundary121 ok121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q122 : List (ℕ × ℕ) := [(262144,16378467)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed122 : PLift (Checked 150994944 16351676 q122) := ⟨by decide +kernel⟩

theorem ok122 : Checked 150994944 16351676 q122 := sealed122.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary123 : Fc 24299 151257088 = 16378467 := boundary boundary122 ok122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q123 : List (ℕ × ℕ) := [(262144,16405266)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed123 : PLift (Checked 151257088 16378467 q123) := ⟨by decide +kernel⟩

theorem ok123 : Checked 151257088 16378467 q123 := sealed123.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary124 : Fc 24299 151519232 = 16405266 := boundary boundary123 ok123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q124 : List (ℕ × ℕ) := [(262144,16432099)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed124 : PLift (Checked 151519232 16405266 q124) := ⟨by decide +kernel⟩

theorem ok124 : Checked 151519232 16405266 q124 := sealed124.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary125 : Fc 24299 151781376 = 16432099 := boundary boundary124 ok124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q125 : List (ℕ × ℕ) := [(262144,16458763)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed125 : PLift (Checked 151781376 16432099 q125) := ⟨by decide +kernel⟩

theorem ok125 : Checked 151781376 16432099 q125 := sealed125.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary126 : Fc 24299 152043520 = 16458763 := boundary boundary125 ok125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q126 : List (ℕ × ℕ) := [(262144,16485733)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed126 : PLift (Checked 152043520 16458763 q126) := ⟨by decide +kernel⟩

theorem ok126 : Checked 152043520 16458763 q126 := sealed126.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary127 : Fc 24299 152305664 = 16485733 := boundary boundary126 ok126

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q127 : List (ℕ × ℕ) := [(132821,16499383),(262144,16512672)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed127 : PLift (Checked 152305664 16485733 q127) := ⟨by decide +kernel⟩

theorem ok127 : Checked 152305664 16485733 q127 := sealed127.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary128 : Fc 24299 152567808 = 16512672 := boundary boundary127 ok127

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q128 : List (ℕ × ℕ) := [(262144,16539488)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed128 : PLift (Checked 152567808 16512672 q128) := ⟨by decide +kernel⟩

theorem ok128 : Checked 152567808 16512672 q128 := sealed128.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary129 : Fc 24299 152829952 = 16539488 := boundary boundary128 ok128

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q129 : List (ℕ × ℕ) := [(262144,16566346)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed129 : PLift (Checked 152829952 16539488 q129) := ⟨by decide +kernel⟩

theorem ok129 : Checked 152829952 16539488 q129 := sealed129.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary130 : Fc 24299 153092096 = 16566346 := boundary boundary129 ok129

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q130 : List (ℕ × ℕ) := [(262144,16593149)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed130 : PLift (Checked 153092096 16566346 q130) := ⟨by decide +kernel⟩

theorem ok130 : Checked 153092096 16566346 q130 := sealed130.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary131 : Fc 24299 153354240 = 16593149 := boundary boundary130 ok130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q131 : List (ℕ × ℕ) := [(262144,16620056)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed131 : PLift (Checked 153354240 16593149 q131) := ⟨by decide +kernel⟩

theorem ok131 : Checked 153354240 16593149 q131 := sealed131.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary132 : Fc 24299 153616384 = 16620056 := boundary boundary131 ok131

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q132 : List (ℕ × ℕ) := [(262144,16646827)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed132 : PLift (Checked 153616384 16620056 q132) := ⟨by decide +kernel⟩

theorem ok132 : Checked 153616384 16620056 q132 := sealed132.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary133 : Fc 24299 153878528 = 16646827 := boundary boundary132 ok132

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q133 : List (ℕ × ℕ) := [(262144,16673813)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed133 : PLift (Checked 153878528 16646827 q133) := ⟨by decide +kernel⟩

theorem ok133 : Checked 153878528 16646827 q133 := sealed133.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary134 : Fc 24299 154140672 = 16673813 := boundary boundary133 ok133

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q134 : List (ℕ × ℕ) := [(262144,16700723)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed134 : PLift (Checked 154140672 16673813 q134) := ⟨by decide +kernel⟩

theorem ok134 : Checked 154140672 16673813 q134 := sealed134.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary135 : Fc 24299 154402816 = 16700723 := boundary boundary134 ok134

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q135 : List (ℕ × ℕ) := [(262144,16727524)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed135 : PLift (Checked 154402816 16700723 q135) := ⟨by decide +kernel⟩

theorem ok135 : Checked 154402816 16700723 q135 := sealed135.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary136 : Fc 24299 154664960 = 16727524 := boundary boundary135 ok135

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q136 : List (ℕ × ℕ) := [(262144,16754396)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed136 : PLift (Checked 154664960 16727524 q136) := ⟨by decide +kernel⟩

theorem ok136 : Checked 154664960 16727524 q136 := sealed136.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary137 : Fc 24299 154927104 = 16754396 := boundary boundary136 ok136

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q137 : List (ℕ × ℕ) := [(262144,16781171)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed137 : PLift (Checked 154927104 16754396 q137) := ⟨by decide +kernel⟩

theorem ok137 : Checked 154927104 16754396 q137 := sealed137.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary138 : Fc 24299 155189248 = 16781171 := boundary boundary137 ok137

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q138 : List (ℕ × ℕ) := [(262144,16807906)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed138 : PLift (Checked 155189248 16781171 q138) := ⟨by decide +kernel⟩

theorem ok138 : Checked 155189248 16781171 q138 := sealed138.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary139 : Fc 24299 155451392 = 16807906 := boundary boundary138 ok138

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q139 : List (ℕ × ℕ) := [(262144,16834639)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed139 : PLift (Checked 155451392 16807906 q139) := ⟨by decide +kernel⟩

theorem ok139 : Checked 155451392 16807906 q139 := sealed139.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary140 : Fc 24299 155713536 = 16834639 := boundary boundary139 ok139

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q140 : List (ℕ × ℕ) := [(262144,16861449)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed140 : PLift (Checked 155713536 16834639 q140) := ⟨by decide +kernel⟩

theorem ok140 : Checked 155713536 16834639 q140 := sealed140.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary141 : Fc 24299 155975680 = 16861449 := boundary boundary140 ok140

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q141 : List (ℕ × ℕ) := [(262144,16888347)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed141 : PLift (Checked 155975680 16861449 q141) := ⟨by decide +kernel⟩

theorem ok141 : Checked 155975680 16861449 q141 := sealed141.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary142 : Fc 24299 156237824 = 16888347 := boundary boundary141 ok141

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q142 : List (ℕ × ℕ) := [(262144,16915179)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed142 : PLift (Checked 156237824 16888347 q142) := ⟨by decide +kernel⟩

theorem ok142 : Checked 156237824 16888347 q142 := sealed142.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary143 : Fc 24299 156499968 = 16915179 := boundary boundary142 ok142

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q143 : List (ℕ × ℕ) := [(262144,16941909)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed143 : PLift (Checked 156499968 16915179 q143) := ⟨by decide +kernel⟩

theorem ok143 : Checked 156499968 16915179 q143 := sealed143.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary144 : Fc 24299 156762112 = 16941909 := boundary boundary143 ok143

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q144 : List (ℕ × ℕ) := [(262144,16968758)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed144 : PLift (Checked 156762112 16941909 q144) := ⟨by decide +kernel⟩

theorem ok144 : Checked 156762112 16941909 q144 := sealed144.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary145 : Fc 24299 157024256 = 16968758 := boundary boundary144 ok144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q145 : List (ℕ × ℕ) := [(262144,16995587)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed145 : PLift (Checked 157024256 16968758 q145) := ⟨by decide +kernel⟩

theorem ok145 : Checked 157024256 16968758 q145 := sealed145.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary146 : Fc 24299 157286400 = 16995587 := boundary boundary145 ok145

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q146 : List (ℕ × ℕ) := [(262144,17022268)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed146 : PLift (Checked 157286400 16995587 q146) := ⟨by decide +kernel⟩

theorem ok146 : Checked 157286400 16995587 q146 := sealed146.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary147 : Fc 24299 157548544 = 17022268 := boundary boundary146 ok146

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q147 : List (ℕ × ℕ) := [(262144,17049090)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed147 : PLift (Checked 157548544 17022268 q147) := ⟨by decide +kernel⟩

theorem ok147 : Checked 157548544 17022268 q147 := sealed147.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary148 : Fc 24299 157810688 = 17049090 := boundary boundary147 ok147

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q148 : List (ℕ × ℕ) := [(262144,17075838)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed148 : PLift (Checked 157810688 17049090 q148) := ⟨by decide +kernel⟩

theorem ok148 : Checked 157810688 17049090 q148 := sealed148.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary149 : Fc 24299 158072832 = 17075838 := boundary boundary148 ok148

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q149 : List (ℕ × ℕ) := [(262144,17102627)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed149 : PLift (Checked 158072832 17075838 q149) := ⟨by decide +kernel⟩

theorem ok149 : Checked 158072832 17075838 q149 := sealed149.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary150 : Fc 24299 158334976 = 17102627 := boundary boundary149 ok149

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q150 : List (ℕ × ℕ) := [(262144,17129408)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed150 : PLift (Checked 158334976 17102627 q150) := ⟨by decide +kernel⟩

theorem ok150 : Checked 158334976 17102627 q150 := sealed150.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary151 : Fc 24299 158597120 = 17129408 := boundary boundary150 ok150

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q151 : List (ℕ × ℕ) := [(262144,17156188)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed151 : PLift (Checked 158597120 17129408 q151) := ⟨by decide +kernel⟩

theorem ok151 : Checked 158597120 17129408 q151 := sealed151.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary152 : Fc 24299 158859264 = 17156188 := boundary boundary151 ok151

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q152 : List (ℕ × ℕ) := [(36846,17159934),(262144,17183006)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed152 : PLift (Checked 158859264 17156188 q152) := ⟨by decide +kernel⟩

theorem ok152 : Checked 158859264 17156188 q152 := sealed152.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary153 : Fc 24299 159121408 = 17183006 := boundary boundary152 ok152

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q153 : List (ℕ × ℕ) := [(262144,17209665)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed153 : PLift (Checked 159121408 17183006 q153) := ⟨by decide +kernel⟩

theorem ok153 : Checked 159121408 17183006 q153 := sealed153.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary154 : Fc 24299 159383552 = 17209665 := boundary boundary153 ok153

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q154 : List (ℕ × ℕ) := [(262144,17236328)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed154 : PLift (Checked 159383552 17209665 q154) := ⟨by decide +kernel⟩

theorem ok154 : Checked 159383552 17209665 q154 := sealed154.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary155 : Fc 24299 159645696 = 17236328 := boundary boundary154 ok154

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q155 : List (ℕ × ℕ) := [(262144,17263095)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed155 : PLift (Checked 159645696 17236328 q155) := ⟨by decide +kernel⟩

theorem ok155 : Checked 159645696 17236328 q155 := sealed155.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary156 : Fc 24299 159907840 = 17263095 := boundary boundary155 ok155

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q156 : List (ℕ × ℕ) := [(262144,17289833)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed156 : PLift (Checked 159907840 17263095 q156) := ⟨by decide +kernel⟩

theorem ok156 : Checked 159907840 17263095 q156 := sealed156.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary157 : Fc 24299 160169984 = 17289833 := boundary boundary156 ok156

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q157 : List (ℕ × ℕ) := [(262144,17316732)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed157 : PLift (Checked 160169984 17289833 q157) := ⟨by decide +kernel⟩

theorem ok157 : Checked 160169984 17289833 q157 := sealed157.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary158 : Fc 24299 160432128 = 17316732 := boundary boundary157 ok157

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q158 : List (ℕ × ℕ) := [(262144,17343441)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed158 : PLift (Checked 160432128 17316732 q158) := ⟨by decide +kernel⟩

theorem ok158 : Checked 160432128 17316732 q158 := sealed158.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary159 : Fc 24299 160694272 = 17343441 := boundary boundary158 ok158

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q159 : List (ℕ × ℕ) := [(262144,17370083)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed159 : PLift (Checked 160694272 17343441 q159) := ⟨by decide +kernel⟩

theorem ok159 : Checked 160694272 17343441 q159 := sealed159.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary160 : Fc 24299 160956416 = 17370083 := boundary boundary159 ok159

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q160 : List (ℕ × ℕ) := [(262144,17396841)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed160 : PLift (Checked 160956416 17370083 q160) := ⟨by decide +kernel⟩

theorem ok160 : Checked 160956416 17370083 q160 := sealed160.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary161 : Fc 24299 161218560 = 17396841 := boundary boundary160 ok160

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q161 : List (ℕ × ℕ) := [(262144,17423613)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed161 : PLift (Checked 161218560 17396841 q161) := ⟨by decide +kernel⟩

theorem ok161 : Checked 161218560 17396841 q161 := sealed161.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary162 : Fc 24299 161480704 = 17423613 := boundary boundary161 ok161

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q162 : List (ℕ × ℕ) := [(262144,17450335)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed162 : PLift (Checked 161480704 17423613 q162) := ⟨by decide +kernel⟩

theorem ok162 : Checked 161480704 17423613 q162 := sealed162.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary163 : Fc 24299 161742848 = 17450335 := boundary boundary162 ok162

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q163 : List (ℕ × ℕ) := [(262144,17477232)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed163 : PLift (Checked 161742848 17450335 q163) := ⟨by decide +kernel⟩

theorem ok163 : Checked 161742848 17450335 q163 := sealed163.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary164 : Fc 24299 162004992 = 17477232 := boundary boundary163 ok163

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q164 : List (ℕ × ℕ) := [(262144,17503827)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed164 : PLift (Checked 162004992 17477232 q164) := ⟨by decide +kernel⟩

theorem ok164 : Checked 162004992 17477232 q164 := sealed164.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary165 : Fc 24299 162267136 = 17503827 := boundary boundary164 ok164

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q165 : List (ℕ × ℕ) := [(262144,17530664)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed165 : PLift (Checked 162267136 17503827 q165) := ⟨by decide +kernel⟩

theorem ok165 : Checked 162267136 17503827 q165 := sealed165.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary166 : Fc 24299 162529280 = 17530664 := boundary boundary165 ok165

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q166 : List (ℕ × ℕ) := [(262144,17557430)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed166 : PLift (Checked 162529280 17530664 q166) := ⟨by decide +kernel⟩

theorem ok166 : Checked 162529280 17530664 q166 := sealed166.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary167 : Fc 24299 162791424 = 17557430 := boundary boundary166 ok166

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q167 : List (ℕ × ℕ) := [(262144,17584186)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed167 : PLift (Checked 162791424 17557430 q167) := ⟨by decide +kernel⟩

theorem ok167 : Checked 162791424 17557430 q167 := sealed167.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary168 : Fc 24299 163053568 = 17584186 := boundary boundary167 ok167

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q168 : List (ℕ × ℕ) := [(262144,17611018)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed168 : PLift (Checked 163053568 17584186 q168) := ⟨by decide +kernel⟩

theorem ok168 : Checked 163053568 17584186 q168 := sealed168.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary169 : Fc 24299 163315712 = 17611018 := boundary boundary168 ok168

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q169 : List (ℕ × ℕ) := [(262144,17637668)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed169 : PLift (Checked 163315712 17611018 q169) := ⟨by decide +kernel⟩

theorem ok169 : Checked 163315712 17611018 q169 := sealed169.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary170 : Fc 24299 163577856 = 17637668 := boundary boundary169 ok169

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q170 : List (ℕ × ℕ) := [(262144,17664412)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed170 : PLift (Checked 163577856 17637668 q170) := ⟨by decide +kernel⟩

theorem ok170 : Checked 163577856 17637668 q170 := sealed170.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary171 : Fc 24299 163840000 = 17664412 := boundary boundary170 ok170

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q171 : List (ℕ × ℕ) := [(262144,17691199)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed171 : PLift (Checked 163840000 17664412 q171) := ⟨by decide +kernel⟩

theorem ok171 : Checked 163840000 17664412 q171 := sealed171.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary172 : Fc 24299 164102144 = 17691199 := boundary boundary171 ok171

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q172 : List (ℕ × ℕ) := [(262144,17717837)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed172 : PLift (Checked 164102144 17691199 q172) := ⟨by decide +kernel⟩

theorem ok172 : Checked 164102144 17691199 q172 := sealed172.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary173 : Fc 24299 164364288 = 17717837 := boundary boundary172 ok172

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q173 : List (ℕ × ℕ) := [(262144,17744541)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed173 : PLift (Checked 164364288 17717837 q173) := ⟨by decide +kernel⟩

theorem ok173 : Checked 164364288 17717837 q173 := sealed173.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary174 : Fc 24299 164626432 = 17744541 := boundary boundary173 ok173

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q174 : List (ℕ × ℕ) := [(262144,17771445)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed174 : PLift (Checked 164626432 17744541 q174) := ⟨by decide +kernel⟩

theorem ok174 : Checked 164626432 17744541 q174 := sealed174.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary175 : Fc 24299 164888576 = 17771445 := boundary boundary174 ok174

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q175 : List (ℕ × ℕ) := [(262144,17797996)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed175 : PLift (Checked 164888576 17771445 q175) := ⟨by decide +kernel⟩

theorem ok175 : Checked 164888576 17771445 q175 := sealed175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary176 : Fc 24299 165150720 = 17797996 := boundary boundary175 ok175

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q176 : List (ℕ × ℕ) := [(20624,17800064),(262144,17824650)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed176 : PLift (Checked 165150720 17797996 q176) := ⟨by decide +kernel⟩

theorem ok176 : Checked 165150720 17797996 q176 := sealed176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary177 : Fc 24299 165412864 = 17824650 := boundary boundary176 ok176

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q177 : List (ℕ × ℕ) := [(262144,17851423)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed177 : PLift (Checked 165412864 17824650 q177) := ⟨by decide +kernel⟩

theorem ok177 : Checked 165412864 17824650 q177 := sealed177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary178 : Fc 24299 165675008 = 17851423 := boundary boundary177 ok177

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q178 : List (ℕ × ℕ) := [(262144,17878117)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed178 : PLift (Checked 165675008 17851423 q178) := ⟨by decide +kernel⟩

theorem ok178 : Checked 165675008 17851423 q178 := sealed178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary179 : Fc 24299 165937152 = 17878117 := boundary boundary178 ok178

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q179 : List (ℕ × ℕ) := [(262144,17904748)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed179 : PLift (Checked 165937152 17878117 q179) := ⟨by decide +kernel⟩

theorem ok179 : Checked 165937152 17878117 q179 := sealed179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary180 : Fc 24299 166199296 = 17904748 := boundary boundary179 ok179

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q180 : List (ℕ × ℕ) := [(262144,17931666)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed180 : PLift (Checked 166199296 17904748 q180) := ⟨by decide +kernel⟩

theorem ok180 : Checked 166199296 17904748 q180 := sealed180.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary181 : Fc 24299 166461440 = 17931666 := boundary boundary180 ok180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q181 : List (ℕ × ℕ) := [(262144,17958262)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed181 : PLift (Checked 166461440 17931666 q181) := ⟨by decide +kernel⟩

theorem ok181 : Checked 166461440 17931666 q181 := sealed181.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary182 : Fc 24299 166723584 = 17958262 := boundary boundary181 ok181

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q182 : List (ℕ × ℕ) := [(262144,17984992)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed182 : PLift (Checked 166723584 17958262 q182) := ⟨by decide +kernel⟩

theorem ok182 : Checked 166723584 17958262 q182 := sealed182.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary183 : Fc 24299 166985728 = 17984992 := boundary boundary182 ok182

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q183 : List (ℕ × ℕ) := [(262144,18011657)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed183 : PLift (Checked 166985728 17984992 q183) := ⟨by decide +kernel⟩

theorem ok183 : Checked 166985728 17984992 q183 := sealed183.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary184 : Fc 24299 167247872 = 18011657 := boundary boundary183 ok183

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q184 : List (ℕ × ℕ) := [(262144,18038478)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed184 : PLift (Checked 167247872 18011657 q184) := ⟨by decide +kernel⟩

theorem ok184 : Checked 167247872 18011657 q184 := sealed184.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary185 : Fc 24299 167510016 = 18038478 := boundary boundary184 ok184

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q185 : List (ℕ × ℕ) := [(262144,18065229)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed185 : PLift (Checked 167510016 18038478 q185) := ⟨by decide +kernel⟩

theorem ok185 : Checked 167510016 18038478 q185 := sealed185.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary186 : Fc 24299 167772160 = 18065229 := boundary boundary185 ok185

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q186 : List (ℕ × ℕ) := [(262144,18091792)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed186 : PLift (Checked 167772160 18065229 q186) := ⟨by decide +kernel⟩

theorem ok186 : Checked 167772160 18065229 q186 := sealed186.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary187 : Fc 24299 168034304 = 18091792 := boundary boundary186 ok186

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q187 : List (ℕ × ℕ) := [(262144,18118527)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed187 : PLift (Checked 168034304 18091792 q187) := ⟨by decide +kernel⟩

theorem ok187 : Checked 168034304 18091792 q187 := sealed187.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary188 : Fc 24299 168296448 = 18118527 := boundary boundary187 ok187

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q188 : List (ℕ × ℕ) := [(262144,18145171)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed188 : PLift (Checked 168296448 18118527 q188) := ⟨by decide +kernel⟩

theorem ok188 : Checked 168296448 18118527 q188 := sealed188.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary189 : Fc 24299 168558592 = 18145171 := boundary boundary188 ok188

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q189 : List (ℕ × ℕ) := [(262144,18171935)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed189 : PLift (Checked 168558592 18145171 q189) := ⟨by decide +kernel⟩

theorem ok189 : Checked 168558592 18145171 q189 := sealed189.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary190 : Fc 24299 168820736 = 18171935 := boundary boundary189 ok189

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q190 : List (ℕ × ℕ) := [(262144,18198524)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed190 : PLift (Checked 168820736 18171935 q190) := ⟨by decide +kernel⟩

theorem ok190 : Checked 168820736 18171935 q190 := sealed190.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary191 : Fc 24299 169082880 = 18198524 := boundary boundary190 ok190

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q191 : List (ℕ × ℕ) := [(262144,18225169)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed191 : PLift (Checked 169082880 18198524 q191) := ⟨by decide +kernel⟩

theorem ok191 : Checked 169082880 18198524 q191 := sealed191.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary192 : Fc 24299 169345024 = 18225169 := boundary boundary191 ok191

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q192 : List (ℕ × ℕ) := [(262144,18251992)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed192 : PLift (Checked 169345024 18225169 q192) := ⟨by decide +kernel⟩

theorem ok192 : Checked 169345024 18225169 q192 := sealed192.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary193 : Fc 24299 169607168 = 18251992 := boundary boundary192 ok192

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q193 : List (ℕ × ℕ) := [(262144,18278633)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed193 : PLift (Checked 169607168 18251992 q193) := ⟨by decide +kernel⟩

theorem ok193 : Checked 169607168 18251992 q193 := sealed193.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary194 : Fc 24299 169869312 = 18278633 := boundary boundary193 ok193

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q194 : List (ℕ × ℕ) := [(262144,18305400)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed194 : PLift (Checked 169869312 18278633 q194) := ⟨by decide +kernel⟩

theorem ok194 : Checked 169869312 18278633 q194 := sealed194.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary195 : Fc 24299 170131456 = 18305400 := boundary boundary194 ok194

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q195 : List (ℕ × ℕ) := [(262144,18332159)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed195 : PLift (Checked 170131456 18305400 q195) := ⟨by decide +kernel⟩

theorem ok195 : Checked 170131456 18305400 q195 := sealed195.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary196 : Fc 24299 170393600 = 18332159 := boundary boundary195 ok195

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q196 : List (ℕ × ℕ) := [(262144,18358781)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed196 : PLift (Checked 170393600 18332159 q196) := ⟨by decide +kernel⟩

theorem ok196 : Checked 170393600 18332159 q196 := sealed196.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary197 : Fc 24299 170655744 = 18358781 := boundary boundary196 ok196

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q197 : List (ℕ × ℕ) := [(262144,18385578)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed197 : PLift (Checked 170655744 18358781 q197) := ⟨by decide +kernel⟩

theorem ok197 : Checked 170655744 18358781 q197 := sealed197.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary198 : Fc 24299 170917888 = 18385578 := boundary boundary197 ok197

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q198 : List (ℕ × ℕ) := [(262144,18412272)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed198 : PLift (Checked 170917888 18385578 q198) := ⟨by decide +kernel⟩

theorem ok198 : Checked 170917888 18385578 q198 := sealed198.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary199 : Fc 24299 171180032 = 18412272 := boundary boundary198 ok198

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q199 : List (ℕ × ℕ) := [(72547,18419642),(262144,18438824)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed199 : PLift (Checked 171180032 18412272 q199) := ⟨by decide +kernel⟩

theorem ok199 : Checked 171180032 18412272 q199 := sealed199.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary200 : Fc 24299 171442176 = 18438824 := boundary boundary199 ok199

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q200 : List (ℕ × ℕ) := [(262144,18465508)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed200 : PLift (Checked 171442176 18438824 q200) := ⟨by decide +kernel⟩

theorem ok200 : Checked 171442176 18438824 q200 := sealed200.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary201 : Fc 24299 171704320 = 18465508 := boundary boundary200 ok200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q201 : List (ℕ × ℕ) := [(262144,18492283)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed201 : PLift (Checked 171704320 18465508 q201) := ⟨by decide +kernel⟩

theorem ok201 : Checked 171704320 18465508 q201 := sealed201.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary202 : Fc 24299 171966464 = 18492283 := boundary boundary201 ok201

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q202 : List (ℕ × ℕ) := [(262144,18519085)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed202 : PLift (Checked 171966464 18492283 q202) := ⟨by decide +kernel⟩

theorem ok202 : Checked 171966464 18492283 q202 := sealed202.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary203 : Fc 24299 172228608 = 18519085 := boundary boundary202 ok202

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q203 : List (ℕ × ℕ) := [(262144,18545676)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed203 : PLift (Checked 172228608 18519085 q203) := ⟨by decide +kernel⟩

theorem ok203 : Checked 172228608 18519085 q203 := sealed203.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary204 : Fc 24299 172490752 = 18545676 := boundary boundary203 ok203

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q204 : List (ℕ × ℕ) := [(262144,18572239)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed204 : PLift (Checked 172490752 18545676 q204) := ⟨by decide +kernel⟩

theorem ok204 : Checked 172490752 18545676 q204 := sealed204.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary205 : Fc 24299 172752896 = 18572239 := boundary boundary204 ok204

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q205 : List (ℕ × ℕ) := [(262144,18598986)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed205 : PLift (Checked 172752896 18572239 q205) := ⟨by decide +kernel⟩

theorem ok205 : Checked 172752896 18572239 q205 := sealed205.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary206 : Fc 24299 173015040 = 18598986 := boundary boundary205 ok205

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q206 : List (ℕ × ℕ) := [(262144,18625682)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed206 : PLift (Checked 173015040 18598986 q206) := ⟨by decide +kernel⟩

theorem ok206 : Checked 173015040 18598986 q206 := sealed206.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary207 : Fc 24299 173277184 = 18625682 := boundary boundary206 ok206

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q207 : List (ℕ × ℕ) := [(262144,18652289)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed207 : PLift (Checked 173277184 18625682 q207) := ⟨by decide +kernel⟩

theorem ok207 : Checked 173277184 18625682 q207 := sealed207.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary208 : Fc 24299 173539328 = 18652289 := boundary boundary207 ok207

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q208 : List (ℕ × ℕ) := [(262144,18678884)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed208 : PLift (Checked 173539328 18652289 q208) := ⟨by decide +kernel⟩

theorem ok208 : Checked 173539328 18652289 q208 := sealed208.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary209 : Fc 24299 173801472 = 18678884 := boundary boundary208 ok208

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q209 : List (ℕ × ℕ) := [(262144,18705448)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed209 : PLift (Checked 173801472 18678884 q209) := ⟨by decide +kernel⟩

theorem ok209 : Checked 173801472 18678884 q209 := sealed209.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary210 : Fc 24299 174063616 = 18705448 := boundary boundary209 ok209

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q210 : List (ℕ × ℕ) := [(262144,18732002)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed210 : PLift (Checked 174063616 18705448 q210) := ⟨by decide +kernel⟩

theorem ok210 : Checked 174063616 18705448 q210 := sealed210.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary211 : Fc 24299 174325760 = 18732002 := boundary boundary210 ok210

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q211 : List (ℕ × ℕ) := [(262144,18758719)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed211 : PLift (Checked 174325760 18732002 q211) := ⟨by decide +kernel⟩

theorem ok211 : Checked 174325760 18732002 q211 := sealed211.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary212 : Fc 24299 174587904 = 18758719 := boundary boundary211 ok211

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q212 : List (ℕ × ℕ) := [(262144,18785478)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed212 : PLift (Checked 174587904 18758719 q212) := ⟨by decide +kernel⟩

theorem ok212 : Checked 174587904 18758719 q212 := sealed212.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary213 : Fc 24299 174850048 = 18785478 := boundary boundary212 ok212

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q213 : List (ℕ × ℕ) := [(262144,18812233)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed213 : PLift (Checked 174850048 18785478 q213) := ⟨by decide +kernel⟩

theorem ok213 : Checked 174850048 18785478 q213 := sealed213.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary214 : Fc 24299 175112192 = 18812233 := boundary boundary213 ok213

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q214 : List (ℕ × ℕ) := [(262144,18838813)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed214 : PLift (Checked 175112192 18812233 q214) := ⟨by decide +kernel⟩

theorem ok214 : Checked 175112192 18812233 q214 := sealed214.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary215 : Fc 24299 175374336 = 18838813 := boundary boundary214 ok214

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q215 : List (ℕ × ℕ) := [(262144,18865519)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed215 : PLift (Checked 175374336 18838813 q215) := ⟨by decide +kernel⟩

theorem ok215 : Checked 175374336 18838813 q215 := sealed215.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary216 : Fc 24299 175636480 = 18865519 := boundary boundary215 ok215

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q216 : List (ℕ × ℕ) := [(262144,18892045)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed216 : PLift (Checked 175636480 18865519 q216) := ⟨by decide +kernel⟩

theorem ok216 : Checked 175636480 18865519 q216 := sealed216.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary217 : Fc 24299 175898624 = 18892045 := boundary boundary216 ok216

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q217 : List (ℕ × ℕ) := [(262144,18918608)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed217 : PLift (Checked 175898624 18892045 q217) := ⟨by decide +kernel⟩

theorem ok217 : Checked 175898624 18892045 q217 := sealed217.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary218 : Fc 24299 176160768 = 18918608 := boundary boundary217 ok217

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q218 : List (ℕ × ℕ) := [(262144,18945365)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed218 : PLift (Checked 176160768 18918608 q218) := ⟨by decide +kernel⟩

theorem ok218 : Checked 176160768 18918608 q218 := sealed218.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary219 : Fc 24299 176422912 = 18945365 := boundary boundary218 ok218

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q219 : List (ℕ × ℕ) := [(262144,18971999)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed219 : PLift (Checked 176422912 18945365 q219) := ⟨by decide +kernel⟩

theorem ok219 : Checked 176422912 18945365 q219 := sealed219.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary220 : Fc 24299 176685056 = 18971999 := boundary boundary219 ok219

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q220 : List (ℕ × ℕ) := [(262144,18998630)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed220 : PLift (Checked 176685056 18971999 q220) := ⟨by decide +kernel⟩

theorem ok220 : Checked 176685056 18971999 q220 := sealed220.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary221 : Fc 24299 176947200 = 18998630 := boundary boundary220 ok220

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q221 : List (ℕ × ℕ) := [(191370,19018123),(262144,19025325)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed221 : PLift (Checked 176947200 18998630 q221) := ⟨by decide +kernel⟩

theorem ok221 : Checked 176947200 18998630 q221 := sealed221.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary222 : Fc 24299 177209344 = 19025325 := boundary boundary221 ok221

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q222 : List (ℕ × ℕ) := [(262144,19051906)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed222 : PLift (Checked 177209344 19025325 q222) := ⟨by decide +kernel⟩

theorem ok222 : Checked 177209344 19025325 q222 := sealed222.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary223 : Fc 24299 177471488 = 19051906 := boundary boundary222 ok222

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q223 : List (ℕ × ℕ) := [(262144,19078586)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed223 : PLift (Checked 177471488 19051906 q223) := ⟨by decide +kernel⟩

theorem ok223 : Checked 177471488 19051906 q223 := sealed223.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary224 : Fc 24299 177733632 = 19078586 := boundary boundary223 ok223

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q224 : List (ℕ × ℕ) := [(262144,19105180)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed224 : PLift (Checked 177733632 19078586 q224) := ⟨by decide +kernel⟩

theorem ok224 : Checked 177733632 19078586 q224 := sealed224.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary225 : Fc 24299 177995776 = 19105180 := boundary boundary224 ok224

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q225 : List (ℕ × ℕ) := [(262144,19131813)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed225 : PLift (Checked 177995776 19105180 q225) := ⟨by decide +kernel⟩

theorem ok225 : Checked 177995776 19105180 q225 := sealed225.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary226 : Fc 24299 178257920 = 19131813 := boundary boundary225 ok225

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q226 : List (ℕ × ℕ) := [(262144,19158382)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed226 : PLift (Checked 178257920 19131813 q226) := ⟨by decide +kernel⟩

theorem ok226 : Checked 178257920 19131813 q226 := sealed226.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary227 : Fc 24299 178520064 = 19158382 := boundary boundary226 ok226

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q227 : List (ℕ × ℕ) := [(262144,19185006)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed227 : PLift (Checked 178520064 19158382 q227) := ⟨by decide +kernel⟩

theorem ok227 : Checked 178520064 19158382 q227 := sealed227.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary228 : Fc 24299 178782208 = 19185006 := boundary boundary227 ok227

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q228 : List (ℕ × ℕ) := [(262144,19211650)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed228 : PLift (Checked 178782208 19185006 q228) := ⟨by decide +kernel⟩

theorem ok228 : Checked 178782208 19185006 q228 := sealed228.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary229 : Fc 24299 179044352 = 19211650 := boundary boundary228 ok228

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q229 : List (ℕ × ℕ) := [(262144,19238188)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed229 : PLift (Checked 179044352 19211650 q229) := ⟨by decide +kernel⟩

theorem ok229 : Checked 179044352 19211650 q229 := sealed229.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary230 : Fc 24299 179306496 = 19238188 := boundary boundary229 ok229

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q230 : List (ℕ × ℕ) := [(262144,19264916)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed230 : PLift (Checked 179306496 19238188 q230) := ⟨by decide +kernel⟩

theorem ok230 : Checked 179306496 19238188 q230 := sealed230.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary231 : Fc 24299 179568640 = 19264916 := boundary boundary230 ok230

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q231 : List (ℕ × ℕ) := [(262144,19291424)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed231 : PLift (Checked 179568640 19264916 q231) := ⟨by decide +kernel⟩

theorem ok231 : Checked 179568640 19264916 q231 := sealed231.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary232 : Fc 24299 179830784 = 19291424 := boundary boundary231 ok231

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q232 : List (ℕ × ℕ) := [(262144,19317848)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed232 : PLift (Checked 179830784 19291424 q232) := ⟨by decide +kernel⟩

theorem ok232 : Checked 179830784 19291424 q232 := sealed232.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary233 : Fc 24299 180092928 = 19317848 := boundary boundary232 ok232

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q233 : List (ℕ × ℕ) := [(262144,19344376)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed233 : PLift (Checked 180092928 19317848 q233) := ⟨by decide +kernel⟩

theorem ok233 : Checked 180092928 19317848 q233 := sealed233.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary234 : Fc 24299 180355072 = 19344376 := boundary boundary233 ok233

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q234 : List (ℕ × ℕ) := [(262144,19371041)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed234 : PLift (Checked 180355072 19344376 q234) := ⟨by decide +kernel⟩

theorem ok234 : Checked 180355072 19344376 q234 := sealed234.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary235 : Fc 24299 180617216 = 19371041 := boundary boundary234 ok234

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q235 : List (ℕ × ℕ) := [(262144,19397742)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed235 : PLift (Checked 180617216 19371041 q235) := ⟨by decide +kernel⟩

theorem ok235 : Checked 180617216 19371041 q235 := sealed235.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary236 : Fc 24299 180879360 = 19397742 := boundary boundary235 ok235

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q236 : List (ℕ × ℕ) := [(262144,19424327)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed236 : PLift (Checked 180879360 19397742 q236) := ⟨by decide +kernel⟩

theorem ok236 : Checked 180879360 19397742 q236 := sealed236.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary237 : Fc 24299 181141504 = 19424327 := boundary boundary236 ok236

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q237 : List (ℕ × ℕ) := [(262144,19450835)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed237 : PLift (Checked 181141504 19424327 q237) := ⟨by decide +kernel⟩

theorem ok237 : Checked 181141504 19424327 q237 := sealed237.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary238 : Fc 24299 181403648 = 19450835 := boundary boundary237 ok237

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q238 : List (ℕ × ℕ) := [(262144,19477611)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed238 : PLift (Checked 181403648 19450835 q238) := ⟨by decide +kernel⟩

theorem ok238 : Checked 181403648 19450835 q238 := sealed238.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary239 : Fc 24299 181665792 = 19477611 := boundary boundary238 ok238

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q239 : List (ℕ × ℕ) := [(262144,19504184)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed239 : PLift (Checked 181665792 19477611 q239) := ⟨by decide +kernel⟩

theorem ok239 : Checked 181665792 19477611 q239 := sealed239.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary240 : Fc 24299 181927936 = 19504184 := boundary boundary239 ok239

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q240 : List (ℕ × ℕ) := [(262144,19530750)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed240 : PLift (Checked 181927936 19504184 q240) := ⟨by decide +kernel⟩

theorem ok240 : Checked 181927936 19504184 q240 := sealed240.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary241 : Fc 24299 182190080 = 19530750 := boundary boundary240 ok240

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q241 : List (ℕ × ℕ) := [(262144,19557222)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed241 : PLift (Checked 182190080 19530750 q241) := ⟨by decide +kernel⟩

theorem ok241 : Checked 182190080 19530750 q241 := sealed241.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary242 : Fc 24299 182452224 = 19557222 := boundary boundary241 ok241

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q242 : List (ℕ × ℕ) := [(262144,19583953)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed242 : PLift (Checked 182452224 19557222 q242) := ⟨by decide +kernel⟩

theorem ok242 : Checked 182452224 19557222 q242 := sealed242.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary243 : Fc 24299 182714368 = 19583953 := boundary boundary242 ok242

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q243 : List (ℕ × ℕ) := [(109772,19595149),(262144,19610510)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed243 : PLift (Checked 182714368 19583953 q243) := ⟨by decide +kernel⟩

theorem ok243 : Checked 182714368 19583953 q243 := sealed243.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary244 : Fc 24299 182976512 = 19610510 := boundary boundary243 ok243

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q244 : List (ℕ × ℕ) := [(262144,19637224)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed244 : PLift (Checked 182976512 19610510 q244) := ⟨by decide +kernel⟩

theorem ok244 : Checked 182976512 19610510 q244 := sealed244.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary245 : Fc 24299 183238656 = 19637224 := boundary boundary244 ok244

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q245 : List (ℕ × ℕ) := [(262144,19663820)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed245 : PLift (Checked 183238656 19637224 q245) := ⟨by decide +kernel⟩

theorem ok245 : Checked 183238656 19637224 q245 := sealed245.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary246 : Fc 24299 183500800 = 19663820 := boundary boundary245 ok245

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q246 : List (ℕ × ℕ) := [(262144,19690429)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed246 : PLift (Checked 183500800 19663820 q246) := ⟨by decide +kernel⟩

theorem ok246 : Checked 183500800 19663820 q246 := sealed246.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary247 : Fc 24299 183762944 = 19690429 := boundary boundary246 ok246

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q247 : List (ℕ × ℕ) := [(262144,19717026)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed247 : PLift (Checked 183762944 19690429 q247) := ⟨by decide +kernel⟩

theorem ok247 : Checked 183762944 19690429 q247 := sealed247.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary248 : Fc 24299 184025088 = 19717026 := boundary boundary247 ok247

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q248 : List (ℕ × ℕ) := [(262144,19743496)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed248 : PLift (Checked 184025088 19717026 q248) := ⟨by decide +kernel⟩

theorem ok248 : Checked 184025088 19717026 q248 := sealed248.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary249 : Fc 24299 184287232 = 19743496 := boundary boundary248 ok248

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q249 : List (ℕ × ℕ) := [(262144,19770047)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed249 : PLift (Checked 184287232 19743496 q249) := ⟨by decide +kernel⟩

theorem ok249 : Checked 184287232 19743496 q249 := sealed249.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary250 : Fc 24299 184549376 = 19770047 := boundary boundary249 ok249

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q250 : List (ℕ × ℕ) := [(262144,19796553)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed250 : PLift (Checked 184549376 19770047 q250) := ⟨by decide +kernel⟩

theorem ok250 : Checked 184549376 19770047 q250 := sealed250.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary251 : Fc 24299 184811520 = 19796553 := boundary boundary250 ok250

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q251 : List (ℕ × ℕ) := [(262144,19823119)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed251 : PLift (Checked 184811520 19796553 q251) := ⟨by decide +kernel⟩

theorem ok251 : Checked 184811520 19796553 q251 := sealed251.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary252 : Fc 24299 185073664 = 19823119 := boundary boundary251 ok251

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q252 : List (ℕ × ℕ) := [(262144,19849665)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed252 : PLift (Checked 185073664 19823119 q252) := ⟨by decide +kernel⟩

theorem ok252 : Checked 185073664 19823119 q252 := sealed252.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary253 : Fc 24299 185335808 = 19849665 := boundary boundary252 ok252

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q253 : List (ℕ × ℕ) := [(262144,19876138)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed253 : PLift (Checked 185335808 19849665 q253) := ⟨by decide +kernel⟩

theorem ok253 : Checked 185335808 19849665 q253 := sealed253.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary254 : Fc 24299 185597952 = 19876138 := boundary boundary253 ok253

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q254 : List (ℕ × ℕ) := [(262144,19902633)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed254 : PLift (Checked 185597952 19876138 q254) := ⟨by decide +kernel⟩

theorem ok254 : Checked 185597952 19876138 q254 := sealed254.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary255 : Fc 24299 185860096 = 19902633 := boundary boundary254 ok254

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q255 : List (ℕ × ℕ) := [(262144,19929314)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed255 : PLift (Checked 185860096 19902633 q255) := ⟨by decide +kernel⟩

theorem ok255 : Checked 185860096 19902633 q255 := sealed255.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary256 : Fc 24299 186122240 = 19929314 := boundary boundary255 ok255

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q256 : List (ℕ × ℕ) := [(262144,19955787)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed256 : PLift (Checked 186122240 19929314 q256) := ⟨by decide +kernel⟩

theorem ok256 : Checked 186122240 19929314 q256 := sealed256.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary257 : Fc 24299 186384384 = 19955787 := boundary boundary256 ok256

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q257 : List (ℕ × ℕ) := [(262144,19982301)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed257 : PLift (Checked 186384384 19955787 q257) := ⟨by decide +kernel⟩

theorem ok257 : Checked 186384384 19955787 q257 := sealed257.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary258 : Fc 24299 186646528 = 19982301 := boundary boundary257 ok257

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q258 : List (ℕ × ℕ) := [(262144,20008984)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed258 : PLift (Checked 186646528 19982301 q258) := ⟨by decide +kernel⟩

theorem ok258 : Checked 186646528 19982301 q258 := sealed258.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary259 : Fc 24299 186908672 = 20008984 := boundary boundary258 ok258

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q259 : List (ℕ × ℕ) := [(262144,20035491)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed259 : PLift (Checked 186908672 20008984 q259) := ⟨by decide +kernel⟩

theorem ok259 : Checked 186908672 20008984 q259 := sealed259.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary260 : Fc 24299 187170816 = 20035491 := boundary boundary259 ok259

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q260 : List (ℕ × ℕ) := [(262144,20062206)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed260 : PLift (Checked 187170816 20035491 q260) := ⟨by decide +kernel⟩

theorem ok260 : Checked 187170816 20035491 q260 := sealed260.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary261 : Fc 24299 187432960 = 20062206 := boundary boundary260 ok260

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q261 : List (ℕ × ℕ) := [(262144,20088877)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed261 : PLift (Checked 187432960 20062206 q261) := ⟨by decide +kernel⟩

theorem ok261 : Checked 187432960 20062206 q261 := sealed261.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary262 : Fc 24299 187695104 = 20088877 := boundary boundary261 ok261

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q262 : List (ℕ × ℕ) := [(262144,20115456)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed262 : PLift (Checked 187695104 20088877 q262) := ⟨by decide +kernel⟩

theorem ok262 : Checked 187695104 20088877 q262 := sealed262.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary263 : Fc 24299 187957248 = 20115456 := boundary boundary262 ok262

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q263 : List (ℕ × ℕ) := [(262144,20142008)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed263 : PLift (Checked 187957248 20115456 q263) := ⟨by decide +kernel⟩

theorem ok263 : Checked 187957248 20115456 q263 := sealed263.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary264 : Fc 24299 188219392 = 20142008 := boundary boundary263 ok263

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q264 : List (ℕ × ℕ) := [(86495,20150826),(262144,20168673)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed264 : PLift (Checked 188219392 20142008 q264) := ⟨by decide +kernel⟩

theorem ok264 : Checked 188219392 20142008 q264 := sealed264.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary265 : Fc 24299 188481536 = 20168673 := boundary boundary264 ok264

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q265 : List (ℕ × ℕ) := [(262144,20195204)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed265 : PLift (Checked 188481536 20168673 q265) := ⟨by decide +kernel⟩

theorem ok265 : Checked 188481536 20168673 q265 := sealed265.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary266 : Fc 24299 188743680 = 20195204 := boundary boundary265 ok265

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q266 : List (ℕ × ℕ) := [(262144,20221912)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed266 : PLift (Checked 188743680 20195204 q266) := ⟨by decide +kernel⟩

theorem ok266 : Checked 188743680 20195204 q266 := sealed266.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary267 : Fc 24299 189005824 = 20221912 := boundary boundary266 ok266

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q267 : List (ℕ × ℕ) := [(262144,20248588)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed267 : PLift (Checked 189005824 20221912 q267) := ⟨by decide +kernel⟩

theorem ok267 : Checked 189005824 20221912 q267 := sealed267.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary268 : Fc 24299 189267968 = 20248588 := boundary boundary267 ok267

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q268 : List (ℕ × ℕ) := [(262144,20275092)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed268 : PLift (Checked 189267968 20248588 q268) := ⟨by decide +kernel⟩

theorem ok268 : Checked 189267968 20248588 q268 := sealed268.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary269 : Fc 24299 189530112 = 20275092 := boundary boundary268 ok268

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q269 : List (ℕ × ℕ) := [(262144,20301616)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed269 : PLift (Checked 189530112 20275092 q269) := ⟨by decide +kernel⟩

theorem ok269 : Checked 189530112 20275092 q269 := sealed269.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary270 : Fc 24299 189792256 = 20301616 := boundary boundary269 ok269

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q270 : List (ℕ × ℕ) := [(262144,20328207)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed270 : PLift (Checked 189792256 20301616 q270) := ⟨by decide +kernel⟩

theorem ok270 : Checked 189792256 20301616 q270 := sealed270.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary271 : Fc 24299 190054400 = 20328207 := boundary boundary270 ok270

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q271 : List (ℕ × ℕ) := [(262144,20354865)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed271 : PLift (Checked 190054400 20328207 q271) := ⟨by decide +kernel⟩

theorem ok271 : Checked 190054400 20328207 q271 := sealed271.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary272 : Fc 24299 190316544 = 20354865 := boundary boundary271 ok271

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q272 : List (ℕ × ℕ) := [(262144,20381432)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed272 : PLift (Checked 190316544 20354865 q272) := ⟨by decide +kernel⟩

theorem ok272 : Checked 190316544 20354865 q272 := sealed272.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary273 : Fc 24299 190578688 = 20381432 := boundary boundary272 ok272

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q273 : List (ℕ × ℕ) := [(262144,20407978)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed273 : PLift (Checked 190578688 20381432 q273) := ⟨by decide +kernel⟩

theorem ok273 : Checked 190578688 20381432 q273 := sealed273.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary274 : Fc 24299 190840832 = 20407978 := boundary boundary273 ok273

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q274 : List (ℕ × ℕ) := [(262144,20434415)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed274 : PLift (Checked 190840832 20407978 q274) := ⟨by decide +kernel⟩

theorem ok274 : Checked 190840832 20407978 q274 := sealed274.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary275 : Fc 24299 191102976 = 20434415 := boundary boundary274 ok274

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q275 : List (ℕ × ℕ) := [(262144,20461021)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed275 : PLift (Checked 191102976 20434415 q275) := ⟨by decide +kernel⟩

theorem ok275 : Checked 191102976 20434415 q275 := sealed275.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary276 : Fc 24299 191365120 = 20461021 := boundary boundary275 ok275

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q276 : List (ℕ × ℕ) := [(262144,20487570)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed276 : PLift (Checked 191365120 20461021 q276) := ⟨by decide +kernel⟩

theorem ok276 : Checked 191365120 20461021 q276 := sealed276.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary277 : Fc 24299 191627264 = 20487570 := boundary boundary276 ok276

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q277 : List (ℕ × ℕ) := [(262144,20514070)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed277 : PLift (Checked 191627264 20487570 q277) := ⟨by decide +kernel⟩

theorem ok277 : Checked 191627264 20487570 q277 := sealed277.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary278 : Fc 24299 191889408 = 20514070 := boundary boundary277 ok277

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q278 : List (ℕ × ℕ) := [(262144,20540582)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed278 : PLift (Checked 191889408 20514070 q278) := ⟨by decide +kernel⟩

theorem ok278 : Checked 191889408 20514070 q278 := sealed278.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary279 : Fc 24299 192151552 = 20540582 := boundary boundary278 ok278

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q279 : List (ℕ × ℕ) := [(262144,20567029)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed279 : PLift (Checked 192151552 20540582 q279) := ⟨by decide +kernel⟩

theorem ok279 : Checked 192151552 20540582 q279 := sealed279.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary280 : Fc 24299 192413696 = 20567029 := boundary boundary279 ok279

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q280 : List (ℕ × ℕ) := [(262144,20593526)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed280 : PLift (Checked 192413696 20567029 q280) := ⟨by decide +kernel⟩

theorem ok280 : Checked 192413696 20567029 q280 := sealed280.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary281 : Fc 24299 192675840 = 20593526 := boundary boundary280 ok280

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q281 : List (ℕ × ℕ) := [(262144,20619987)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed281 : PLift (Checked 192675840 20593526 q281) := ⟨by decide +kernel⟩

theorem ok281 : Checked 192675840 20593526 q281 := sealed281.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary282 : Fc 24299 192937984 = 20619987 := boundary boundary281 ok281

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q282 : List (ℕ × ℕ) := [(262144,20646421)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed282 : PLift (Checked 192937984 20619987 q282) := ⟨by decide +kernel⟩

theorem ok282 : Checked 192937984 20619987 q282 := sealed282.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary283 : Fc 24299 193200128 = 20646421 := boundary boundary282 ok282

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q283 : List (ℕ × ℕ) := [(262144,20672956)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed283 : PLift (Checked 193200128 20646421 q283) := ⟨by decide +kernel⟩

theorem ok283 : Checked 193200128 20646421 q283 := sealed283.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary284 : Fc 24299 193462272 = 20672956 := boundary boundary283 ok283

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q284 : List (ℕ × ℕ) := [(122546,20685390),(262144,20699560)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed284 : PLift (Checked 193462272 20672956 q284) := ⟨by decide +kernel⟩

theorem ok284 : Checked 193462272 20672956 q284 := sealed284.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary285 : Fc 24299 193724416 = 20699560 := boundary boundary284 ok284

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q285 : List (ℕ × ℕ) := [(262144,20726104)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed285 : PLift (Checked 193724416 20699560 q285) := ⟨by decide +kernel⟩

theorem ok285 : Checked 193724416 20699560 q285 := sealed285.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary286 : Fc 24299 193986560 = 20726104 := boundary boundary285 ok285

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q286 : List (ℕ × ℕ) := [(262144,20752621)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed286 : PLift (Checked 193986560 20726104 q286) := ⟨by decide +kernel⟩

theorem ok286 : Checked 193986560 20726104 q286 := sealed286.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary287 : Fc 24299 194248704 = 20752621 := boundary boundary286 ok286

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q287 : List (ℕ × ℕ) := [(262144,20779048)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed287 : PLift (Checked 194248704 20752621 q287) := ⟨by decide +kernel⟩

theorem ok287 : Checked 194248704 20752621 q287 := sealed287.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary288 : Fc 24299 194510848 = 20779048 := boundary boundary287 ok287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q288 : List (ℕ × ℕ) := [(262144,20805608)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed288 : PLift (Checked 194510848 20779048 q288) := ⟨by decide +kernel⟩

theorem ok288 : Checked 194510848 20779048 q288 := sealed288.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary289 : Fc 24299 194772992 = 20805608 := boundary boundary288 ok288

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q289 : List (ℕ × ℕ) := [(262144,20832014)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed289 : PLift (Checked 194772992 20805608 q289) := ⟨by decide +kernel⟩

theorem ok289 : Checked 194772992 20805608 q289 := sealed289.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary290 : Fc 24299 195035136 = 20832014 := boundary boundary289 ok289

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q290 : List (ℕ × ℕ) := [(262144,20858397)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed290 : PLift (Checked 195035136 20832014 q290) := ⟨by decide +kernel⟩

theorem ok290 : Checked 195035136 20832014 q290 := sealed290.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary291 : Fc 24299 195297280 = 20858397 := boundary boundary290 ok290

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q291 : List (ℕ × ℕ) := [(262144,20884907)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed291 : PLift (Checked 195297280 20858397 q291) := ⟨by decide +kernel⟩

theorem ok291 : Checked 195297280 20858397 q291 := sealed291.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary292 : Fc 24299 195559424 = 20884907 := boundary boundary291 ok291

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q292 : List (ℕ × ℕ) := [(262144,20911423)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed292 : PLift (Checked 195559424 20884907 q292) := ⟨by decide +kernel⟩

theorem ok292 : Checked 195559424 20884907 q292 := sealed292.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary293 : Fc 24299 195821568 = 20911423 := boundary boundary292 ok292

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q293 : List (ℕ × ℕ) := [(262144,20938029)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed293 : PLift (Checked 195821568 20911423 q293) := ⟨by decide +kernel⟩

theorem ok293 : Checked 195821568 20911423 q293 := sealed293.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary294 : Fc 24299 196083712 = 20938029 := boundary boundary293 ok293

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q294 : List (ℕ × ℕ) := [(262144,20964606)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed294 : PLift (Checked 196083712 20938029 q294) := ⟨by decide +kernel⟩

theorem ok294 : Checked 196083712 20938029 q294 := sealed294.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary295 : Fc 24299 196345856 = 20964606 := boundary boundary294 ok294

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q295 : List (ℕ × ℕ) := [(262144,20990918)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed295 : PLift (Checked 196345856 20964606 q295) := ⟨by decide +kernel⟩

theorem ok295 : Checked 196345856 20964606 q295 := sealed295.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary296 : Fc 24299 196608000 = 20990918 := boundary boundary295 ok295

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q296 : List (ℕ × ℕ) := [(262144,21017369)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed296 : PLift (Checked 196608000 20990918 q296) := ⟨by decide +kernel⟩

theorem ok296 : Checked 196608000 20990918 q296 := sealed296.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary297 : Fc 24299 196870144 = 21017369 := boundary boundary296 ok296

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q297 : List (ℕ × ℕ) := [(262144,21043955)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed297 : PLift (Checked 196870144 21017369 q297) := ⟨by decide +kernel⟩

theorem ok297 : Checked 196870144 21017369 q297 := sealed297.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary298 : Fc 24299 197132288 = 21043955 := boundary boundary297 ok297

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q298 : List (ℕ × ℕ) := [(262144,21070317)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed298 : PLift (Checked 197132288 21043955 q298) := ⟨by decide +kernel⟩

theorem ok298 : Checked 197132288 21043955 q298 := sealed298.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary299 : Fc 24299 197394432 = 21070317 := boundary boundary298 ok298

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q299 : List (ℕ × ℕ) := [(262144,21097029)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed299 : PLift (Checked 197394432 21070317 q299) := ⟨by decide +kernel⟩

theorem ok299 : Checked 197394432 21070317 q299 := sealed299.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary300 : Fc 24299 197656576 = 21097029 := boundary boundary299 ok299

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q300 : List (ℕ × ℕ) := [(262144,21123399)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed300 : PLift (Checked 197656576 21097029 q300) := ⟨by decide +kernel⟩

theorem ok300 : Checked 197656576 21097029 q300 := sealed300.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary301 : Fc 24299 197918720 = 21123399 := boundary boundary300 ok300

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q301 : List (ℕ × ℕ) := [(262144,21149704)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed301 : PLift (Checked 197918720 21123399 q301) := ⟨by decide +kernel⟩

theorem ok301 : Checked 197918720 21123399 q301 := sealed301.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary302 : Fc 24299 198180864 = 21149704 := boundary boundary301 ok301

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q302 : List (ℕ × ℕ) := [(262144,21176196)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed302 : PLift (Checked 198180864 21149704 q302) := ⟨by decide +kernel⟩

theorem ok302 : Checked 198180864 21149704 q302 := sealed302.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary303 : Fc 24299 198443008 = 21176196 := boundary boundary302 ok302

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q303 : List (ℕ × ℕ) := [(220168,21198448),(262144,21202685)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed303 : PLift (Checked 198443008 21176196 q303) := ⟨by decide +kernel⟩

theorem ok303 : Checked 198443008 21176196 q303 := sealed303.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary304 : Fc 24299 198705152 = 21202685 := boundary boundary303 ok303

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q304 : List (ℕ × ℕ) := [(262144,21229275)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed304 : PLift (Checked 198705152 21202685 q304) := ⟨by decide +kernel⟩

theorem ok304 : Checked 198705152 21202685 q304 := sealed304.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary305 : Fc 24299 198967296 = 21229275 := boundary boundary304 ok304

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q305 : List (ℕ × ℕ) := [(262144,21255759)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed305 : PLift (Checked 198967296 21229275 q305) := ⟨by decide +kernel⟩

theorem ok305 : Checked 198967296 21229275 q305 := sealed305.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary306 : Fc 24299 199229440 = 21255759 := boundary boundary305 ok305

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q306 : List (ℕ × ℕ) := [(262144,21282092)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed306 : PLift (Checked 199229440 21255759 q306) := ⟨by decide +kernel⟩

theorem ok306 : Checked 199229440 21255759 q306 := sealed306.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary307 : Fc 24299 199491584 = 21282092 := boundary boundary306 ok306

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q307 : List (ℕ × ℕ) := [(262144,21308551)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed307 : PLift (Checked 199491584 21282092 q307) := ⟨by decide +kernel⟩

theorem ok307 : Checked 199491584 21282092 q307 := sealed307.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary308 : Fc 24299 199753728 = 21308551 := boundary boundary307 ok307

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q308 : List (ℕ × ℕ) := [(262144,21335228)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed308 : PLift (Checked 199753728 21308551 q308) := ⟨by decide +kernel⟩

theorem ok308 : Checked 199753728 21308551 q308 := sealed308.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary309 : Fc 24299 200015872 = 21335228 := boundary boundary308 ok308

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q309 : List (ℕ × ℕ) := [(262144,21361600)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed309 : PLift (Checked 200015872 21335228 q309) := ⟨by decide +kernel⟩

theorem ok309 : Checked 200015872 21335228 q309 := sealed309.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary310 : Fc 24299 200278016 = 21361600 := boundary boundary309 ok309

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q310 : List (ℕ × ℕ) := [(262144,21388050)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed310 : PLift (Checked 200278016 21361600 q310) := ⟨by decide +kernel⟩

theorem ok310 : Checked 200278016 21361600 q310 := sealed310.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary311 : Fc 24299 200540160 = 21388050 := boundary boundary310 ok310

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q311 : List (ℕ × ℕ) := [(262144,21414453)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed311 : PLift (Checked 200540160 21388050 q311) := ⟨by decide +kernel⟩

theorem ok311 : Checked 200540160 21388050 q311 := sealed311.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary312 : Fc 24299 200802304 = 21414453 := boundary boundary311 ok311

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q312 : List (ℕ × ℕ) := [(262144,21441017)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed312 : PLift (Checked 200802304 21414453 q312) := ⟨by decide +kernel⟩

theorem ok312 : Checked 200802304 21414453 q312 := sealed312.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary313 : Fc 24299 201064448 = 21441017 := boundary boundary312 ok312

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q313 : List (ℕ × ℕ) := [(262144,21467426)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed313 : PLift (Checked 201064448 21441017 q313) := ⟨by decide +kernel⟩

theorem ok313 : Checked 201064448 21441017 q313 := sealed313.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary314 : Fc 24299 201326592 = 21467426 := boundary boundary313 ok313

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q314 : List (ℕ × ℕ) := [(262144,21493896)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed314 : PLift (Checked 201326592 21467426 q314) := ⟨by decide +kernel⟩

theorem ok314 : Checked 201326592 21467426 q314 := sealed314.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary315 : Fc 24299 201588736 = 21493896 := boundary boundary314 ok314

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q315 : List (ℕ × ℕ) := [(262144,21520424)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed315 : PLift (Checked 201588736 21493896 q315) := ⟨by decide +kernel⟩

theorem ok315 : Checked 201588736 21493896 q315 := sealed315.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary316 : Fc 24299 201850880 = 21520424 := boundary boundary315 ok315

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q316 : List (ℕ × ℕ) := [(262144,21546883)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed316 : PLift (Checked 201850880 21520424 q316) := ⟨by decide +kernel⟩

theorem ok316 : Checked 201850880 21520424 q316 := sealed316.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary317 : Fc 24299 202113024 = 21546883 := boundary boundary316 ok316

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q317 : List (ℕ × ℕ) := [(262144,21573273)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed317 : PLift (Checked 202113024 21546883 q317) := ⟨by decide +kernel⟩

theorem ok317 : Checked 202113024 21546883 q317 := sealed317.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary318 : Fc 24299 202375168 = 21573273 := boundary boundary317 ok317

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q318 : List (ℕ × ℕ) := [(262144,21599774)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed318 : PLift (Checked 202375168 21573273 q318) := ⟨by decide +kernel⟩

theorem ok318 : Checked 202375168 21573273 q318 := sealed318.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary319 : Fc 24299 202637312 = 21599774 := boundary boundary318 ok318

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q319 : List (ℕ × ℕ) := [(262144,21626217)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed319 : PLift (Checked 202637312 21599774 q319) := ⟨by decide +kernel⟩

theorem ok319 : Checked 202637312 21599774 q319 := sealed319.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary320 : Fc 24299 202899456 = 21626217 := boundary boundary319 ok319

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q320 : List (ℕ × ℕ) := [(262144,21652823)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed320 : PLift (Checked 202899456 21626217 q320) := ⟨by decide +kernel⟩

theorem ok320 : Checked 202899456 21626217 q320 := sealed320.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary321 : Fc 24299 203161600 = 21652823 := boundary boundary320 ok320

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q321 : List (ℕ × ℕ) := [(262144,21679098)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed321 : PLift (Checked 203161600 21652823 q321) := ⟨by decide +kernel⟩

theorem ok321 : Checked 203161600 21652823 q321 := sealed321.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary322 : Fc 24299 203423744 = 21679098 := boundary boundary321 ok321

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q322 : List (ℕ × ℕ) := [(113483,21690651),(262144,21705628)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed322 : PLift (Checked 203423744 21679098 q322) := ⟨by decide +kernel⟩

theorem ok322 : Checked 203423744 21679098 q322 := sealed322.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary323 : Fc 24299 203685888 = 21705628 := boundary boundary322 ok322

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q323 : List (ℕ × ℕ) := [(262144,21732019)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed323 : PLift (Checked 203685888 21705628 q323) := ⟨by decide +kernel⟩

theorem ok323 : Checked 203685888 21705628 q323 := sealed323.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary324 : Fc 24299 203948032 = 21732019 := boundary boundary323 ok323

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q324 : List (ℕ × ℕ) := [(262144,21758413)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed324 : PLift (Checked 203948032 21732019 q324) := ⟨by decide +kernel⟩

theorem ok324 : Checked 203948032 21732019 q324 := sealed324.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary325 : Fc 24299 204210176 = 21758413 := boundary boundary324 ok324

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q325 : List (ℕ × ℕ) := [(262144,21784865)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed325 : PLift (Checked 204210176 21758413 q325) := ⟨by decide +kernel⟩

theorem ok325 : Checked 204210176 21758413 q325 := sealed325.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary326 : Fc 24299 204472320 = 21784865 := boundary boundary325 ok325

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q326 : List (ℕ × ℕ) := [(262144,21811162)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed326 : PLift (Checked 204472320 21784865 q326) := ⟨by decide +kernel⟩

theorem ok326 : Checked 204472320 21784865 q326 := sealed326.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary327 : Fc 24299 204734464 = 21811162 := boundary boundary326 ok326

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q327 : List (ℕ × ℕ) := [(262144,21837682)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed327 : PLift (Checked 204734464 21811162 q327) := ⟨by decide +kernel⟩

theorem ok327 : Checked 204734464 21811162 q327 := sealed327.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary328 : Fc 24299 204996608 = 21837682 := boundary boundary327 ok327

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q328 : List (ℕ × ℕ) := [(262144,21864088)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed328 : PLift (Checked 204996608 21837682 q328) := ⟨by decide +kernel⟩

theorem ok328 : Checked 204996608 21837682 q328 := sealed328.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary329 : Fc 24299 205258752 = 21864088 := boundary boundary328 ok328

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q329 : List (ℕ × ℕ) := [(262144,21890594)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed329 : PLift (Checked 205258752 21864088 q329) := ⟨by decide +kernel⟩

theorem ok329 : Checked 205258752 21864088 q329 := sealed329.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary330 : Fc 24299 205520896 = 21890594 := boundary boundary329 ok329

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q330 : List (ℕ × ℕ) := [(262144,21917026)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed330 : PLift (Checked 205520896 21890594 q330) := ⟨by decide +kernel⟩

theorem ok330 : Checked 205520896 21890594 q330 := sealed330.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary331 : Fc 24299 205783040 = 21917026 := boundary boundary330 ok330

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q331 : List (ℕ × ℕ) := [(262144,21943453)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed331 : PLift (Checked 205783040 21917026 q331) := ⟨by decide +kernel⟩

theorem ok331 : Checked 205783040 21917026 q331 := sealed331.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary332 : Fc 24299 206045184 = 21943453 := boundary boundary331 ok331

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q332 : List (ℕ × ℕ) := [(262144,21969802)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed332 : PLift (Checked 206045184 21943453 q332) := ⟨by decide +kernel⟩

theorem ok332 : Checked 206045184 21943453 q332 := sealed332.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary333 : Fc 24299 206307328 = 21969802 := boundary boundary332 ok332

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q333 : List (ℕ × ℕ) := [(262144,21996316)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed333 : PLift (Checked 206307328 21969802 q333) := ⟨by decide +kernel⟩

theorem ok333 : Checked 206307328 21969802 q333 := sealed333.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary334 : Fc 24299 206569472 = 21996316 := boundary boundary333 ok333

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q334 : List (ℕ × ℕ) := [(262144,22022713)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed334 : PLift (Checked 206569472 21996316 q334) := ⟨by decide +kernel⟩

theorem ok334 : Checked 206569472 21996316 q334 := sealed334.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary335 : Fc 24299 206831616 = 22022713 := boundary boundary334 ok334

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q335 : List (ℕ × ℕ) := [(262144,22049184)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed335 : PLift (Checked 206831616 22022713 q335) := ⟨by decide +kernel⟩

theorem ok335 : Checked 206831616 22022713 q335 := sealed335.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary336 : Fc 24299 207093760 = 22049184 := boundary boundary335 ok335

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q336 : List (ℕ × ℕ) := [(262144,22075631)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed336 : PLift (Checked 207093760 22049184 q336) := ⟨by decide +kernel⟩

theorem ok336 : Checked 207093760 22049184 q336 := sealed336.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary337 : Fc 24299 207355904 = 22075631 := boundary boundary336 ok336

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q337 : List (ℕ × ℕ) := [(262144,22102082)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed337 : PLift (Checked 207355904 22075631 q337) := ⟨by decide +kernel⟩

theorem ok337 : Checked 207355904 22075631 q337 := sealed337.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary338 : Fc 24299 207618048 = 22102082 := boundary boundary337 ok337

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q338 : List (ℕ × ℕ) := [(262144,22128429)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed338 : PLift (Checked 207618048 22102082 q338) := ⟨by decide +kernel⟩

theorem ok338 : Checked 207618048 22102082 q338 := sealed338.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary339 : Fc 24299 207880192 = 22128429 := boundary boundary338 ok338

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q339 : List (ℕ × ℕ) := [(262144,22154850)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed339 : PLift (Checked 207880192 22128429 q339) := ⟨by decide +kernel⟩

theorem ok339 : Checked 207880192 22128429 q339 := sealed339.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary340 : Fc 24299 208142336 = 22154850 := boundary boundary339 ok339

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q340 : List (ℕ × ℕ) := [(70820,22162010),(262144,22181336)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed340 : PLift (Checked 208142336 22154850 q340) := ⟨by decide +kernel⟩

theorem ok340 : Checked 208142336 22154850 q340 := sealed340.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary341 : Fc 24299 208404480 = 22181336 := boundary boundary340 ok340

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q341 : List (ℕ × ℕ) := [(262144,22207802)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed341 : PLift (Checked 208404480 22181336 q341) := ⟨by decide +kernel⟩

theorem ok341 : Checked 208404480 22181336 q341 := sealed341.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary342 : Fc 24299 208666624 = 22207802 := boundary boundary341 ok341

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q342 : List (ℕ × ℕ) := [(262144,22234182)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed342 : PLift (Checked 208666624 22207802 q342) := ⟨by decide +kernel⟩

theorem ok342 : Checked 208666624 22207802 q342 := sealed342.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary343 : Fc 24299 208928768 = 22234182 := boundary boundary342 ok342

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q343 : List (ℕ × ℕ) := [(262144,22260547)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed343 : PLift (Checked 208928768 22234182 q343) := ⟨by decide +kernel⟩

theorem ok343 : Checked 208928768 22234182 q343 := sealed343.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary344 : Fc 24299 209190912 = 22260547 := boundary boundary343 ok343

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q344 : List (ℕ × ℕ) := [(262144,22286934)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed344 : PLift (Checked 209190912 22260547 q344) := ⟨by decide +kernel⟩

theorem ok344 : Checked 209190912 22260547 q344 := sealed344.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary345 : Fc 24299 209453056 = 22286934 := boundary boundary344 ok344

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q345 : List (ℕ × ℕ) := [(262144,22313219)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed345 : PLift (Checked 209453056 22286934 q345) := ⟨by decide +kernel⟩

theorem ok345 : Checked 209453056 22286934 q345 := sealed345.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary346 : Fc 24299 209715200 = 22313219 := boundary boundary345 ok345

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q346 : List (ℕ × ℕ) := [(262144,22339562)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed346 : PLift (Checked 209715200 22313219 q346) := ⟨by decide +kernel⟩

theorem ok346 : Checked 209715200 22313219 q346 := sealed346.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary347 : Fc 24299 209977344 = 22339562 := boundary boundary346 ok346

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q347 : List (ℕ × ℕ) := [(262144,22365878)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed347 : PLift (Checked 209977344 22339562 q347) := ⟨by decide +kernel⟩

theorem ok347 : Checked 209977344 22339562 q347 := sealed347.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary348 : Fc 24299 210239488 = 22365878 := boundary boundary347 ok347

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q348 : List (ℕ × ℕ) := [(262144,22392343)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed348 : PLift (Checked 210239488 22365878 q348) := ⟨by decide +kernel⟩

theorem ok348 : Checked 210239488 22365878 q348 := sealed348.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary349 : Fc 24299 210501632 = 22392343 := boundary boundary348 ok348

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q349 : List (ℕ × ℕ) := [(262144,22418755)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed349 : PLift (Checked 210501632 22392343 q349) := ⟨by decide +kernel⟩

theorem ok349 : Checked 210501632 22392343 q349 := sealed349.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary350 : Fc 24299 210763776 = 22418755 := boundary boundary349 ok349

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q350 : List (ℕ × ℕ) := [(262144,22445265)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed350 : PLift (Checked 210763776 22418755 q350) := ⟨by decide +kernel⟩

theorem ok350 : Checked 210763776 22418755 q350 := sealed350.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary351 : Fc 24299 211025920 = 22445265 := boundary boundary350 ok350

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q351 : List (ℕ × ℕ) := [(262144,22471575)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed351 : PLift (Checked 211025920 22445265 q351) := ⟨by decide +kernel⟩

theorem ok351 : Checked 211025920 22445265 q351 := sealed351.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary352 : Fc 24299 211288064 = 22471575 := boundary boundary351 ok351

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q352 : List (ℕ × ℕ) := [(262144,22497992)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed352 : PLift (Checked 211288064 22471575 q352) := ⟨by decide +kernel⟩

theorem ok352 : Checked 211288064 22471575 q352 := sealed352.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary353 : Fc 24299 211550208 = 22497992 := boundary boundary352 ok352

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q353 : List (ℕ × ℕ) := [(262144,22524466)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed353 : PLift (Checked 211550208 22497992 q353) := ⟨by decide +kernel⟩

theorem ok353 : Checked 211550208 22497992 q353 := sealed353.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary354 : Fc 24299 211812352 = 22524466 := boundary boundary353 ok353

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q354 : List (ℕ × ℕ) := [(262144,22550755)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed354 : PLift (Checked 211812352 22524466 q354) := ⟨by decide +kernel⟩

theorem ok354 : Checked 211812352 22524466 q354 := sealed354.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary355 : Fc 24299 212074496 = 22550755 := boundary boundary354 ok354

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q355 : List (ℕ × ℕ) := [(262144,22577374)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed355 : PLift (Checked 212074496 22550755 q355) := ⟨by decide +kernel⟩

theorem ok355 : Checked 212074496 22550755 q355 := sealed355.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary356 : Fc 24299 212336640 = 22577374 := boundary boundary355 ok355

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q356 : List (ℕ × ℕ) := [(262144,22603762)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed356 : PLift (Checked 212336640 22577374 q356) := ⟨by decide +kernel⟩

theorem ok356 : Checked 212336640 22577374 q356 := sealed356.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary357 : Fc 24299 212598784 = 22603762 := boundary boundary356 ok356

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q357 : List (ℕ × ℕ) := [(92282,22613050),(262144,22630259)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed357 : PLift (Checked 212598784 22603762 q357) := ⟨by decide +kernel⟩

theorem ok357 : Checked 212598784 22603762 q357 := sealed357.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary358 : Fc 24299 212860928 = 22630259 := boundary boundary357 ok357

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q358 : List (ℕ × ℕ) := [(262144,22656631)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed358 : PLift (Checked 212860928 22630259 q358) := ⟨by decide +kernel⟩

theorem ok358 : Checked 212860928 22630259 q358 := sealed358.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary359 : Fc 24299 213123072 = 22656631 := boundary boundary358 ok358

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q359 : List (ℕ × ℕ) := [(262144,22682941)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed359 : PLift (Checked 213123072 22656631 q359) := ⟨by decide +kernel⟩

theorem ok359 : Checked 213123072 22656631 q359 := sealed359.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary360 : Fc 24299 213385216 = 22682941 := boundary boundary359 ok359

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q360 : List (ℕ × ℕ) := [(262144,22709218)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed360 : PLift (Checked 213385216 22682941 q360) := ⟨by decide +kernel⟩

theorem ok360 : Checked 213385216 22682941 q360 := sealed360.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary361 : Fc 24299 213647360 = 22709218 := boundary boundary360 ok360

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q361 : List (ℕ × ℕ) := [(262144,22735639)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed361 : PLift (Checked 213647360 22709218 q361) := ⟨by decide +kernel⟩

theorem ok361 : Checked 213647360 22709218 q361 := sealed361.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary362 : Fc 24299 213909504 = 22735639 := boundary boundary361 ok361

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q362 : List (ℕ × ℕ) := [(262144,22762061)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed362 : PLift (Checked 213909504 22735639 q362) := ⟨by decide +kernel⟩

theorem ok362 : Checked 213909504 22735639 q362 := sealed362.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary363 : Fc 24299 214171648 = 22762061 := boundary boundary362 ok362

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q363 : List (ℕ × ℕ) := [(262144,22788451)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed363 : PLift (Checked 214171648 22762061 q363) := ⟨by decide +kernel⟩

theorem ok363 : Checked 214171648 22762061 q363 := sealed363.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary364 : Fc 24299 214433792 = 22788451 := boundary boundary363 ok363

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q364 : List (ℕ × ℕ) := [(262144,22814721)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed364 : PLift (Checked 214433792 22788451 q364) := ⟨by decide +kernel⟩

theorem ok364 : Checked 214433792 22788451 q364 := sealed364.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary365 : Fc 24299 214695936 = 22814721 := boundary boundary364 ok364

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q365 : List (ℕ × ℕ) := [(262144,22841114)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed365 : PLift (Checked 214695936 22814721 q365) := ⟨by decide +kernel⟩

theorem ok365 : Checked 214695936 22814721 q365 := sealed365.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary366 : Fc 24299 214958080 = 22841114 := boundary boundary365 ok365

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q366 : List (ℕ × ℕ) := [(262144,22867487)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed366 : PLift (Checked 214958080 22841114 q366) := ⟨by decide +kernel⟩

theorem ok366 : Checked 214958080 22841114 q366 := sealed366.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary367 : Fc 24299 215220224 = 22867487 := boundary boundary366 ok366

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q367 : List (ℕ × ℕ) := [(262144,22893889)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed367 : PLift (Checked 215220224 22867487 q367) := ⟨by decide +kernel⟩

theorem ok367 : Checked 215220224 22867487 q367 := sealed367.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary368 : Fc 24299 215482368 = 22893889 := boundary boundary367 ok367

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q368 : List (ℕ × ℕ) := [(262144,22920203)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed368 : PLift (Checked 215482368 22893889 q368) := ⟨by decide +kernel⟩

theorem ok368 : Checked 215482368 22893889 q368 := sealed368.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary369 : Fc 24299 215744512 = 22920203 := boundary boundary368 ok368

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q369 : List (ℕ × ℕ) := [(262144,22946554)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed369 : PLift (Checked 215744512 22920203 q369) := ⟨by decide +kernel⟩

theorem ok369 : Checked 215744512 22920203 q369 := sealed369.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary370 : Fc 24299 216006656 = 22946554 := boundary boundary369 ok369

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q370 : List (ℕ × ℕ) := [(262144,22972863)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed370 : PLift (Checked 216006656 22946554 q370) := ⟨by decide +kernel⟩

theorem ok370 : Checked 216006656 22946554 q370 := sealed370.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary371 : Fc 24299 216268800 = 22972863 := boundary boundary370 ok370

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q371 : List (ℕ × ℕ) := [(262144,22999192)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed371 : PLift (Checked 216268800 22972863 q371) := ⟨by decide +kernel⟩

theorem ok371 : Checked 216268800 22972863 q371 := sealed371.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary372 : Fc 24299 216530944 = 22999192 := boundary boundary371 ok371

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q372 : List (ℕ × ℕ) := [(262144,23025416)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed372 : PLift (Checked 216530944 22999192 q372) := ⟨by decide +kernel⟩

theorem ok372 : Checked 216530944 22999192 q372 := sealed372.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary373 : Fc 24299 216793088 = 23025416 := boundary boundary372 ok372

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q373 : List (ℕ × ℕ) := [(182858,23043839),(262144,23051836)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed373 : PLift (Checked 216793088 23025416 q373) := ⟨by decide +kernel⟩

theorem ok373 : Checked 216793088 23025416 q373 := sealed373.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary374 : Fc 24299 217055232 = 23051836 := boundary boundary373 ok373

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q374 : List (ℕ × ℕ) := [(262144,23078404)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed374 : PLift (Checked 217055232 23051836 q374) := ⟨by decide +kernel⟩

theorem ok374 : Checked 217055232 23051836 q374 := sealed374.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary375 : Fc 24299 217317376 = 23078404 := boundary boundary374 ok374

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q375 : List (ℕ × ℕ) := [(262144,23104650)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed375 : PLift (Checked 217317376 23078404 q375) := ⟨by decide +kernel⟩

theorem ok375 : Checked 217317376 23078404 q375 := sealed375.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary376 : Fc 24299 217579520 = 23104650 := boundary boundary375 ok375

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q376 : List (ℕ × ℕ) := [(262144,23130999)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed376 : PLift (Checked 217579520 23104650 q376) := ⟨by decide +kernel⟩

theorem ok376 : Checked 217579520 23104650 q376 := sealed376.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary377 : Fc 24299 217841664 = 23130999 := boundary boundary376 ok376

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q377 : List (ℕ × ℕ) := [(262144,23157260)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed377 : PLift (Checked 217841664 23130999 q377) := ⟨by decide +kernel⟩

theorem ok377 : Checked 217841664 23130999 q377 := sealed377.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary378 : Fc 24299 218103808 = 23157260 := boundary boundary377 ok377

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q378 : List (ℕ × ℕ) := [(262144,23183695)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed378 : PLift (Checked 218103808 23157260 q378) := ⟨by decide +kernel⟩

theorem ok378 : Checked 218103808 23157260 q378 := sealed378.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary379 : Fc 24299 218365952 = 23183695 := boundary boundary378 ok378

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q379 : List (ℕ × ℕ) := [(262144,23209990)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed379 : PLift (Checked 218365952 23183695 q379) := ⟨by decide +kernel⟩

theorem ok379 : Checked 218365952 23183695 q379 := sealed379.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary380 : Fc 24299 218628096 = 23209990 := boundary boundary379 ok379

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q380 : List (ℕ × ℕ) := [(262144,23236439)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed380 : PLift (Checked 218628096 23209990 q380) := ⟨by decide +kernel⟩

theorem ok380 : Checked 218628096 23209990 q380 := sealed380.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary381 : Fc 24299 218890240 = 23236439 := boundary boundary380 ok380

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q381 : List (ℕ × ℕ) := [(262144,23262688)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed381 : PLift (Checked 218890240 23236439 q381) := ⟨by decide +kernel⟩

theorem ok381 : Checked 218890240 23236439 q381 := sealed381.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary382 : Fc 24299 219152384 = 23262688 := boundary boundary381 ok381

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q382 : List (ℕ × ℕ) := [(262144,23289138)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed382 : PLift (Checked 219152384 23262688 q382) := ⟨by decide +kernel⟩

theorem ok382 : Checked 219152384 23262688 q382 := sealed382.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary383 : Fc 24299 219414528 = 23289138 := boundary boundary382 ok382

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q383 : List (ℕ × ℕ) := [(262144,23315418)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed383 : PLift (Checked 219414528 23289138 q383) := ⟨by decide +kernel⟩

theorem ok383 : Checked 219414528 23289138 q383 := sealed383.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary384 : Fc 24299 219676672 = 23315418 := boundary boundary383 ok383

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q384 : List (ℕ × ℕ) := [(262144,23341822)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed384 : PLift (Checked 219676672 23315418 q384) := ⟨by decide +kernel⟩

theorem ok384 : Checked 219676672 23315418 q384 := sealed384.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary385 : Fc 24299 219938816 = 23341822 := boundary boundary384 ok384

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q385 : List (ℕ × ℕ) := [(262144,23368047)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed385 : PLift (Checked 219938816 23341822 q385) := ⟨by decide +kernel⟩

theorem ok385 : Checked 219938816 23341822 q385 := sealed385.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary386 : Fc 24299 220200960 = 23368047 := boundary boundary385 ok385

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q386 : List (ℕ × ℕ) := [(262144,23394555)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed386 : PLift (Checked 220200960 23368047 q386) := ⟨by decide +kernel⟩

theorem ok386 : Checked 220200960 23368047 q386 := sealed386.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary387 : Fc 24299 220463104 = 23394555 := boundary boundary386 ok386

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q387 : List (ℕ × ℕ) := [(262144,23420928)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed387 : PLift (Checked 220463104 23394555 q387) := ⟨by decide +kernel⟩

theorem ok387 : Checked 220463104 23394555 q387 := sealed387.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary388 : Fc 24299 220725248 = 23420928 := boundary boundary387 ok387

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q388 : List (ℕ × ℕ) := [(262144,23447230)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed388 : PLift (Checked 220725248 23420928 q388) := ⟨by decide +kernel⟩

theorem ok388 : Checked 220725248 23420928 q388 := sealed388.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary389 : Fc 24299 220987392 = 23447230 := boundary boundary388 ok388

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q389 : List (ℕ × ℕ) := [(81050,23455428),(262144,23473616)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed389 : PLift (Checked 220987392 23447230 q389) := ⟨by decide +kernel⟩

theorem ok389 : Checked 220987392 23447230 q389 := sealed389.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary390 : Fc 24299 221249536 = 23473616 := boundary boundary389 ok389

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q390 : List (ℕ × ℕ) := [(262144,23500102)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed390 : PLift (Checked 221249536 23473616 q390) := ⟨by decide +kernel⟩

theorem ok390 : Checked 221249536 23473616 q390 := sealed390.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary391 : Fc 24299 221511680 = 23500102 := boundary boundary390 ok390

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q391 : List (ℕ × ℕ) := [(262144,23526522)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed391 : PLift (Checked 221511680 23500102 q391) := ⟨by decide +kernel⟩

theorem ok391 : Checked 221511680 23500102 q391 := sealed391.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary392 : Fc 24299 221773824 = 23526522 := boundary boundary391 ok391

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q392 : List (ℕ × ℕ) := [(262144,23552702)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed392 : PLift (Checked 221773824 23526522 q392) := ⟨by decide +kernel⟩

theorem ok392 : Checked 221773824 23526522 q392 := sealed392.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary393 : Fc 24299 222035968 = 23552702 := boundary boundary392 ok392

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q393 : List (ℕ × ℕ) := [(262144,23579070)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed393 : PLift (Checked 222035968 23552702 q393) := ⟨by decide +kernel⟩

theorem ok393 : Checked 222035968 23552702 q393 := sealed393.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary394 : Fc 24299 222298112 = 23579070 := boundary boundary393 ok393

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q394 : List (ℕ × ℕ) := [(262144,23605352)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed394 : PLift (Checked 222298112 23579070 q394) := ⟨by decide +kernel⟩

theorem ok394 : Checked 222298112 23579070 q394 := sealed394.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary395 : Fc 24299 222560256 = 23605352 := boundary boundary394 ok394

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q395 : List (ℕ × ℕ) := [(262144,23631609)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed395 : PLift (Checked 222560256 23605352 q395) := ⟨by decide +kernel⟩

theorem ok395 : Checked 222560256 23605352 q395 := sealed395.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary396 : Fc 24299 222822400 = 23631609 := boundary boundary395 ok395

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q396 : List (ℕ × ℕ) := [(262144,23657915)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed396 : PLift (Checked 222822400 23631609 q396) := ⟨by decide +kernel⟩

theorem ok396 : Checked 222822400 23631609 q396 := sealed396.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary397 : Fc 24299 223084544 = 23657915 := boundary boundary396 ok396

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q397 : List (ℕ × ℕ) := [(262144,23684307)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed397 : PLift (Checked 223084544 23657915 q397) := ⟨by decide +kernel⟩

theorem ok397 : Checked 223084544 23657915 q397 := sealed397.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary398 : Fc 24299 223346688 = 23684307 := boundary boundary397 ok397

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q398 : List (ℕ × ℕ) := [(262144,23710525)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed398 : PLift (Checked 223346688 23684307 q398) := ⟨by decide +kernel⟩

theorem ok398 : Checked 223346688 23684307 q398 := sealed398.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary399 : Fc 24299 223608832 = 23710525 := boundary boundary398 ok398

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q399 : List (ℕ × ℕ) := [(262144,23737016)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed399 : PLift (Checked 223608832 23710525 q399) := ⟨by decide +kernel⟩

theorem ok399 : Checked 223608832 23710525 q399 := sealed399.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary400 : Fc 24299 223870976 = 23737016 := boundary boundary399 ok399

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q400 : List (ℕ × ℕ) := [(262144,23763327)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed400 : PLift (Checked 223870976 23737016 q400) := ⟨by decide +kernel⟩

theorem ok400 : Checked 223870976 23737016 q400 := sealed400.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary401 : Fc 24299 224133120 = 23763327 := boundary boundary400 ok400

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q401 : List (ℕ × ℕ) := [(262144,23789557)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed401 : PLift (Checked 224133120 23763327 q401) := ⟨by decide +kernel⟩

theorem ok401 : Checked 224133120 23763327 q401 := sealed401.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary402 : Fc 24299 224395264 = 23789557 := boundary boundary401 ok401

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q402 : List (ℕ × ℕ) := [(262144,23815892)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed402 : PLift (Checked 224395264 23789557 q402) := ⟨by decide +kernel⟩

theorem ok402 : Checked 224395264 23789557 q402 := sealed402.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary403 : Fc 24299 224657408 = 23815892 := boundary boundary402 ok402

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q403 : List (ℕ × ℕ) := [(262144,23842272)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed403 : PLift (Checked 224657408 23815892 q403) := ⟨by decide +kernel⟩

theorem ok403 : Checked 224657408 23815892 q403 := sealed403.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary404 : Fc 24299 224919552 = 23842272 := boundary boundary403 ok403

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q404 : List (ℕ × ℕ) := [(58985,23848170),(262144,23868430)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed404 : PLift (Checked 224919552 23842272 q404) := ⟨by decide +kernel⟩

theorem ok404 : Checked 224919552 23842272 q404 := sealed404.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary405 : Fc 24299 225181696 = 23868430 := boundary boundary404 ok404

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q405 : List (ℕ × ℕ) := [(262144,23894761)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed405 : PLift (Checked 225181696 23868430 q405) := ⟨by decide +kernel⟩

theorem ok405 : Checked 225181696 23868430 q405 := sealed405.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary406 : Fc 24299 225443840 = 23894761 := boundary boundary405 ok405

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q406 : List (ℕ × ℕ) := [(262144,23921162)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed406 : PLift (Checked 225443840 23894761 q406) := ⟨by decide +kernel⟩

theorem ok406 : Checked 225443840 23894761 q406 := sealed406.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary407 : Fc 24299 225705984 = 23921162 := boundary boundary406 ok406

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q407 : List (ℕ × ℕ) := [(262144,23947457)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed407 : PLift (Checked 225705984 23921162 q407) := ⟨by decide +kernel⟩

theorem ok407 : Checked 225705984 23921162 q407 := sealed407.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary408 : Fc 24299 225968128 = 23947457 := boundary boundary407 ok407

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q408 : List (ℕ × ℕ) := [(262144,23973741)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed408 : PLift (Checked 225968128 23947457 q408) := ⟨by decide +kernel⟩

theorem ok408 : Checked 225968128 23947457 q408 := sealed408.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary409 : Fc 24299 226230272 = 23973741 := boundary boundary408 ok408

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q409 : List (ℕ × ℕ) := [(262144,24000007)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed409 : PLift (Checked 226230272 23973741 q409) := ⟨by decide +kernel⟩

theorem ok409 : Checked 226230272 23973741 q409 := sealed409.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary410 : Fc 24299 226492416 = 24000007 := boundary boundary409 ok409

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q410 : List (ℕ × ℕ) := [(262144,24026276)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed410 : PLift (Checked 226492416 24000007 q410) := ⟨by decide +kernel⟩

theorem ok410 : Checked 226492416 24000007 q410 := sealed410.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary411 : Fc 24299 226754560 = 24026276 := boundary boundary410 ok410

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q411 : List (ℕ × ℕ) := [(262144,24052695)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed411 : PLift (Checked 226754560 24026276 q411) := ⟨by decide +kernel⟩

theorem ok411 : Checked 226754560 24026276 q411 := sealed411.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary412 : Fc 24299 227016704 = 24052695 := boundary boundary411 ok411

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q412 : List (ℕ × ℕ) := [(262144,24078927)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed412 : PLift (Checked 227016704 24052695 q412) := ⟨by decide +kernel⟩

theorem ok412 : Checked 227016704 24052695 q412 := sealed412.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary413 : Fc 24299 227278848 = 24078927 := boundary boundary412 ok412

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q413 : List (ℕ × ℕ) := [(262144,24105191)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed413 : PLift (Checked 227278848 24078927 q413) := ⟨by decide +kernel⟩

theorem ok413 : Checked 227278848 24078927 q413 := sealed413.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary414 : Fc 24299 227540992 = 24105191 := boundary boundary413 ok413

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q414 : List (ℕ × ℕ) := [(262144,24131580)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed414 : PLift (Checked 227540992 24105191 q414) := ⟨by decide +kernel⟩

theorem ok414 : Checked 227540992 24105191 q414 := sealed414.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary415 : Fc 24299 227803136 = 24131580 := boundary boundary414 ok414

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q415 : List (ℕ × ℕ) := [(262144,24157938)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed415 : PLift (Checked 227803136 24131580 q415) := ⟨by decide +kernel⟩

theorem ok415 : Checked 227803136 24131580 q415 := sealed415.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary416 : Fc 24299 228065280 = 24157938 := boundary boundary415 ok415

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q416 : List (ℕ × ℕ) := [(262144,24184416)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed416 : PLift (Checked 228065280 24157938 q416) := ⟨by decide +kernel⟩

theorem ok416 : Checked 228065280 24157938 q416 := sealed416.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary417 : Fc 24299 228327424 = 24184416 := boundary boundary416 ok416

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q417 : List (ℕ × ℕ) := [(262144,24210584)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed417 : PLift (Checked 228327424 24184416 q417) := ⟨by decide +kernel⟩

theorem ok417 : Checked 228327424 24184416 q417 := sealed417.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary418 : Fc 24299 228589568 = 24210584 := boundary boundary417 ok417

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q418 : List (ℕ × ℕ) := [(120018,24222530),(262144,24236814)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed418 : PLift (Checked 228589568 24210584 q418) := ⟨by decide +kernel⟩

theorem ok418 : Checked 228589568 24210584 q418 := sealed418.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary419 : Fc 24299 228851712 = 24236814 := boundary boundary418 ok418

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q419 : List (ℕ × ℕ) := [(262144,24263064)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed419 : PLift (Checked 228851712 24236814 q419) := ⟨by decide +kernel⟩

theorem ok419 : Checked 228851712 24236814 q419 := sealed419.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary420 : Fc 24299 229113856 = 24263064 := boundary boundary419 ok419

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q420 : List (ℕ × ℕ) := [(262144,24289322)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed420 : PLift (Checked 229113856 24263064 q420) := ⟨by decide +kernel⟩

theorem ok420 : Checked 229113856 24263064 q420 := sealed420.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary421 : Fc 24299 229376000 = 24289322 := boundary boundary420 ok420

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q421 : List (ℕ × ℕ) := [(262144,24315613)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed421 : PLift (Checked 229376000 24289322 q421) := ⟨by decide +kernel⟩

theorem ok421 : Checked 229376000 24289322 q421 := sealed421.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary422 : Fc 24299 229638144 = 24315613 := boundary boundary421 ok421

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q422 : List (ℕ × ℕ) := [(262144,24341876)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed422 : PLift (Checked 229638144 24315613 q422) := ⟨by decide +kernel⟩

theorem ok422 : Checked 229638144 24315613 q422 := sealed422.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary423 : Fc 24299 229900288 = 24341876 := boundary boundary422 ok422

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q423 : List (ℕ × ℕ) := [(262144,24368111)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed423 : PLift (Checked 229900288 24341876 q423) := ⟨by decide +kernel⟩

theorem ok423 : Checked 229900288 24341876 q423 := sealed423.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary424 : Fc 24299 230162432 = 24368111 := boundary boundary423 ok423

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q424 : List (ℕ × ℕ) := [(262144,24394424)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed424 : PLift (Checked 230162432 24368111 q424) := ⟨by decide +kernel⟩

theorem ok424 : Checked 230162432 24368111 q424 := sealed424.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary425 : Fc 24299 230424576 = 24394424 := boundary boundary424 ok424

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q425 : List (ℕ × ℕ) := [(262144,24420672)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed425 : PLift (Checked 230424576 24394424 q425) := ⟨by decide +kernel⟩

theorem ok425 : Checked 230424576 24394424 q425 := sealed425.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary426 : Fc 24299 230686720 = 24420672 := boundary boundary425 ok425

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q426 : List (ℕ × ℕ) := [(262144,24446934)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed426 : PLift (Checked 230686720 24420672 q426) := ⟨by decide +kernel⟩

theorem ok426 : Checked 230686720 24420672 q426 := sealed426.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary427 : Fc 24299 230948864 = 24446934 := boundary boundary426 ok426

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q427 : List (ℕ × ℕ) := [(262144,24473182)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed427 : PLift (Checked 230948864 24446934 q427) := ⟨by decide +kernel⟩

theorem ok427 : Checked 230948864 24446934 q427 := sealed427.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary428 : Fc 24299 231211008 = 24473182 := boundary boundary427 ok427

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q428 : List (ℕ × ℕ) := [(262144,24499588)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed428 : PLift (Checked 231211008 24473182 q428) := ⟨by decide +kernel⟩

theorem ok428 : Checked 231211008 24473182 q428 := sealed428.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary429 : Fc 24299 231473152 = 24499588 := boundary boundary428 ok428

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q429 : List (ℕ × ℕ) := [(262144,24525888)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed429 : PLift (Checked 231473152 24499588 q429) := ⟨by decide +kernel⟩

theorem ok429 : Checked 231473152 24499588 q429 := sealed429.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary430 : Fc 24299 231735296 = 24525888 := boundary boundary429 ok429

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q430 : List (ℕ × ℕ) := [(262144,24552253)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed430 : PLift (Checked 231735296 24525888 q430) := ⟨by decide +kernel⟩

theorem ok430 : Checked 231735296 24525888 q430 := sealed430.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary431 : Fc 24299 231997440 = 24552253 := boundary boundary430 ok430

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q431 : List (ℕ × ℕ) := [(262144,24578461)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed431 : PLift (Checked 231997440 24552253 q431) := ⟨by decide +kernel⟩

theorem ok431 : Checked 231997440 24552253 q431 := sealed431.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary432 : Fc 24299 232259584 = 24578461 := boundary boundary431 ok431

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q432 : List (ℕ × ℕ) := [(6422,24579085),(262144,24604715)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed432 : PLift (Checked 232259584 24578461 q432) := ⟨by decide +kernel⟩

theorem ok432 : Checked 232259584 24578461 q432 := sealed432.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary433 : Fc 24299 232521728 = 24604715 := boundary boundary432 ok432

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q433 : List (ℕ × ℕ) := [(262144,24630940)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed433 : PLift (Checked 232521728 24604715 q433) := ⟨by decide +kernel⟩

theorem ok433 : Checked 232521728 24604715 q433 := sealed433.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary434 : Fc 24299 232783872 = 24630940 := boundary boundary433 ok433

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q434 : List (ℕ × ℕ) := [(262144,24657283)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed434 : PLift (Checked 232783872 24630940 q434) := ⟨by decide +kernel⟩

theorem ok434 : Checked 232783872 24630940 q434 := sealed434.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary435 : Fc 24299 233046016 = 24657283 := boundary boundary434 ok434

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q435 : List (ℕ × ℕ) := [(262144,24683598)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed435 : PLift (Checked 233046016 24657283 q435) := ⟨by decide +kernel⟩

theorem ok435 : Checked 233046016 24657283 q435 := sealed435.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary436 : Fc 24299 233308160 = 24683598 := boundary boundary435 ok435

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q436 : List (ℕ × ℕ) := [(262144,24709838)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed436 : PLift (Checked 233308160 24683598 q436) := ⟨by decide +kernel⟩

theorem ok436 : Checked 233308160 24683598 q436 := sealed436.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary437 : Fc 24299 233570304 = 24709838 := boundary boundary436 ok436

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q437 : List (ℕ × ℕ) := [(262144,24736182)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed437 : PLift (Checked 233570304 24709838 q437) := ⟨by decide +kernel⟩

theorem ok437 : Checked 233570304 24709838 q437 := sealed437.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary438 : Fc 24299 233832448 = 24736182 := boundary boundary437 ok437

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q438 : List (ℕ × ℕ) := [(262144,24762461)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed438 : PLift (Checked 233832448 24736182 q438) := ⟨by decide +kernel⟩

theorem ok438 : Checked 233832448 24736182 q438 := sealed438.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary439 : Fc 24299 234094592 = 24762461 := boundary boundary438 ok438

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q439 : List (ℕ × ℕ) := [(262144,24788739)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed439 : PLift (Checked 234094592 24762461 q439) := ⟨by decide +kernel⟩

theorem ok439 : Checked 234094592 24762461 q439 := sealed439.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary440 : Fc 24299 234356736 = 24788739 := boundary boundary439 ok439

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q440 : List (ℕ × ℕ) := [(262144,24814889)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed440 : PLift (Checked 234356736 24788739 q440) := ⟨by decide +kernel⟩

theorem ok440 : Checked 234356736 24788739 q440 := sealed440.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary441 : Fc 24299 234618880 = 24814889 := boundary boundary440 ok440

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q441 : List (ℕ × ℕ) := [(262144,24841112)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed441 : PLift (Checked 234618880 24814889 q441) := ⟨by decide +kernel⟩

theorem ok441 : Checked 234618880 24814889 q441 := sealed441.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary442 : Fc 24299 234881024 = 24841112 := boundary boundary441 ok441

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q442 : List (ℕ × ℕ) := [(262144,24867430)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed442 : PLift (Checked 234881024 24841112 q442) := ⟨by decide +kernel⟩

theorem ok442 : Checked 234881024 24841112 q442 := sealed442.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary443 : Fc 24299 235143168 = 24867430 := boundary boundary442 ok442

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q443 : List (ℕ × ℕ) := [(262144,24893691)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed443 : PLift (Checked 235143168 24867430 q443) := ⟨by decide +kernel⟩

theorem ok443 : Checked 235143168 24867430 q443 := sealed443.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary444 : Fc 24299 235405312 = 24893691 := boundary boundary443 ok443

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q444 : List (ℕ × ℕ) := [(247967,24918558),(262144,24919973)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed444 : PLift (Checked 235405312 24893691 q444) := ⟨by decide +kernel⟩

theorem ok444 : Checked 235405312 24893691 q444 := sealed444.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary445 : Fc 24299 235667456 = 24919973 := boundary boundary444 ok444

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q445 : List (ℕ × ℕ) := [(262144,24946207)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed445 : PLift (Checked 235667456 24919973 q445) := ⟨by decide +kernel⟩

theorem ok445 : Checked 235667456 24919973 q445 := sealed445.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary446 : Fc 24299 235929600 = 24946207 := boundary boundary445 ok445

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q446 : List (ℕ × ℕ) := [(262144,24972427)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed446 : PLift (Checked 235929600 24946207 q446) := ⟨by decide +kernel⟩

theorem ok446 : Checked 235929600 24946207 q446 := sealed446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary447 : Fc 24299 236191744 = 24972427 := boundary boundary446 ok446

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q447 : List (ℕ × ℕ) := [(262144,24998607)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed447 : PLift (Checked 236191744 24972427 q447) := ⟨by decide +kernel⟩

theorem ok447 : Checked 236191744 24972427 q447 := sealed447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary448 : Fc 24299 236453888 = 24998607 := boundary boundary447 ok447

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q448 : List (ℕ × ℕ) := [(262144,25024865)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed448 : PLift (Checked 236453888 24998607 q448) := ⟨by decide +kernel⟩

theorem ok448 : Checked 236453888 24998607 q448 := sealed448.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary449 : Fc 24299 236716032 = 25024865 := boundary boundary448 ok448

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q449 : List (ℕ × ℕ) := [(262144,25050975)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed449 : PLift (Checked 236716032 25024865 q449) := ⟨by decide +kernel⟩

theorem ok449 : Checked 236716032 25024865 q449 := sealed449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary450 : Fc 24299 236978176 = 25050975 := boundary boundary449 ok449

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q450 : List (ℕ × ℕ) := [(262144,25077195)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed450 : PLift (Checked 236978176 25050975 q450) := ⟨by decide +kernel⟩

theorem ok450 : Checked 236978176 25050975 q450 := sealed450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary451 : Fc 24299 237240320 = 25077195 := boundary boundary450 ok450

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q451 : List (ℕ × ℕ) := [(262144,25103388)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed451 : PLift (Checked 237240320 25077195 q451) := ⟨by decide +kernel⟩

theorem ok451 : Checked 237240320 25077195 q451 := sealed451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary452 : Fc 24299 237502464 = 25103388 := boundary boundary451 ok451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q452 : List (ℕ × ℕ) := [(262144,25129480)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed452 : PLift (Checked 237502464 25103388 q452) := ⟨by decide +kernel⟩

theorem ok452 : Checked 237502464 25103388 q452 := sealed452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary453 : Fc 24299 237764608 = 25129480 := boundary boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q453 : List (ℕ × ℕ) := [(262144,25155852)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed453 : PLift (Checked 237764608 25129480 q453) := ⟨by decide +kernel⟩

theorem ok453 : Checked 237764608 25129480 q453 := sealed453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary454 : Fc 24299 238026752 = 25155852 := boundary boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q454 : List (ℕ × ℕ) := [(262144,25182110)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed454 : PLift (Checked 238026752 25155852 q454) := ⟨by decide +kernel⟩

theorem ok454 : Checked 238026752 25155852 q454 := sealed454.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary455 : Fc 24299 238288896 = 25182110 := boundary boundary454 ok454

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q455 : List (ℕ × ℕ) := [(262144,25208377)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed455 : PLift (Checked 238288896 25182110 q455) := ⟨by decide +kernel⟩

theorem ok455 : Checked 238288896 25182110 q455 := sealed455.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary456 : Fc 24299 238551040 = 25208377 := boundary boundary455 ok455

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q456 : List (ℕ × ℕ) := [(262144,25234641)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed456 : PLift (Checked 238551040 25208377 q456) := ⟨by decide +kernel⟩

theorem ok456 : Checked 238551040 25208377 q456 := sealed456.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary457 : Fc 24299 238813184 = 25234641 := boundary boundary456 ok456

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q457 : List (ℕ × ℕ) := [(65088,25241231),(262144,25261034)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed457 : PLift (Checked 238813184 25234641 q457) := ⟨by decide +kernel⟩

theorem ok457 : Checked 238813184 25234641 q457 := sealed457.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary458 : Fc 24299 239075328 = 25261034 := boundary boundary457 ok457

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q458 : List (ℕ × ℕ) := [(262144,25287207)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed458 : PLift (Checked 239075328 25261034 q458) := ⟨by decide +kernel⟩

theorem ok458 : Checked 239075328 25261034 q458 := sealed458.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary459 : Fc 24299 239337472 = 25287207 := boundary boundary458 ok458

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q459 : List (ℕ × ℕ) := [(262144,25313551)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed459 : PLift (Checked 239337472 25287207 q459) := ⟨by decide +kernel⟩

theorem ok459 : Checked 239337472 25287207 q459 := sealed459.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary460 : Fc 24299 239599616 = 25313551 := boundary boundary459 ok459

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q460 : List (ℕ × ℕ) := [(262144,25339888)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed460 : PLift (Checked 239599616 25313551 q460) := ⟨by decide +kernel⟩

theorem ok460 : Checked 239599616 25313551 q460 := sealed460.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary461 : Fc 24299 239861760 = 25339888 := boundary boundary460 ok460

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q461 : List (ℕ × ℕ) := [(262144,25366188)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed461 : PLift (Checked 239861760 25339888 q461) := ⟨by decide +kernel⟩

theorem ok461 : Checked 239861760 25339888 q461 := sealed461.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary462 : Fc 24299 240123904 = 25366188 := boundary boundary461 ok461

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q462 : List (ℕ × ℕ) := [(262144,25392289)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed462 : PLift (Checked 240123904 25366188 q462) := ⟨by decide +kernel⟩

theorem ok462 : Checked 240123904 25366188 q462 := sealed462.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary463 : Fc 24299 240386048 = 25392289 := boundary boundary462 ok462

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q463 : List (ℕ × ℕ) := [(262144,25418569)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed463 : PLift (Checked 240386048 25392289 q463) := ⟨by decide +kernel⟩

theorem ok463 : Checked 240386048 25392289 q463 := sealed463.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary464 : Fc 24299 240648192 = 25418569 := boundary boundary463 ok463

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q464 : List (ℕ × ℕ) := [(262144,25444753)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed464 : PLift (Checked 240648192 25418569 q464) := ⟨by decide +kernel⟩

theorem ok464 : Checked 240648192 25418569 q464 := sealed464.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary465 : Fc 24299 240910336 = 25444753 := boundary boundary464 ok464

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q465 : List (ℕ × ℕ) := [(262144,25470942)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed465 : PLift (Checked 240910336 25444753 q465) := ⟨by decide +kernel⟩

theorem ok465 : Checked 240910336 25444753 q465 := sealed465.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary466 : Fc 24299 241172480 = 25470942 := boundary boundary465 ok465

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q466 : List (ℕ × ℕ) := [(262144,25497122)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed466 : PLift (Checked 241172480 25470942 q466) := ⟨by decide +kernel⟩

theorem ok466 : Checked 241172480 25470942 q466 := sealed466.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary467 : Fc 24299 241434624 = 25497122 := boundary boundary466 ok466

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q467 : List (ℕ × ℕ) := [(262144,25523388)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed467 : PLift (Checked 241434624 25497122 q467) := ⟨by decide +kernel⟩

theorem ok467 : Checked 241434624 25497122 q467 := sealed467.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary468 : Fc 24299 241696768 = 25523388 := boundary boundary467 ok467

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q468 : List (ℕ × ℕ) := [(246898,25548053),(262144,25549554)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed468 : PLift (Checked 241696768 25523388 q468) := ⟨by decide +kernel⟩

theorem ok468 : Checked 241696768 25523388 q468 := sealed468.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary469 : Fc 24299 241958912 = 25549554 := boundary boundary468 ok468

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q469 : List (ℕ × ℕ) := [(262144,25575869)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed469 : PLift (Checked 241958912 25549554 q469) := ⟨by decide +kernel⟩

theorem ok469 : Checked 241958912 25549554 q469 := sealed469.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary470 : Fc 24299 242221056 = 25575869 := boundary boundary469 ok469

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q470 : List (ℕ × ℕ) := [(262144,25602027)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed470 : PLift (Checked 242221056 25575869 q470) := ⟨by decide +kernel⟩

theorem ok470 : Checked 242221056 25575869 q470 := sealed470.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary471 : Fc 24299 242483200 = 25602027 := boundary boundary470 ok470

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q471 : List (ℕ × ℕ) := [(262144,25628262)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed471 : PLift (Checked 242483200 25602027 q471) := ⟨by decide +kernel⟩

theorem ok471 : Checked 242483200 25602027 q471 := sealed471.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary472 : Fc 24299 242745344 = 25628262 := boundary boundary471 ok471

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q472 : List (ℕ × ℕ) := [(262144,25654529)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed472 : PLift (Checked 242745344 25628262 q472) := ⟨by decide +kernel⟩

theorem ok472 : Checked 242745344 25628262 q472 := sealed472.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary473 : Fc 24299 243007488 = 25654529 := boundary boundary472 ok472

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q473 : List (ℕ × ℕ) := [(262144,25680729)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed473 : PLift (Checked 243007488 25654529 q473) := ⟨by decide +kernel⟩

theorem ok473 : Checked 243007488 25654529 q473 := sealed473.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary474 : Fc 24299 243269632 = 25680729 := boundary boundary473 ok473

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q474 : List (ℕ × ℕ) := [(262144,25706832)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed474 : PLift (Checked 243269632 25680729 q474) := ⟨by decide +kernel⟩

theorem ok474 : Checked 243269632 25680729 q474 := sealed474.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary475 : Fc 24299 243531776 = 25706832 := boundary boundary474 ok474

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q475 : List (ℕ × ℕ) := [(262144,25733064)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed475 : PLift (Checked 243531776 25706832 q475) := ⟨by decide +kernel⟩

theorem ok475 : Checked 243531776 25706832 q475 := sealed475.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary476 : Fc 24299 243793920 = 25733064 := boundary boundary475 ok475

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q476 : List (ℕ × ℕ) := [(262144,25759273)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed476 : PLift (Checked 243793920 25733064 q476) := ⟨by decide +kernel⟩

theorem ok476 : Checked 243793920 25733064 q476 := sealed476.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary477 : Fc 24299 244056064 = 25759273 := boundary boundary476 ok476

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q477 : List (ℕ × ℕ) := [(262144,25785419)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed477 : PLift (Checked 244056064 25759273 q477) := ⟨by decide +kernel⟩

theorem ok477 : Checked 244056064 25759273 q477 := sealed477.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary478 : Fc 24299 244318208 = 25785419 := boundary boundary477 ok477

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q478 : List (ℕ × ℕ) := [(262144,25811591)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed478 : PLift (Checked 244318208 25785419 q478) := ⟨by decide +kernel⟩

theorem ok478 : Checked 244318208 25785419 q478 := sealed478.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary479 : Fc 24299 244580352 = 25811591 := boundary boundary478 ok478

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q479 : List (ℕ × ℕ) := [(262144,25837816)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed479 : PLift (Checked 244580352 25811591 q479) := ⟨by decide +kernel⟩

theorem ok479 : Checked 244580352 25811591 q479 := sealed479.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary480 : Fc 24299 244842496 = 25837816 := boundary boundary479 ok479

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q480 : List (ℕ × ℕ) := [(15979,25839438),(262144,25864161)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed480 : PLift (Checked 244842496 25837816 q480) := ⟨by decide +kernel⟩

theorem ok480 : Checked 244842496 25837816 q480 := sealed480.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary481 : Fc 24299 245104640 = 25864161 := boundary boundary480 ok480

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q481 : List (ℕ × ℕ) := [(262144,25890298)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed481 : PLift (Checked 245104640 25864161 q481) := ⟨by decide +kernel⟩

theorem ok481 : Checked 245104640 25864161 q481 := sealed481.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary482 : Fc 24299 245366784 = 25890298 := boundary boundary481 ok481

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q482 : List (ℕ × ℕ) := [(262144,25916526)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed482 : PLift (Checked 245366784 25890298 q482) := ⟨by decide +kernel⟩

theorem ok482 : Checked 245366784 25890298 q482 := sealed482.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary483 : Fc 24299 245628928 = 25916526 := boundary boundary482 ok482

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q483 : List (ℕ × ℕ) := [(262144,25942675)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed483 : PLift (Checked 245628928 25916526 q483) := ⟨by decide +kernel⟩

theorem ok483 : Checked 245628928 25916526 q483 := sealed483.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary484 : Fc 24299 245891072 = 25942675 := boundary boundary483 ok483

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q484 : List (ℕ × ℕ) := [(262144,25968937)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed484 : PLift (Checked 245891072 25942675 q484) := ⟨by decide +kernel⟩

theorem ok484 : Checked 245891072 25942675 q484 := sealed484.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary485 : Fc 24299 246153216 = 25968937 := boundary boundary484 ok484

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q485 : List (ℕ × ℕ) := [(262144,25995054)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed485 : PLift (Checked 246153216 25968937 q485) := ⟨by decide +kernel⟩

theorem ok485 : Checked 246153216 25968937 q485 := sealed485.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary486 : Fc 24299 246415360 = 25995054 := boundary boundary485 ok485

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q486 : List (ℕ × ℕ) := [(262144,26021206)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed486 : PLift (Checked 246415360 25995054 q486) := ⟨by decide +kernel⟩

theorem ok486 : Checked 246415360 25995054 q486 := sealed486.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary487 : Fc 24299 246677504 = 26021206 := boundary boundary486 ok486

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q487 : List (ℕ × ℕ) := [(262144,26047447)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed487 : PLift (Checked 246677504 26021206 q487) := ⟨by decide +kernel⟩

theorem ok487 : Checked 246677504 26021206 q487 := sealed487.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary488 : Fc 24299 246939648 = 26047447 := boundary boundary487 ok487

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q488 : List (ℕ × ℕ) := [(262144,26073615)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed488 : PLift (Checked 246939648 26047447 q488) := ⟨by decide +kernel⟩

theorem ok488 : Checked 246939648 26047447 q488 := sealed488.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary489 : Fc 24299 247201792 = 26073615 := boundary boundary488 ok488

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q489 : List (ℕ × ℕ) := [(262144,26099798)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed489 : PLift (Checked 247201792 26073615 q489) := ⟨by decide +kernel⟩

theorem ok489 : Checked 247201792 26073615 q489 := sealed489.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary490 : Fc 24299 247463936 = 26099798 := boundary boundary489 ok489

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q490 : List (ℕ × ℕ) := [(162696,26116132),(262144,26126116)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed490 : PLift (Checked 247463936 26099798 q490) := ⟨by decide +kernel⟩

theorem ok490 : Checked 247463936 26099798 q490 := sealed490.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary491 : Fc 24299 247726080 = 26126116 := boundary boundary490 ok490

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q491 : List (ℕ × ℕ) := [(262144,26152354)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed491 : PLift (Checked 247726080 26126116 q491) := ⟨by decide +kernel⟩

theorem ok491 : Checked 247726080 26126116 q491 := sealed491.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary492 : Fc 24299 247988224 = 26152354 := boundary boundary491 ok491

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q492 : List (ℕ × ℕ) := [(262144,26178507)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed492 : PLift (Checked 247988224 26152354 q492) := ⟨by decide +kernel⟩

theorem ok492 : Checked 247988224 26152354 q492 := sealed492.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary493 : Fc 24299 248250368 = 26178507 := boundary boundary492 ok492

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q493 : List (ℕ × ℕ) := [(262144,26204695)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed493 : PLift (Checked 248250368 26178507 q493) := ⟨by decide +kernel⟩

theorem ok493 : Checked 248250368 26178507 q493 := sealed493.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary494 : Fc 24299 248512512 = 26204695 := boundary boundary493 ok493

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q494 : List (ℕ × ℕ) := [(262144,26230957)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed494 : PLift (Checked 248512512 26204695 q494) := ⟨by decide +kernel⟩

theorem ok494 : Checked 248512512 26204695 q494 := sealed494.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary495 : Fc 24299 248774656 = 26230957 := boundary boundary494 ok494

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q495 : List (ℕ × ℕ) := [(262144,26257037)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed495 : PLift (Checked 248774656 26230957 q495) := ⟨by decide +kernel⟩

theorem ok495 : Checked 248774656 26230957 q495 := sealed495.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary496 : Fc 24299 249036800 = 26257037 := boundary boundary495 ok495

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q496 : List (ℕ × ℕ) := [(262144,26283302)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed496 : PLift (Checked 249036800 26257037 q496) := ⟨by decide +kernel⟩

theorem ok496 : Checked 249036800 26257037 q496 := sealed496.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary497 : Fc 24299 249298944 = 26283302 := boundary boundary496 ok496

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q497 : List (ℕ × ℕ) := [(262144,26309352)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed497 : PLift (Checked 249298944 26283302 q497) := ⟨by decide +kernel⟩

theorem ok497 : Checked 249298944 26283302 q497 := sealed497.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary498 : Fc 24299 249561088 = 26309352 := boundary boundary497 ok497

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q498 : List (ℕ × ℕ) := [(262144,26335581)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed498 : PLift (Checked 249561088 26309352 q498) := ⟨by decide +kernel⟩

theorem ok498 : Checked 249561088 26309352 q498 := sealed498.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary499 : Fc 24299 249823232 = 26335581 := boundary boundary498 ok498

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q499 : List (ℕ × ℕ) := [(262144,26361602)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed499 : PLift (Checked 249823232 26335581 q499) := ⟨by decide +kernel⟩

theorem ok499 : Checked 249823232 26335581 q499 := sealed499.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary500 : Fc 24299 250085376 = 26361602 := boundary boundary499 ok499

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q500 : List (ℕ × ℕ) := [(169849,26378667),(262144,26387880)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed500 : PLift (Checked 250085376 26361602 q500) := ⟨by decide +kernel⟩

theorem ok500 : Checked 250085376 26361602 q500 := sealed500.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary501 : Fc 24299 250347520 = 26387880 := boundary boundary500 ok500

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q501 : List (ℕ × ℕ) := [(262144,26413971)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed501 : PLift (Checked 250347520 26387880 q501) := ⟨by decide +kernel⟩

theorem ok501 : Checked 250347520 26387880 q501 := sealed501.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary502 : Fc 24299 250609664 = 26413971 := boundary boundary501 ok501

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q502 : List (ℕ × ℕ) := [(262144,26439928)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed502 : PLift (Checked 250609664 26413971 q502) := ⟨by decide +kernel⟩

theorem ok502 : Checked 250609664 26413971 q502 := sealed502.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary503 : Fc 24299 250871808 = 26439928 := boundary boundary502 ok502

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q503 : List (ℕ × ℕ) := [(262144,26466117)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed503 : PLift (Checked 250871808 26439928 q503) := ⟨by decide +kernel⟩

theorem ok503 : Checked 250871808 26439928 q503 := sealed503.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary504 : Fc 24299 251133952 = 26466117 := boundary boundary503 ok503

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q504 : List (ℕ × ℕ) := [(262144,26492212)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed504 : PLift (Checked 251133952 26466117 q504) := ⟨by decide +kernel⟩

theorem ok504 : Checked 251133952 26466117 q504 := sealed504.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary505 : Fc 24299 251396096 = 26492212 := boundary boundary504 ok504

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q505 : List (ℕ × ℕ) := [(262144,26518322)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed505 : PLift (Checked 251396096 26492212 q505) := ⟨by decide +kernel⟩

theorem ok505 : Checked 251396096 26492212 q505 := sealed505.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary506 : Fc 24299 251658240 = 26518322 := boundary boundary505 ok505

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q506 : List (ℕ × ℕ) := [(262144,26544602)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed506 : PLift (Checked 251658240 26518322 q506) := ⟨by decide +kernel⟩

theorem ok506 : Checked 251658240 26518322 q506 := sealed506.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary507 : Fc 24299 251920384 = 26544602 := boundary boundary506 ok506

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q507 : List (ℕ × ℕ) := [(262144,26570684)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed507 : PLift (Checked 251920384 26544602 q507) := ⟨by decide +kernel⟩

theorem ok507 : Checked 251920384 26544602 q507 := sealed507.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary508 : Fc 24299 252182528 = 26570684 := boundary boundary507 ok507

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q508 : List (ℕ × ℕ) := [(262144,26596786)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed508 : PLift (Checked 252182528 26570684 q508) := ⟨by decide +kernel⟩

theorem ok508 : Checked 252182528 26570684 q508 := sealed508.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary509 : Fc 24299 252444672 = 26596786 := boundary boundary508 ok508

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q509 : List (ℕ × ℕ) := [(262144,26622803)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed509 : PLift (Checked 252444672 26596786 q509) := ⟨by decide +kernel⟩

theorem ok509 : Checked 252444672 26596786 q509 := sealed509.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary510 : Fc 24299 252706816 = 26622803 := boundary boundary509 ok509

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q510 : List (ℕ × ℕ) := [(42492,26627105),(262144,26648991)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed510 : PLift (Checked 252706816 26622803 q510) := ⟨by decide +kernel⟩

theorem ok510 : Checked 252706816 26622803 q510 := sealed510.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary511 : Fc 24299 252968960 = 26648991 := boundary boundary510 ok510

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q511 : List (ℕ × ℕ) := [(262144,26675194)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed511 : PLift (Checked 252968960 26648991 q511) := ⟨by decide +kernel⟩

theorem ok511 : Checked 252968960 26648991 q511 := sealed511.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary512 : Fc 24299 253231104 = 26675194 := boundary boundary511 ok511

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q512 : List (ℕ × ℕ) := [(262144,26701385)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed512 : PLift (Checked 253231104 26675194 q512) := ⟨by decide +kernel⟩

theorem ok512 : Checked 253231104 26675194 q512 := sealed512.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary513 : Fc 24299 253493248 = 26701385 := boundary boundary512 ok512

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q513 : List (ℕ × ℕ) := [(262144,26727414)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed513 : PLift (Checked 253493248 26701385 q513) := ⟨by decide +kernel⟩

theorem ok513 : Checked 253493248 26701385 q513 := sealed513.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary514 : Fc 24299 253755392 = 26727414 := boundary boundary513 ok513

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q514 : List (ℕ × ℕ) := [(262144,26753589)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed514 : PLift (Checked 253755392 26727414 q514) := ⟨by decide +kernel⟩

theorem ok514 : Checked 253755392 26727414 q514 := sealed514.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary515 : Fc 24299 254017536 = 26753589 := boundary boundary514 ok514

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q515 : List (ℕ × ℕ) := [(262144,26779755)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed515 : PLift (Checked 254017536 26753589 q515) := ⟨by decide +kernel⟩

theorem ok515 : Checked 254017536 26753589 q515 := sealed515.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary516 : Fc 24299 254279680 = 26779755 := boundary boundary515 ok515

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q516 : List (ℕ × ℕ) := [(262144,26805908)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed516 : PLift (Checked 254279680 26779755 q516) := ⟨by decide +kernel⟩

theorem ok516 : Checked 254279680 26779755 q516 := sealed516.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary517 : Fc 24299 254541824 = 26805908 := boundary boundary516 ok516

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q517 : List (ℕ × ℕ) := [(262144,26832168)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed517 : PLift (Checked 254541824 26805908 q517) := ⟨by decide +kernel⟩

theorem ok517 : Checked 254541824 26805908 q517 := sealed517.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary518 : Fc 24299 254803968 = 26832168 := boundary boundary517 ok517

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q518 : List (ℕ × ℕ) := [(262144,26858140)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed518 : PLift (Checked 254803968 26832168 q518) := ⟨by decide +kernel⟩

theorem ok518 : Checked 254803968 26832168 q518 := sealed518.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary519 : Fc 24299 255066112 = 26858140 := boundary boundary518 ok518

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q519 : List (ℕ × ℕ) := [(43357,26862445),(262144,26884254)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed519 : PLift (Checked 255066112 26858140 q519) := ⟨by decide +kernel⟩

theorem ok519 : Checked 255066112 26858140 q519 := sealed519.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary520 : Fc 24299 255328256 = 26884254 := boundary boundary519 ok519

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q520 : List (ℕ × ℕ) := [(262144,26910169)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed520 : PLift (Checked 255328256 26884254 q520) := ⟨by decide +kernel⟩

theorem ok520 : Checked 255328256 26884254 q520 := sealed520.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary521 : Fc 24299 255590400 = 26910169 := boundary boundary520 ok520

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q521 : List (ℕ × ℕ) := [(262144,26936285)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed521 : PLift (Checked 255590400 26910169 q521) := ⟨by decide +kernel⟩

theorem ok521 : Checked 255590400 26910169 q521 := sealed521.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary522 : Fc 24299 255852544 = 26936285 := boundary boundary521 ok521

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q522 : List (ℕ × ℕ) := [(262144,26962521)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed522 : PLift (Checked 255852544 26936285 q522) := ⟨by decide +kernel⟩

theorem ok522 : Checked 255852544 26936285 q522 := sealed522.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary523 : Fc 24299 256114688 = 26962521 := boundary boundary522 ok522

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q523 : List (ℕ × ℕ) := [(262144,26988715)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed523 : PLift (Checked 256114688 26962521 q523) := ⟨by decide +kernel⟩

theorem ok523 : Checked 256114688 26962521 q523 := sealed523.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary524 : Fc 24299 256376832 = 26988715 := boundary boundary523 ok523

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q524 : List (ℕ × ℕ) := [(262144,27014811)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed524 : PLift (Checked 256376832 26988715 q524) := ⟨by decide +kernel⟩

theorem ok524 : Checked 256376832 26988715 q524 := sealed524.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary525 : Fc 24299 256638976 = 27014811 := boundary boundary524 ok524

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q525 : List (ℕ × ℕ) := [(262144,27040931)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed525 : PLift (Checked 256638976 27014811 q525) := ⟨by decide +kernel⟩

theorem ok525 : Checked 256638976 27014811 q525 := sealed525.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary526 : Fc 24299 256901120 = 27040931 := boundary boundary525 ok525

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q526 : List (ℕ × ℕ) := [(262144,27066944)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed526 : PLift (Checked 256901120 27040931 q526) := ⟨by decide +kernel⟩

theorem ok526 : Checked 256901120 27040931 q526 := sealed526.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary527 : Fc 24299 257163264 = 27066944 := boundary boundary526 ok526

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q527 : List (ℕ × ℕ) := [(181935,27085051),(262144,27093048)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed527 : PLift (Checked 257163264 27066944 q527) := ⟨by decide +kernel⟩

theorem ok527 : Checked 257163264 27066944 q527 := sealed527.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary528 : Fc 24299 257425408 = 27093048 := boundary boundary527 ok527

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q528 : List (ℕ × ℕ) := [(262144,27119153)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed528 : PLift (Checked 257425408 27093048 q528) := ⟨by decide +kernel⟩

theorem ok528 : Checked 257425408 27093048 q528 := sealed528.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary529 : Fc 24299 257687552 = 27119153 := boundary boundary528 ok528

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q529 : List (ℕ × ℕ) := [(262144,27145251)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed529 : PLift (Checked 257687552 27119153 q529) := ⟨by decide +kernel⟩

theorem ok529 : Checked 257687552 27119153 q529 := sealed529.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary530 : Fc 24299 257949696 = 27145251 := boundary boundary529 ok529

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q530 : List (ℕ × ℕ) := [(262144,27171499)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed530 : PLift (Checked 257949696 27145251 q530) := ⟨by decide +kernel⟩

theorem ok530 : Checked 257949696 27145251 q530 := sealed530.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary531 : Fc 24299 258211840 = 27171499 := boundary boundary530 ok530

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q531 : List (ℕ × ℕ) := [(262144,27197726)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed531 : PLift (Checked 258211840 27171499 q531) := ⟨by decide +kernel⟩

theorem ok531 : Checked 258211840 27171499 q531 := sealed531.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary532 : Fc 24299 258473984 = 27197726 := boundary boundary531 ok531

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q532 : List (ℕ × ℕ) := [(262144,27223884)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed532 : PLift (Checked 258473984 27197726 q532) := ⟨by decide +kernel⟩

theorem ok532 : Checked 258473984 27197726 q532 := sealed532.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary533 : Fc 24299 258736128 = 27223884 := boundary boundary532 ok532

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q533 : List (ℕ × ℕ) := [(262144,27250104)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed533 : PLift (Checked 258736128 27223884 q533) := ⟨by decide +kernel⟩

theorem ok533 : Checked 258736128 27223884 q533 := sealed533.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary534 : Fc 24299 258998272 = 27250104 := boundary boundary533 ok533

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q534 : List (ℕ × ℕ) := [(262144,27276202)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed534 : PLift (Checked 258998272 27250104 q534) := ⟨by decide +kernel⟩

theorem ok534 : Checked 258998272 27250104 q534 := sealed534.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary535 : Fc 24299 259260416 = 27276202 := boundary boundary534 ok534

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q535 : List (ℕ × ℕ) := [(199540,27296079),(262144,27302348)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed535 : PLift (Checked 259260416 27276202 q535) := ⟨by decide +kernel⟩

theorem ok535 : Checked 259260416 27276202 q535 := sealed535.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary536 : Fc 24299 259522560 = 27302348 := boundary boundary535 ok535

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q536 : List (ℕ × ℕ) := [(262144,27328490)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed536 : PLift (Checked 259522560 27302348 q536) := ⟨by decide +kernel⟩

theorem ok536 : Checked 259522560 27302348 q536 := sealed536.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary537 : Fc 24299 259784704 = 27328490 := boundary boundary536 ok536

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q537 : List (ℕ × ℕ) := [(262144,27354660)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed537 : PLift (Checked 259784704 27328490 q537) := ⟨by decide +kernel⟩

theorem ok537 : Checked 259784704 27328490 q537 := sealed537.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary538 : Fc 24299 260046848 = 27354660 := boundary boundary537 ok537

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q538 : List (ℕ × ℕ) := [(262144,27380684)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed538 : PLift (Checked 260046848 27354660 q538) := ⟨by decide +kernel⟩

theorem ok538 : Checked 260046848 27354660 q538 := sealed538.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary539 : Fc 24299 260308992 = 27380684 := boundary boundary538 ok538

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q539 : List (ℕ × ℕ) := [(262144,27406721)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed539 : PLift (Checked 260308992 27380684 q539) := ⟨by decide +kernel⟩

theorem ok539 : Checked 260308992 27380684 q539 := sealed539.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary540 : Fc 24299 260571136 = 27406721 := boundary boundary539 ok539

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q540 : List (ℕ × ℕ) := [(262144,27432811)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed540 : PLift (Checked 260571136 27406721 q540) := ⟨by decide +kernel⟩

theorem ok540 : Checked 260571136 27406721 q540 := sealed540.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary541 : Fc 24299 260833280 = 27432811 := boundary boundary540 ok540

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q541 : List (ℕ × ℕ) := [(262144,27458939)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed541 : PLift (Checked 260833280 27432811 q541) := ⟨by decide +kernel⟩

theorem ok541 : Checked 260833280 27432811 q541 := sealed541.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary542 : Fc 24299 261095424 = 27458939 := boundary boundary541 ok541

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q542 : List (ℕ × ℕ) := [(262144,27485079)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed542 : PLift (Checked 261095424 27458939 q542) := ⟨by decide +kernel⟩

theorem ok542 : Checked 261095424 27458939 q542 := sealed542.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary543 : Fc 24299 261357568 = 27485079 := boundary boundary542 ok542

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q543 : List (ℕ × ℕ) := [(107154,27495772),(262144,27511288)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed543 : PLift (Checked 261357568 27485079 q543) := ⟨by decide +kernel⟩

theorem ok543 : Checked 261357568 27485079 q543 := sealed543.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary544 : Fc 24299 261619712 = 27511288 := boundary boundary543 ok543

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q544 : List (ℕ × ℕ) := [(262144,27537335)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed544 : PLift (Checked 261619712 27511288 q544) := ⟨by decide +kernel⟩

theorem ok544 : Checked 261619712 27511288 q544 := sealed544.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary545 : Fc 24299 261881856 = 27537335 := boundary boundary544 ok544

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q545 : List (ℕ × ℕ) := [(262144,27563447)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed545 : PLift (Checked 261881856 27537335 q545) := ⟨by decide +kernel⟩

theorem ok545 : Checked 261881856 27537335 q545 := sealed545.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary546 : Fc 24299 262144000 = 27563447 := boundary boundary545 ok545

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q546 : List (ℕ × ℕ) := [(262144,27589571)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed546 : PLift (Checked 262144000 27563447 q546) := ⟨by decide +kernel⟩

theorem ok546 : Checked 262144000 27563447 q546 := sealed546.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary547 : Fc 24299 262406144 = 27589571 := boundary boundary546 ok546

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q547 : List (ℕ × ℕ) := [(262144,27615716)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed547 : PLift (Checked 262406144 27589571 q547) := ⟨by decide +kernel⟩

theorem ok547 : Checked 262406144 27589571 q547 := sealed547.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary548 : Fc 24299 262668288 = 27615716 := boundary boundary547 ok547

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q548 : List (ℕ × ℕ) := [(262144,27641682)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed548 : PLift (Checked 262668288 27615716 q548) := ⟨by decide +kernel⟩

theorem ok548 : Checked 262668288 27615716 q548 := sealed548.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary549 : Fc 24299 262930432 = 27641682 := boundary boundary548 ok548

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q549 : List (ℕ × ℕ) := [(262144,27667820)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed549 : PLift (Checked 262930432 27641682 q549) := ⟨by decide +kernel⟩

theorem ok549 : Checked 262930432 27641682 q549 := sealed549.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary550 : Fc 24299 263192576 = 27667820 := boundary boundary549 ok549

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q550 : List (ℕ × ℕ) := [(169229,27684764),(262144,27694046)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed550 : PLift (Checked 263192576 27667820 q550) := ⟨by decide +kernel⟩

theorem ok550 : Checked 263192576 27667820 q550 := sealed550.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary551 : Fc 24299 263454720 = 27694046 := boundary boundary550 ok550

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q551 : List (ℕ × ℕ) := [(262144,27720146)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed551 : PLift (Checked 263454720 27694046 q551) := ⟨by decide +kernel⟩

theorem ok551 : Checked 263454720 27694046 q551 := sealed551.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary552 : Fc 24299 263716864 = 27720146 := boundary boundary551 ok551

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q552 : List (ℕ × ℕ) := [(262144,27746287)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed552 : PLift (Checked 263716864 27720146 q552) := ⟨by decide +kernel⟩

theorem ok552 : Checked 263716864 27720146 q552 := sealed552.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary553 : Fc 24299 263979008 = 27746287 := boundary boundary552 ok552

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q553 : List (ℕ × ℕ) := [(262144,27772459)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed553 : PLift (Checked 263979008 27746287 q553) := ⟨by decide +kernel⟩

theorem ok553 : Checked 263979008 27746287 q553 := sealed553.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary554 : Fc 24299 264241152 = 27772459 := boundary boundary553 ok553

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q554 : List (ℕ × ℕ) := [(262144,27798567)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed554 : PLift (Checked 264241152 27772459 q554) := ⟨by decide +kernel⟩

theorem ok554 : Checked 264241152 27772459 q554 := sealed554.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary555 : Fc 24299 264503296 = 27798567 := boundary boundary554 ok554

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q555 : List (ℕ × ℕ) := [(262144,27824598)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed555 : PLift (Checked 264503296 27798567 q555) := ⟨by decide +kernel⟩

theorem ok555 : Checked 264503296 27798567 q555 := sealed555.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary556 : Fc 24299 264765440 = 27824598 := boundary boundary555 ok555

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q556 : List (ℕ × ℕ) := [(262144,27850861)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed556 : PLift (Checked 264765440 27824598 q556) := ⟨by decide +kernel⟩

theorem ok556 : Checked 264765440 27824598 q556 := sealed556.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary557 : Fc 24299 265027584 = 27850861 := boundary boundary556 ok556

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q557 : List (ℕ × ℕ) := [(129645,27863723),(262144,27876901)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed557 : PLift (Checked 265027584 27850861 q557) := ⟨by decide +kernel⟩

theorem ok557 : Checked 265027584 27850861 q557 := sealed557.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary558 : Fc 24299 265289728 = 27876901 := boundary boundary557 ok557

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q558 : List (ℕ × ℕ) := [(262144,27902869)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed558 : PLift (Checked 265289728 27876901 q558) := ⟨by decide +kernel⟩

theorem ok558 : Checked 265289728 27876901 q558 := sealed558.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary559 : Fc 24299 265551872 = 27902869 := boundary boundary558 ok558

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q559 : List (ℕ × ℕ) := [(262144,27928973)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed559 : PLift (Checked 265551872 27902869 q559) := ⟨by decide +kernel⟩

theorem ok559 : Checked 265551872 27902869 q559 := sealed559.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary560 : Fc 24299 265814016 = 27928973 := boundary boundary559 ok559

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q560 : List (ℕ × ℕ) := [(262144,27955103)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed560 : PLift (Checked 265814016 27928973 q560) := ⟨by decide +kernel⟩

theorem ok560 : Checked 265814016 27928973 q560 := sealed560.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary561 : Fc 24299 266076160 = 27955103 := boundary boundary560 ok560

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q561 : List (ℕ × ℕ) := [(262144,27981150)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed561 : PLift (Checked 266076160 27955103 q561) := ⟨by decide +kernel⟩

theorem ok561 : Checked 266076160 27955103 q561 := sealed561.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary562 : Fc 24299 266338304 = 27981150 := boundary boundary561 ok561

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q562 : List (ℕ × ℕ) := [(262144,28007280)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed562 : PLift (Checked 266338304 27981150 q562) := ⟨by decide +kernel⟩

theorem ok562 : Checked 266338304 27981150 q562 := sealed562.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary563 : Fc 24299 266600448 = 28007280 := boundary boundary562 ok562

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q563 : List (ℕ × ℕ) := [(256892,28032802),(262144,28033300)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed563 : PLift (Checked 266600448 28007280 q563) := ⟨by decide +kernel⟩

theorem ok563 : Checked 266600448 28007280 q563 := sealed563.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary564 : Fc 24299 266862592 = 28033300 := boundary boundary563 ok563

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q564 : List (ℕ × ℕ) := [(262144,28059398)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed564 : PLift (Checked 266862592 28033300 q564) := ⟨by decide +kernel⟩

theorem ok564 : Checked 266862592 28033300 q564 := sealed564.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary565 : Fc 24299 267124736 = 28059398 := boundary boundary564 ok564

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q565 : List (ℕ × ℕ) := [(262144,28085502)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed565 : PLift (Checked 267124736 28059398 q565) := ⟨by decide +kernel⟩

theorem ok565 : Checked 267124736 28059398 q565 := sealed565.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary566 : Fc 24299 267386880 = 28085502 := boundary boundary565 ok565

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q566 : List (ℕ × ℕ) := [(262144,28111741)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed566 : PLift (Checked 267386880 28085502 q566) := ⟨by decide +kernel⟩

theorem ok566 : Checked 267386880 28085502 q566 := sealed566.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary567 : Fc 24299 267649024 = 28111741 := boundary boundary566 ok566

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q567 : List (ℕ × ℕ) := [(262144,28137771)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed567 : PLift (Checked 267649024 28111741 q567) := ⟨by decide +kernel⟩

theorem ok567 : Checked 267649024 28111741 q567 := sealed567.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary568 : Fc 24299 267911168 = 28137771 := boundary boundary567 ok567

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q568 : List (ℕ × ℕ) := [(262144,28163971)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed568 : PLift (Checked 267911168 28137771 q568) := ⟨by decide +kernel⟩

theorem ok568 : Checked 267911168 28137771 q568 := sealed568.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary569 : Fc 24299 268173312 = 28163971 := boundary boundary568 ok568

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q569 : List (ℕ × ℕ) := [(262144,28190051)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed569 : PLift (Checked 268173312 28163971 q569) := ⟨by decide +kernel⟩

theorem ok569 : Checked 268173312 28163971 q569 := sealed569.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary570 : Fc 24299 268435456 = 28190051 := boundary boundary569 ok569

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q570 : List (ℕ × ℕ) := [(28134,28192873),(262144,28216123)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed570 : PLift (Checked 268435456 28190051 q570) := ⟨by decide +kernel⟩

theorem ok570 : Checked 268435456 28190051 q570 := sealed570.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary571 : Fc 24299 268697600 = 28216123 := boundary boundary570 ok570

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q571 : List (ℕ × ℕ) := [(262144,28242262)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed571 : PLift (Checked 268697600 28216123 q571) := ⟨by decide +kernel⟩

theorem ok571 : Checked 268697600 28216123 q571 := sealed571.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary572 : Fc 24299 268959744 = 28242262 := boundary boundary571 ok571

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q572 : List (ℕ × ℕ) := [(262144,28268230)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed572 : PLift (Checked 268959744 28242262 q572) := ⟨by decide +kernel⟩

theorem ok572 : Checked 268959744 28242262 q572 := sealed572.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary573 : Fc 24299 269221888 = 28268230 := boundary boundary572 ok572

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q573 : List (ℕ × ℕ) := [(262144,28294287)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed573 : PLift (Checked 269221888 28268230 q573) := ⟨by decide +kernel⟩

theorem ok573 : Checked 269221888 28268230 q573 := sealed573.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary574 : Fc 24299 269484032 = 28294287 := boundary boundary573 ok573

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q574 : List (ℕ × ℕ) := [(262144,28320488)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed574 : PLift (Checked 269484032 28294287 q574) := ⟨by decide +kernel⟩

theorem ok574 : Checked 269484032 28294287 q574 := sealed574.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary575 : Fc 24299 269746176 = 28320488 := boundary boundary574 ok574

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q575 : List (ℕ × ℕ) := [(238089,28344140),(262144,28346480)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed575 : PLift (Checked 269746176 28320488 q575) := ⟨by decide +kernel⟩

theorem ok575 : Checked 269746176 28320488 q575 := sealed575.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary576 : Fc 24299 270008320 = 28346480 := boundary boundary575 ok575

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q576 : List (ℕ × ℕ) := [(262144,28372560)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed576 : PLift (Checked 270008320 28346480 q576) := ⟨by decide +kernel⟩

theorem ok576 : Checked 270008320 28346480 q576 := sealed576.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary577 : Fc 24299 270270464 = 28372560 := boundary boundary576 ok576

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q577 : List (ℕ × ℕ) := [(262144,28398697)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed577 : PLift (Checked 270270464 28372560 q577) := ⟨by decide +kernel⟩

theorem ok577 : Checked 270270464 28372560 q577 := sealed577.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary578 : Fc 24299 270532608 = 28398697 := boundary boundary577 ok577

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q578 : List (ℕ × ℕ) := [(262144,28424702)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed578 : PLift (Checked 270532608 28398697 q578) := ⟨by decide +kernel⟩

theorem ok578 : Checked 270532608 28398697 q578 := sealed578.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary579 : Fc 24299 270794752 = 28424702 := boundary boundary578 ok578

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q579 : List (ℕ × ℕ) := [(262144,28450697)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed579 : PLift (Checked 270794752 28424702 q579) := ⟨by decide +kernel⟩

theorem ok579 : Checked 270794752 28424702 q579 := sealed579.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary580 : Fc 24299 271056896 = 28450697 := boundary boundary579 ok579

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q580 : List (ℕ × ℕ) := [(262144,28476711)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed580 : PLift (Checked 271056896 28450697 q580) := ⟨by decide +kernel⟩

theorem ok580 : Checked 271056896 28450697 q580 := sealed580.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary581 : Fc 24299 271319040 = 28476711 := boundary boundary580 ok580

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q581 : List (ℕ × ℕ) := [(102261,28486880),(262144,28502773)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed581 : PLift (Checked 271319040 28476711 q581) := ⟨by decide +kernel⟩

theorem ok581 : Checked 271319040 28476711 q581 := sealed581.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary582 : Fc 24299 271581184 = 28502773 := boundary boundary581 ok581

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q582 : List (ℕ × ℕ) := [(262144,28528756)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed582 : PLift (Checked 271581184 28502773 q582) := ⟨by decide +kernel⟩

theorem ok582 : Checked 271581184 28502773 q582 := sealed582.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary583 : Fc 24299 271843328 = 28528756 := boundary boundary582 ok582

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q583 : List (ℕ × ℕ) := [(262144,28554812)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed583 : PLift (Checked 271843328 28528756 q583) := ⟨by decide +kernel⟩

theorem ok583 : Checked 271843328 28528756 q583 := sealed583.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary584 : Fc 24299 272105472 = 28554812 := boundary boundary583 ok583

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q584 : List (ℕ × ℕ) := [(262144,28580766)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed584 : PLift (Checked 272105472 28554812 q584) := ⟨by decide +kernel⟩

theorem ok584 : Checked 272105472 28554812 q584 := sealed584.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary585 : Fc 24299 272367616 = 28580766 := boundary boundary584 ok584

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q585 : List (ℕ × ℕ) := [(262144,28606880)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed585 : PLift (Checked 272367616 28580766 q585) := ⟨by decide +kernel⟩

theorem ok585 : Checked 272367616 28580766 q585 := sealed585.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary586 : Fc 24299 272629760 = 28606880 := boundary boundary585 ok585

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q586 : List (ℕ × ℕ) := [(147571,28621503),(262144,28632992)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed586 : PLift (Checked 272629760 28606880 q586) := ⟨by decide +kernel⟩

theorem ok586 : Checked 272629760 28606880 q586 := sealed586.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary587 : Fc 24299 272891904 = 28632992 := boundary boundary586 ok586

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q587 : List (ℕ × ℕ) := [(262144,28658998)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed587 : PLift (Checked 272891904 28632992 q587) := ⟨by decide +kernel⟩

theorem ok587 : Checked 272891904 28632992 q587 := sealed587.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary588 : Fc 24299 273154048 = 28658998 := boundary boundary587 ok587

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q588 : List (ℕ × ℕ) := [(262144,28684945)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed588 : PLift (Checked 273154048 28658998 q588) := ⟨by decide +kernel⟩

theorem ok588 : Checked 273154048 28658998 q588 := sealed588.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary589 : Fc 24299 273416192 = 28684945 := boundary boundary588 ok588

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q589 : List (ℕ × ℕ) := [(262144,28711194)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed589 : PLift (Checked 273416192 28684945 q589) := ⟨by decide +kernel⟩

theorem ok589 : Checked 273416192 28684945 q589 := sealed589.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary590 : Fc 24299 273678336 = 28711194 := boundary boundary589 ok589

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q590 : List (ℕ × ℕ) := [(262144,28737254)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed590 : PLift (Checked 273678336 28711194 q590) := ⟨by decide +kernel⟩

theorem ok590 : Checked 273678336 28711194 q590 := sealed590.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary591 : Fc 24299 273940480 = 28737254 := boundary boundary590 ok590

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q591 : List (ℕ × ℕ) := [(115770,28748793),(262144,28763340)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed591 : PLift (Checked 273940480 28737254 q591) := ⟨by decide +kernel⟩

theorem ok591 : Checked 273940480 28737254 q591 := sealed591.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary592 : Fc 24299 274202624 = 28763340 := boundary boundary591 ok591

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q592 : List (ℕ × ℕ) := [(262144,28789393)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed592 : PLift (Checked 274202624 28763340 q592) := ⟨by decide +kernel⟩

theorem ok592 : Checked 274202624 28763340 q592 := sealed592.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary593 : Fc 24299 274464768 = 28789393 := boundary boundary592 ok592

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q593 : List (ℕ × ℕ) := [(262144,28815456)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed593 : PLift (Checked 274464768 28789393 q593) := ⟨by decide +kernel⟩

theorem ok593 : Checked 274464768 28789393 q593 := sealed593.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary594 : Fc 24299 274726912 = 28815456 := boundary boundary593 ok593

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q594 : List (ℕ × ℕ) := [(262144,28841572)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed594 : PLift (Checked 274726912 28815456 q594) := ⟨by decide +kernel⟩

theorem ok594 : Checked 274726912 28815456 q594 := sealed594.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary595 : Fc 24299 274989056 = 28841572 := boundary boundary594 ok594

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q595 : List (ℕ × ℕ) := [(262144,28867720)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed595 : PLift (Checked 274989056 28841572 q595) := ⟨by decide +kernel⟩

theorem ok595 : Checked 274989056 28841572 q595 := sealed595.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary596 : Fc 24299 275251200 = 28867720 := boundary boundary595 ok595

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q596 : List (ℕ × ℕ) := [(14305,28869152),(262144,28893859)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed596 : PLift (Checked 275251200 28867720 q596) := ⟨by decide +kernel⟩

theorem ok596 : Checked 275251200 28867720 q596 := sealed596.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary597 : Fc 24299 275513344 = 28893859 := boundary boundary596 ok596

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q597 : List (ℕ × ℕ) := [(262144,28919875)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed597 : PLift (Checked 275513344 28893859 q597) := ⟨by decide +kernel⟩

theorem ok597 : Checked 275513344 28893859 q597 := sealed597.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary598 : Fc 24299 275775488 = 28919875 := boundary boundary597 ok597

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q598 : List (ℕ × ℕ) := [(262144,28945992)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed598 : PLift (Checked 275775488 28919875 q598) := ⟨by decide +kernel⟩

theorem ok598 : Checked 275775488 28919875 q598 := sealed598.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary599 : Fc 24299 276037632 = 28945992 := boundary boundary598 ok598

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q599 : List (ℕ × ℕ) := [(262144,28972080)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed599 : PLift (Checked 276037632 28945992 q599) := ⟨by decide +kernel⟩

theorem ok599 : Checked 276037632 28945992 q599 := sealed599.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary600 : Fc 24299 276299776 = 28972080 := boundary boundary599 ok599

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q600 : List (ℕ × ℕ) := [(109139,28982951),(262144,28998242)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed600 : PLift (Checked 276299776 28972080 q600) := ⟨by decide +kernel⟩

theorem ok600 : Checked 276299776 28972080 q600 := sealed600.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary601 : Fc 24299 276561920 = 28998242 := boundary boundary600 ok600

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q601 : List (ℕ × ℕ) := [(262144,29024290)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed601 : PLift (Checked 276561920 28998242 q601) := ⟨by decide +kernel⟩

theorem ok601 : Checked 276561920 28998242 q601 := sealed601.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary602 : Fc 24299 276824064 = 29024290 := boundary boundary601 ok601

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q602 : List (ℕ × ℕ) := [(262144,29050328)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed602 : PLift (Checked 276824064 29024290 q602) := ⟨by decide +kernel⟩

theorem ok602 : Checked 276824064 29024290 q602 := sealed602.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary603 : Fc 24299 277086208 = 29050328 := boundary boundary602 ok602

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q603 : List (ℕ × ℕ) := [(262144,29076196)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed603 : PLift (Checked 277086208 29050328 q603) := ⟨by decide +kernel⟩

theorem ok603 : Checked 277086208 29050328 q603 := sealed603.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary604 : Fc 24299 277348352 = 29076196 := boundary boundary603 ok603

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q604 : List (ℕ × ℕ) := [(141654,29090274),(262144,29102364)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed604 : PLift (Checked 277348352 29076196 q604) := ⟨by decide +kernel⟩

theorem ok604 : Checked 277348352 29076196 q604 := sealed604.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary605 : Fc 24299 277610496 = 29102364 := boundary boundary604 ok604

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q605 : List (ℕ × ℕ) := [(262144,29128314)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed605 : PLift (Checked 277610496 29102364 q605) := ⟨by decide +kernel⟩

theorem ok605 : Checked 277610496 29102364 q605 := sealed605.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary606 : Fc 24299 277872640 = 29128314 := boundary boundary605 ok605

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q606 : List (ℕ × ℕ) := [(262144,29154328)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed606 : PLift (Checked 277872640 29128314 q606) := ⟨by decide +kernel⟩

theorem ok606 : Checked 277872640 29128314 q606 := sealed606.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary607 : Fc 24299 278134784 = 29154328 := boundary boundary606 ok606

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q607 : List (ℕ × ℕ) := [(262144,29180367)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed607 : PLift (Checked 278134784 29154328 q607) := ⟨by decide +kernel⟩

theorem ok607 : Checked 278134784 29154328 q607 := sealed607.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary608 : Fc 24299 278396928 = 29180367 := boundary boundary607 ok607

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q608 : List (ℕ × ℕ) := [(112646,29191500),(262144,29206428)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed608 : PLift (Checked 278396928 29180367 q608) := ⟨by decide +kernel⟩

theorem ok608 : Checked 278396928 29180367 q608 := sealed608.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary609 : Fc 24299 278659072 = 29206428 := boundary boundary608 ok608

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q609 : List (ℕ × ℕ) := [(262144,29232368)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed609 : PLift (Checked 278659072 29206428 q609) := ⟨by decide +kernel⟩

theorem ok609 : Checked 278659072 29206428 q609 := sealed609.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary610 : Fc 24299 278921216 = 29232368 := boundary boundary609 ok609

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q610 : List (ℕ × ℕ) := [(262144,29258483)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed610 : PLift (Checked 278921216 29232368 q610) := ⟨by decide +kernel⟩

theorem ok610 : Checked 278921216 29232368 q610 := sealed610.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary611 : Fc 24299 279183360 = 29258483 := boundary boundary610 ok610

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q611 : List (ℕ × ℕ) := [(262144,29284526)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed611 : PLift (Checked 279183360 29258483 q611) := ⟨by decide +kernel⟩

theorem ok611 : Checked 279183360 29258483 q611 := sealed611.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary612 : Fc 24299 279445504 = 29284526 := boundary boundary611 ok611

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q612 : List (ℕ × ℕ) := [(25717,29287090),(262144,29310462)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed612 : PLift (Checked 279445504 29284526 q612) := ⟨by decide +kernel⟩

theorem ok612 : Checked 279445504 29284526 q612 := sealed612.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary613 : Fc 24299 279707648 = 29310462 := boundary boundary612 ok612

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q613 : List (ℕ × ℕ) := [(262144,29336480)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed613 : PLift (Checked 279707648 29310462 q613) := ⟨by decide +kernel⟩

theorem ok613 : Checked 279707648 29310462 q613 := sealed613.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary614 : Fc 24299 279969792 = 29336480 := boundary boundary613 ok613

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q614 : List (ℕ × ℕ) := [(262144,29362519)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed614 : PLift (Checked 279969792 29336480 q614) := ⟨by decide +kernel⟩

theorem ok614 : Checked 279969792 29336480 q614 := sealed614.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary615 : Fc 24299 280231936 = 29362519 := boundary boundary614 ok614

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q615 : List (ℕ × ℕ) := [(147390,29377179),(262144,29388517)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed615 : PLift (Checked 280231936 29362519 q615) := ⟨by decide +kernel⟩

theorem ok615 : Checked 280231936 29362519 q615 := sealed615.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary616 : Fc 24299 280494080 = 29388517 := boundary boundary615 ok615

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q616 : List (ℕ × ℕ) := [(262144,29414419)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed616 : PLift (Checked 280494080 29388517 q616) := ⟨by decide +kernel⟩

theorem ok616 : Checked 280494080 29388517 q616 := sealed616.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary617 : Fc 24299 280756224 = 29414419 := boundary boundary616 ok616

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q617 : List (ℕ × ℕ) := [(262144,29440594)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed617 : PLift (Checked 280756224 29414419 q617) := ⟨by decide +kernel⟩

theorem ok617 : Checked 280756224 29414419 q617 := sealed617.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary618 : Fc 24299 281018368 = 29440594 := boundary boundary617 ok617

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q618 : List (ℕ × ℕ) := [(216804,29462189),(262144,29466708)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed618 : PLift (Checked 281018368 29440594 q618) := ⟨by decide +kernel⟩

theorem ok618 : Checked 281018368 29440594 q618 := sealed618.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary619 : Fc 24299 281280512 = 29466708 := boundary boundary618 ok618

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q619 : List (ℕ × ℕ) := [(262144,29492684)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed619 : PLift (Checked 281280512 29466708 q619) := ⟨by decide +kernel⟩

theorem ok619 : Checked 281280512 29466708 q619 := sealed619.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary620 : Fc 24299 281542656 = 29492684 := boundary boundary619 ok619

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q620 : List (ℕ × ℕ) := [(262144,29518640)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed620 : PLift (Checked 281542656 29492684 q620) := ⟨by decide +kernel⟩

theorem ok620 : Checked 281542656 29492684 q620 := sealed620.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary621 : Fc 24299 281804800 = 29518640 := boundary boundary620 ok620

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q621 : List (ℕ × ℕ) := [(237967,29542326),(262144,29544723)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed621 : PLift (Checked 281804800 29518640 q621) := ⟨by decide +kernel⟩

theorem ok621 : Checked 281804800 29518640 q621 := sealed621.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary622 : Fc 24299 282066944 = 29544723 := boundary boundary621 ok621

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q622 : List (ℕ × ℕ) := [(262144,29570636)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed622 : PLift (Checked 282066944 29544723 q622) := ⟨by decide +kernel⟩

theorem ok622 : Checked 282066944 29544723 q622 := sealed622.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary623 : Fc 24299 282329088 = 29570636 := boundary boundary622 ok622

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q623 : List (ℕ × ℕ) := [(262144,29596712)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed623 : PLift (Checked 282329088 29570636 q623) := ⟨by decide +kernel⟩

theorem ok623 : Checked 282329088 29570636 q623 := sealed623.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary624 : Fc 24299 282591232 = 29596712 := boundary boundary623 ok623

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q624 : List (ℕ × ℕ) := [(212836,29617767),(262144,29622647)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed624 : PLift (Checked 282591232 29596712 q624) := ⟨by decide +kernel⟩

theorem ok624 : Checked 282591232 29596712 q624 := sealed624.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary625 : Fc 24299 282853376 = 29622647 := boundary boundary624 ok624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q625 : List (ℕ × ℕ) := [(262144,29648694)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed625 : PLift (Checked 282853376 29622647 q625) := ⟨by decide +kernel⟩

theorem ok625 : Checked 282853376 29622647 q625 := sealed625.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary626 : Fc 24299 283115520 = 29648694 := boundary boundary625 ok625

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q626 : List (ℕ × ℕ) := [(262144,29674733)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed626 : PLift (Checked 283115520 29648694 q626) := ⟨by decide +kernel⟩

theorem ok626 : Checked 283115520 29648694 q626 := sealed626.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary627 : Fc 24299 283377664 = 29674733 := boundary boundary626 ok626

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q627 : List (ℕ × ℕ) := [(143094,29688920),(262144,29700675)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed627 : PLift (Checked 283377664 29674733 q627) := ⟨by decide +kernel⟩

theorem ok627 : Checked 283377664 29674733 q627 := sealed627.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary628 : Fc 24299 283639808 = 29700675 := boundary boundary627 ok627

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q628 : List (ℕ × ℕ) := [(262144,29726736)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed628 : PLift (Checked 283639808 29700675 q628) := ⟨by decide +kernel⟩

theorem ok628 : Checked 283639808 29700675 q628 := sealed628.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary629 : Fc 24299 283901952 = 29726736 := boundary boundary628 ok628

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q629 : List (ℕ × ℕ) := [(262144,29752806)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed629 : PLift (Checked 283901952 29726736 q629) := ⟨by decide +kernel⟩

theorem ok629 : Checked 283901952 29726736 q629 := sealed629.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary630 : Fc 24299 284164096 = 29752806 := boundary boundary629 ok629

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q630 : List (ℕ × ℕ) := [(32615,29755993),(262144,29778723)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed630 : PLift (Checked 284164096 29752806 q630) := ⟨by decide +kernel⟩

theorem ok630 : Checked 284164096 29752806 q630 := sealed630.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary631 : Fc 24299 284426240 = 29778723 := boundary boundary630 ok630

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q631 : List (ℕ × ℕ) := [(262144,29804764)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed631 : PLift (Checked 284426240 29778723 q631) := ⟨by decide +kernel⟩

theorem ok631 : Checked 284426240 29778723 q631 := sealed631.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary632 : Fc 24299 284688384 = 29804764 := boundary boundary631 ok631

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q632 : List (ℕ × ℕ) := [(145521,29819218),(262144,29830682)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed632 : PLift (Checked 284688384 29804764 q632) := ⟨by decide +kernel⟩

theorem ok632 : Checked 284688384 29804764 q632 := sealed632.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary633 : Fc 24299 284950528 = 29830682 := boundary boundary632 ok632

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q633 : List (ℕ × ℕ) := [(262144,29856702)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed633 : PLift (Checked 284950528 29830682 q633) := ⟨by decide +kernel⟩

theorem ok633 : Checked 284950528 29830682 q633 := sealed633.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary634 : Fc 24299 285212672 = 29856702 := boundary boundary633 ok633

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q634 : List (ℕ × ℕ) := [(221870,29878629),(262144,29882651)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed634 : PLift (Checked 285212672 29856702 q634) := ⟨by decide +kernel⟩

theorem ok634 : Checked 285212672 29856702 q634 := sealed634.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary635 : Fc 24299 285474816 = 29882651 := boundary boundary634 ok634

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q635 : List (ℕ × ℕ) := [(262144,29908605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed635 : PLift (Checked 285474816 29882651 q635) := ⟨by decide +kernel⟩

theorem ok635 : Checked 285474816 29882651 q635 := sealed635.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary636 : Fc 24299 285736960 = 29908605 := boundary boundary635 ok635

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q636 : List (ℕ × ℕ) := [(261987,29934603),(262144,29934614)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed636 : PLift (Checked 285736960 29908605 q636) := ⟨by decide +kernel⟩

theorem ok636 : Checked 285736960 29908605 q636 := sealed636.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary637 : Fc 24299 285999104 = 29934614 := boundary boundary636 ok636

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q637 : List (ℕ × ℕ) := [(262144,29960709)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed637 : PLift (Checked 285999104 29934614 q637) := ⟨by decide +kernel⟩

theorem ok637 : Checked 285999104 29934614 q637 := sealed637.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary638 : Fc 24299 286261248 = 29960709 := boundary boundary637 ok637

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q638 : List (ℕ × ℕ) := [(262144,29986734)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed638 : PLift (Checked 286261248 29960709 q638) := ⟨by decide +kernel⟩

theorem ok638 : Checked 286261248 29960709 q638 := sealed638.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary639 : Fc 24299 286523392 = 29986734 := boundary boundary638 ok638

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q639 : List (ℕ × ℕ) := [(7308,29987462),(262144,30012798)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed639 : PLift (Checked 286523392 29986734 q639) := ⟨by decide +kernel⟩

theorem ok639 : Checked 286523392 29986734 q639 := sealed639.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary640 : Fc 24299 286785536 = 30012798 := boundary boundary639 ok639

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q640 : List (ℕ × ℕ) := [(247324,30037296),(262144,30038743)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed640 : PLift (Checked 286785536 30012798 q640) := ⟨by decide +kernel⟩

theorem ok640 : Checked 286785536 30012798 q640 := sealed640.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary641 : Fc 24299 287047680 = 30038743 := boundary boundary640 ok640

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q641 : List (ℕ × ℕ) := [(262144,30064613)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed641 : PLift (Checked 287047680 30038743 q641) := ⟨by decide +kernel⟩

theorem ok641 : Checked 287047680 30038743 q641 := sealed641.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary642 : Fc 24299 287309824 = 30064613 := boundary boundary641 ok641

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q642 : List (ℕ × ℕ) := [(196459,30084238),(262144,30090709)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed642 : PLift (Checked 287309824 30064613 q642) := ⟨by decide +kernel⟩

theorem ok642 : Checked 287309824 30064613 q642 := sealed642.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary643 : Fc 24299 287571968 = 30090709 := boundary boundary642 ok642

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q643 : List (ℕ × ℕ) := [(262144,30116681)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed643 : PLift (Checked 287571968 30090709 q643) := ⟨by decide +kernel⟩

theorem ok643 : Checked 287571968 30090709 q643 := sealed643.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary644 : Fc 24299 287834112 = 30116681 := boundary boundary643 ok643

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q644 : List (ℕ × ℕ) := [(118120,30128383),(262144,30142601)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed644 : PLift (Checked 287834112 30116681 q644) := ⟨by decide +kernel⟩

theorem ok644 : Checked 287834112 30116681 q644 := sealed644.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary645 : Fc 24299 288096256 = 30142601 := boundary boundary644 ok644

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q645 : List (ℕ × ℕ) := [(262144,30168701)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed645 : PLift (Checked 288096256 30142601 q645) := ⟨by decide +kernel⟩

theorem ok645 : Checked 288096256 30142601 q645 := sealed645.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary646 : Fc 24299 288358400 = 30168701 := boundary boundary645 ok645

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q646 : List (ℕ × ℕ) := [(13210,30170060),(262144,30194727)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed646 : PLift (Checked 288358400 30168701 q646) := ⟨by decide +kernel⟩

theorem ok646 : Checked 288358400 30168701 q646 := sealed646.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary647 : Fc 24299 288620544 = 30194727 := boundary boundary646 ok646

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q647 : List (ℕ × ℕ) := [(146997,30209289),(262144,30220718)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed647 : PLift (Checked 288620544 30194727 q647) := ⟨by decide +kernel⟩

theorem ok647 : Checked 288620544 30194727 q647 := sealed647.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary648 : Fc 24299 288882688 = 30220718 := boundary boundary647 ok647

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q648 : List (ℕ × ℕ) := [(257529,30246151),(262144,30246635)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed648 : PLift (Checked 288882688 30220718 q648) := ⟨by decide +kernel⟩

theorem ok648 : Checked 288882688 30220718 q648 := sealed648.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary649 : Fc 24299 289144832 = 30246635 := boundary boundary648 ok648

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q649 : List (ℕ × ℕ) := [(262144,30272568)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed649 : PLift (Checked 289144832 30246635 q649) := ⟨by decide +kernel⟩

theorem ok649 : Checked 289144832 30246635 q649 := sealed649.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary650 : Fc 24299 289406976 = 30272568 := boundary boundary649 ok649

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q650 : List (ℕ × ℕ) := [(83430,30280850),(262144,30298665)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed650 : PLift (Checked 289406976 30272568 q650) := ⟨by decide +kernel⟩

theorem ok650 : Checked 289406976 30272568 q650 := sealed650.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary651 : Fc 24299 289669120 = 30298665 := boundary boundary650 ok650

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q651 : List (ℕ × ℕ) := [(150926,30313651),(262144,30324645)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed651 : PLift (Checked 289669120 30298665 q651) := ⟨by decide +kernel⟩

theorem ok651 : Checked 289669120 30298665 q651 := sealed651.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary652 : Fc 24299 289931264 = 30324645 := boundary boundary651 ok651

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q652 : List (ℕ × ℕ) := [(200392,30344458),(262144,30350612)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed652 : PLift (Checked 289931264 30324645 q652) := ⟨by decide +kernel⟩

theorem ok652 : Checked 289931264 30324645 q652 := sealed652.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary653 : Fc 24299 290193408 = 30350612 := boundary boundary652 ok652

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q653 : List (ℕ × ℕ) := [(230914,30373577),(262144,30376631)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed653 : PLift (Checked 290193408 30350612 q653) := ⟨by decide +kernel⟩

theorem ok653 : Checked 290193408 30350612 q653 := sealed653.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary654 : Fc 24299 290455552 = 30376631 := boundary boundary653 ok653

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q654 : List (ℕ × ℕ) := [(245401,30400808),(262144,30402498)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed654 : PLift (Checked 290455552 30376631 q654) := ⟨by decide +kernel⟩

theorem ok654 : Checked 290455552 30376631 q654 := sealed654.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary655 : Fc 24299 290717696 = 30402498 := boundary boundary654 ok654

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q655 : List (ℕ × ℕ) := [(241951,30426533),(262144,30428508)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed655 : PLift (Checked 290717696 30402498 q655) := ⟨by decide +kernel⟩

theorem ok655 : Checked 290717696 30402498 q655 := sealed655.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary656 : Fc 24299 290979840 = 30428508 := boundary boundary655 ok655

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q656 : List (ℕ × ℕ) := [(224195,30450764),(262144,30454533)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed656 : PLift (Checked 290979840 30428508 q656) := ⟨by decide +kernel⟩

theorem ok656 : Checked 290979840 30428508 q656 := sealed656.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary657 : Fc 24299 291241984 = 30454533 := boundary boundary656 ok656

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q657 : List (ℕ × ℕ) := [(192245,30473651),(262144,30480639)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed657 : PLift (Checked 291241984 30454533 q657) := ⟨by decide +kernel⟩

theorem ok657 : Checked 291241984 30454533 q657 := sealed657.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary658 : Fc 24299 291504128 = 30480639 := boundary boundary657 ok657

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q658 : List (ℕ × ℕ) := [(147528,30495204),(262144,30506711)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed658 : PLift (Checked 291504128 30480639 q658) := ⟨by decide +kernel⟩

theorem ok658 : Checked 291504128 30480639 q658 := sealed658.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary659 : Fc 24299 291766272 = 30506711 := boundary boundary658 ok658

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q659 : List (ℕ × ℕ) := [(90137,30515645),(262144,30532631)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed659 : PLift (Checked 291766272 30506711 q659) := ⟨by decide +kernel⟩

theorem ok659 : Checked 291766272 30506711 q659 := sealed659.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary660 : Fc 24299 292028416 = 30532631 := boundary boundary659 ok659

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q660 : List (ℕ × ℕ) := [(22183,30534789),(204051,30552692),(262144,30558459)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed660 : PLift (Checked 292028416 30532631 q660) := ⟨by decide +kernel⟩

theorem ok660 : Checked 292028416 30532631 q660 := sealed660.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary661 : Fc 24299 292290560 = 30558459 := boundary boundary660 ok660

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q661 : List (ℕ × ℕ) := [(111985,30569641),(262144,30584422)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed661 : PLift (Checked 292290560 30558459 q661) := ⟨by decide +kernel⟩

theorem ok661 : Checked 292290560 30558459 q661 := sealed661.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary662 : Fc 24299 292552704 = 30584422 := boundary boundary661 ok661

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q662 : List (ℕ × ℕ) := [(10857,30585472),(161251,30600338),(262144,30610435)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed662 : PLift (Checked 292552704 30584422 q662) := ⟨by decide +kernel⟩

theorem ok662 : Checked 292552704 30584422 q662 := sealed662.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary663 : Fc 24299 292814848 = 30610435 := boundary boundary662 ok662

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q663 : List (ℕ × ℕ) := [(40334,30614459),(174484,30627635),(262144,30636199)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed663 : PLift (Checked 292814848 30610435 q663) := ⟨by decide +kernel⟩

theorem ok663 : Checked 292814848 30610435 q663 := sealed663.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary664 : Fc 24299 293076992 = 30636199 := boundary boundary663 ok663

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q664 : List (ℕ × ℕ) := [(37512,30639952),(154523,30651541),(262144,30662321)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed664 : PLift (Checked 293076992 30636199 q664) := ⟨by decide +kernel⟩

theorem ok664 : Checked 293076992 30636199 q664 := sealed664.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary665 : Fc 24299 293339136 = 30662321 := boundary boundary664 ok664

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q665 : List (ℕ × ℕ) := [(2475,30662563),(107184,30672916),(205537,30682621),(262144,30688210)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed665 : PLift (Checked 293339136 30662321 q665) := ⟨by decide +kernel⟩

theorem ok665 : Checked 293339136 30662321 q665 := sealed665.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary666 : Fc 24299 293601280 = 30688210 := boundary boundary665 ok665

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q666 : List (ℕ × ℕ) := [(35591,30691698),(121822,30700292),(203465,30708417),(262144,30714176)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed666 : PLift (Checked 293601280 30688210 q666) := ⟨by decide +kernel⟩

theorem ok666 : Checked 293601280 30688210 q666 := sealed666.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary667 : Fc 24299 293863424 = 30714176 := boundary boundary666 ok666

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q667 : List (ℕ × ℕ) := [(18509,30716000),(90547,30723159),(158558,30729790),(221552,30736042),(262144,30739969)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed667 : PLift (Checked 293863424 30714176 q667) := ⟨by decide +kernel⟩

theorem ok667 : Checked 293863424 30714176 q667 := sealed667.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary668 : Fc 24299 294125568 = 30739969 := boundary boundary667 ok667

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q668 : List (ℕ × ℕ) := [(18802,30741905),(74501,30747435),(127036,30752648),(176559,30757459),(222264,30761943),(262144,30765890)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed668 : PLift (Checked 294125568 30739969 q668) := ⟨by decide +kernel⟩

theorem ok668 : Checked 294125568 30739969 q668 := sealed668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary669 : Fc 24299 294387712 = 30765890 := boundary boundary668 ok668

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q669 : List (ℕ × ℕ) := [(2718,30766158),(42760,30770146),(80646,30773949),(116775,30777576),(151231,30780985),(183617,30784213),(214283,30787306),(243666,30790232),(262144,30792023)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed669 : PLift (Checked 294387712 30765890 q669) := ⟨by decide +kernel⟩

theorem ok669 : Checked 294387712 30765890 q669 := sealed669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary670 : Fc 24299 294649856 = 30792023 := boundary boundary669 ok669

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q670 : List (ℕ × ℕ) := [(9319,30792989),(35511,30795543),(59774,30797979),(82916,30800282),(104794,30802430),(125200,30804443),(144324,30806373),(162659,30808150),(179540,30809827),(195472,30811413),(210539,30812913),(224789,30814314),(238098,30815656),(250847,30816904),(262144,30818062)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed670 : PLift (Checked 294649856 30792023 q670) := ⟨by decide +kernel⟩

theorem ok670 : Checked 294649856 30792023 q670 := sealed670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary671 : Fc 24299 294912000 = 30818062 := boundary boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q671 : List (ℕ × ℕ) := [(559,30818117),(12083,30819267),(23008,30820373),(33515,30821418),(43442,30822405),(52819,30823330),(61606,30824219),(70052,30825029),(77747,30825819),(85252,30826565),(92339,30827305),(99369,30827977),(105753,30828604),(111709,30829180),(117181,30829727),(122378,30830248),(127327,30830743),(132030,30831214),(136504,30831663),(140770,30832052),(144465,30832414),(147904,30832777),(151353,30833101),(154431,30833411),(157376,30833703),(160150,30833979),(162772,30834225),(165109,30834460),(167341,30834682),(169450,30834903),(171550,30835115),(173564,30835311),(175426,30835503),(177250,30835675),(178884,30835832),(180375,30835981),(181791,30836122),(183130,30836263),(184470,30836393),(185705,30836511),(186826,30836613),(187795,30836705),(188669,30836797),(189543,30836891),(190436,30836982),(191300,30837074),(192174,30837164),(193029,30837253),(193875,30837339),(194692,30837416),(195423,30837490),(196126,30837569),(196877,30837645),(197599,30837718),(198292,30837789),(198967,30837847),(199518,30837908),(200097,30837959),(200582,30838002),(200990,30838046),(201408,30838092),(201845,30838130),(202206,30838168),(202567,30838202),(202890,30838231),(203166,30838254),(203384,30838277),(203603,30838300),(203821,30838319),(204002,30838342),(204220,30838361),(204401,30838375),(204534,30838390),(204676,30838408),(204847,30838422),(204980,30838439),(205142,30838453),(205275,30838470),(205436,30838485),(205579,30838503),(205750,30838522),(205930,30838535),(206054,30838544),(206139,30838552),(206215,30838559),(206282,30838567),(206358,30838580),(206481,30838589),(206567,30838598),(206652,30838602),(206690,30838605),(206719,30838608),(206747,30838610),(206766,30838611),(262144,30844105)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed671 : PLift (Checked 294912000 30818062 q671) := ⟨by decide +kernel⟩

theorem ok671 : Checked 294912000 30818062 q671 := sealed671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary672 : Fc 24299 295174144 = 30844105 := boundary boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank21 : Nat.primeCounting' 249968471 = 13677714 := point 203691 13675015 boundary22 ok22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank22 : Nat.primeCounting' 264129228 = 14408830 := point 206182 14406131 boundary49 ok49

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank23 : Nat.primeCounting' 278020432 = 15124318 := point 73896 15121619 boundary76 ok76

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank24 : Nat.primeCounting' 291614704 = 15822332 := point 55288 15819633 boundary102 ok102

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank25 : Nat.primeCounting' 304876970 = 16502082 := point 132821 16499383 boundary127 ok127

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank26 : Nat.primeCounting' 317792220 = 17162633 := point 36846 17159934 boundary152 ok152

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank27 : Nat.primeCounting' 330342689 = 17802763 := point 20624 17800064 boundary176 ok176

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank28 : Nat.primeCounting' 342505159 = 18422341 := point 72547 18419642 boundary199 ok199

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank29 : Nat.primeCounting' 354277141 = 19020822 := point 191370 19018123 boundary221 ok221

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank30 : Nat.primeCounting' 365648280 = 19597848 := point 109772 19595149 boundary243 ok243

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank31 : Nat.primeCounting' 376611774 = 20153525 := point 86495 20150826 boundary264 ok264

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank32 : Nat.primeCounting' 387169637 = 20688089 := point 122546 20685390 boundary284 ok284

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank33 : Nat.primeCounting' 397326353 = 21201147 := point 220168 21198448 boundary303 ok303

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank34 : Nat.primeCounting' 407074455 = 21693350 := point 113483 21690651 boundary322 ok322

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank35 : Nat.primeCounting' 416426312 = 22164709 := point 70820 22162010 boundary340 ok340

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank36 : Nat.primeCounting' 425382133 = 22615749 := point 92282 22613050 boundary357 ok357

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank37 : Nat.primeCounting' 433951893 = 23046538 := point 182858 23043839 boundary373 ok373

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank38 : Nat.primeCounting' 442136884 = 23458127 := point 81050 23455428 boundary389 ok389

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank39 : Nat.primeCounting' 449957075 = 23850869 := point 58985 23848170 boundary404 ok404

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank40 : Nat.primeCounting' 457419173 = 24225229 := point 120018 24222530 boundary418 ok418

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank41 : Nat.primeCounting' 464532013 = 24581784 := point 6422 24579085 boundary432 ok432

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank42 : Nat.primeCounting' 471306558 = 24921257 := point 247967 24918558 boundary444 ok444

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank43 : Nat.primeCounting' 477756545 = 25243930 := point 65088 25241231 boundary457 ok457

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank44 : Nat.primeCounting' 483887332 = 25550752 := point 246898 25548053 boundary468 ok468

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank45 : Nat.primeCounting' 489716950 = 25842137 := point 15979 25839438 boundary480 ok480

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank46 : Nat.primeCounting' 495253265 = 26118831 := point 162696 26116132 boundary490 ok490

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank47 : Nat.primeCounting' 500510451 = 26381366 := point 169849 26378667 boundary500 ok500

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank48 : Nat.primeCounting' 505498616 = 26629804 := point 42492 26627105 boundary510 ok510

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank49 : Nat.primeCounting' 510218938 = 26865144 := point 43357 26862445 boundary519 ok519

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank50 : Nat.primeCounting' 514690398 = 27087750 := point 181935 27085051 boundary527 ok527

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank51 : Nat.primeCounting' 518919912 = 27298778 := point 199540 27296079 boundary535 ok535

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank52 : Nat.primeCounting' 522929444 = 27498471 := point 107154 27495772 boundary543 ok543

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank53 : Nat.primeCounting' 526723611 = 27687463 := point 169229 27684764 boundary550 ok550

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank54 : Nat.primeCounting' 530314459 = 27866422 := point 129645 27863723 boundary557 ok557

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank55 : Nat.primeCounting' 533714680 = 28035501 := point 256892 28032802 boundary563 ok563

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank56 : Nat.primeCounting' 536927181 = 28195572 := point 28134 28192873 boundary570 ok570

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank57 : Nat.primeCounting' 539968530 = 28346839 := point 238089 28344140 boundary575 ok575

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank58 : Nat.primeCounting' 542842603 = 28489579 := point 102261 28486880 boundary581 ok581

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank59 : Nat.primeCounting' 545554663 = 28624202 := point 147571 28621503 boundary586 ok586

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank60 : Nat.primeCounting' 548112500 = 28751492 := point 115770 28748793 boundary591 ok591

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank61 : Nat.primeCounting' 550531010 = 28871851 := point 14305 28869152 boundary596 ok596

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank62 : Nat.primeCounting' 552817831 = 28985650 := point 109139 28982951 boundary600 ok600

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank63 : Nat.primeCounting' 554980012 = 29092973 := point 141654 29090274 boundary604 ok604

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank64 : Nat.primeCounting' 557019149 = 29194199 := point 112646 29191500 boundary608 ok608

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank65 : Nat.primeCounting' 558942443 = 29289789 := point 25717 29287090 boundary612 ok612

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank66 : Nat.primeCounting' 560758653 = 29379878 := point 147390 29377179 boundary615 ok615

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank67 : Nat.primeCounting' 562470344 = 29464888 := point 216804 29462189 boundary618 ok618

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank68 : Nat.primeCounting' 564085534 = 29545025 := point 237967 29542326 boundary621 ok621

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank69 : Nat.primeCounting' 565608137 = 29620466 := point 212836 29617767 boundary624 ok624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank70 : Nat.primeCounting' 567041516 = 29691619 := point 143094 29688920 boundary627 ok627

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank71 : Nat.primeCounting' 568393423 = 29758692 := point 32615 29755993 boundary630 ok630

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank72 : Nat.primeCounting' 569667810 = 29821917 := point 145521 29819218 boundary632 ok632

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank73 : Nat.primeCounting' 570869085 = 29881328 := point 221870 29878629 boundary634 ok634

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank74 : Nat.primeCounting' 571997894 = 29937302 := point 261987 29934603 boundary636 ok636

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank75 : Nat.primeCounting' 573061400 = 29990161 := point 7308 29987462 boundary639 ok639

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank76 : Nat.primeCounting' 574065721 = 30039995 := point 247324 30037296 boundary640 ok640

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank77 : Nat.primeCounting' 575012567 = 30086937 := point 196459 30084238 boundary642 ok642

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank78 : Nat.primeCounting' 575904465 = 30131082 := point 118120 30128383 boundary644 ok644

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank79 : Nat.primeCounting' 576743220 = 30172759 := point 13210 30170060 boundary646 ok646

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank80 : Nat.primeCounting' 577535083 = 30211988 := point 146997 30209289 boundary647 ok647

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank81 : Nat.primeCounting' 578280434 = 30248850 := point 257529 30246151 boundary648 ok648

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank82 : Nat.primeCounting' 578980812 = 30283549 := point 83430 30280850 boundary650 ok650

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank83 : Nat.primeCounting' 579640093 = 30316350 := point 150926 30313651 boundary651 ok651

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank84 : Nat.primeCounting' 580263312 = 30347157 := point 200392 30344458 boundary652 ok652

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank85 : Nat.primeCounting' 580848645 = 30376276 := point 230914 30373577 boundary653 ok653

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank86 : Nat.primeCounting' 581401906 = 30403507 := point 245401 30400808 boundary654 ok654

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank87 : Nat.primeCounting' 581919295 = 30429232 := point 241951 30426533 boundary655 ok655

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank88 : Nat.primeCounting' 582408070 = 30453463 := point 224195 30450764 boundary656 ok656

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank89 : Nat.primeCounting' 582868459 = 30476350 := point 192245 30473651 boundary657 ok657

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank90 : Nat.primeCounting' 583303312 = 30497903 := point 147528 30495204 boundary658 ok658

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank91 : Nat.primeCounting' 583712819 = 30518344 := point 90137 30515645 boundary659 ok659

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank92 : Nat.primeCounting' 584101198 = 30537488 := point 22183 30534789 boundary660 ok660

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank93 : Nat.primeCounting' 584464934 = 30555391 := point 204051 30552692 boundary660 ok660

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank94 : Nat.primeCounting' 584805091 = 30572340 := point 111985 30569641 boundary661 ok661

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank95 : Nat.primeCounting' 585127122 = 30588171 := point 10857 30585472 boundary662 ok662

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank96 : Nat.primeCounting' 585427911 = 30603037 := point 161251 30600338 boundary662 ok662

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank97 : Nat.primeCounting' 585710365 = 30617158 := point 40334 30614459 boundary663 ok663

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank98 : Nat.primeCounting' 585978664 = 30630334 := point 174484 30627635 boundary663 ok663

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank99 : Nat.primeCounting' 586229008 = 30642651 := point 37512 30639952 boundary664 ok664

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank100 : Nat.primeCounting' 586463031 = 30654240 := point 154523 30651541 boundary664 ok664

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank101 : Nat.primeCounting' 586683222 = 30665262 := point 2475 30662563 boundary665 ok665

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank102 : Nat.primeCounting' 586892640 = 30675615 := point 107184 30672916 boundary665 ok665

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank103 : Nat.primeCounting' 587089347 = 30685320 := point 205537 30682621 boundary665 ok665

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank104 : Nat.primeCounting' 587273742 = 30694397 := point 35591 30691698 boundary666 ok666

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank105 : Nat.primeCounting' 587446205 = 30702991 := point 121822 30700292 boundary666 ok666

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank106 : Nat.primeCounting' 587609491 = 30711116 := point 203465 30708417 boundary666 ok666

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank107 : Nat.primeCounting' 587763866 = 30718699 := point 18509 30716000 boundary667 ok667

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank108 : Nat.primeCounting' 587907943 = 30725858 := point 90547 30723159 boundary667 ok667

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank109 : Nat.primeCounting' 588043964 = 30732489 := point 158558 30729790 boundary667 ok667

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank110 : Nat.primeCounting' 588169953 = 30738741 := point 221552 30736042 boundary667 ok667

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank111 : Nat.primeCounting' 588288741 = 30744604 := point 18802 30741905 boundary668 ok668

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank112 : Nat.primeCounting' 588400138 = 30750134 := point 74501 30747435 boundary668 ok668

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank113 : Nat.primeCounting' 588505208 = 30755347 := point 127036 30752648 boundary668 ok668

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank114 : Nat.primeCounting' 588604255 = 30760158 := point 176559 30757459 boundary668 ok668

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank115 : Nat.primeCounting' 588695664 = 30764642 := point 222264 30761943 boundary668 ok668

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank116 : Nat.primeCounting' 588780860 = 30768857 := point 2718 30766158 boundary669 ok669

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank117 : Nat.primeCounting' 588860945 = 30772845 := point 42760 30770146 boundary669 ok669

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank118 : Nat.primeCounting' 588936717 = 30776648 := point 80646 30773949 boundary669 ok669

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank119 : Nat.primeCounting' 589008974 = 30780275 := point 116775 30777576 boundary669 ok669

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank120 : Nat.primeCounting' 589077887 = 30783684 := point 151231 30780985 boundary669 ok669

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank121 : Nat.primeCounting' 589142658 = 30786912 := point 183617 30784213 boundary669 ok669

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank122 : Nat.primeCounting' 589203990 = 30790005 := point 214283 30787306 boundary669 ok669

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank123 : Nat.primeCounting' 589262757 = 30792931 := point 243666 30790232 boundary669 ok669

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank124 : Nat.primeCounting' 589318351 = 30795688 := point 9319 30792989 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank125 : Nat.primeCounting' 589370734 = 30798242 := point 35511 30795543 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank126 : Nat.primeCounting' 589419260 = 30800678 := point 59774 30797979 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank127 : Nat.primeCounting' 589465544 = 30802981 := point 82916 30800282 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank128 : Nat.primeCounting' 589509301 = 30805129 := point 104794 30802430 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank129 : Nat.primeCounting' 589550113 = 30807142 := point 125200 30804443 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank130 : Nat.primeCounting' 589588360 = 30809072 := point 144324 30806373 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank131 : Nat.primeCounting' 589625030 = 30810849 := point 162659 30808150 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank132 : Nat.primeCounting' 589658793 = 30812526 := point 179540 30809827 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank133 : Nat.primeCounting' 589690656 = 30814112 := point 195472 30811413 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank134 : Nat.primeCounting' 589720790 = 30815612 := point 210539 30812913 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank135 : Nat.primeCounting' 589749290 = 30817013 := point 224789 30814314 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank136 : Nat.primeCounting' 589775909 = 30818355 := point 238098 30815656 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank137 : Nat.primeCounting' 589801407 = 30819603 := point 250847 30816904 boundary670 ok670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank138 : Nat.primeCounting' 589825119 = 30820816 := point 559 30818117 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank139 : Nat.primeCounting' 589848166 = 30821966 := point 12083 30819267 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank140 : Nat.primeCounting' 589870016 = 30823072 := point 23008 30820373 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank141 : Nat.primeCounting' 589891030 = 30824117 := point 33515 30821418 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank142 : Nat.primeCounting' 589910885 = 30825104 := point 43442 30822405 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank143 : Nat.primeCounting' 589929638 = 30826029 := point 52819 30823330 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank144 : Nat.primeCounting' 589947213 = 30826918 := point 61606 30824219 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank145 : Nat.primeCounting' 589964104 = 30827728 := point 70052 30825029 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank146 : Nat.primeCounting' 589979494 = 30828518 := point 77747 30825819 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank147 : Nat.primeCounting' 589994504 = 30829264 := point 85252 30826565 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank148 : Nat.primeCounting' 590008678 = 30830004 := point 92339 30827305 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank149 : Nat.primeCounting' 590022738 = 30830676 := point 99369 30827977 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank150 : Nat.primeCounting' 590035506 = 30831303 := point 105753 30828604 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank151 : Nat.primeCounting' 590047419 = 30831879 := point 111709 30829180 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank152 : Nat.primeCounting' 590058363 = 30832426 := point 117181 30829727 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank153 : Nat.primeCounting' 590068756 = 30832947 := point 122378 30830248 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank154 : Nat.primeCounting' 590078655 = 30833442 := point 127327 30830743 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank155 : Nat.primeCounting' 590088060 = 30833913 := point 132030 30831214 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank156 : Nat.primeCounting' 590097009 = 30834362 := point 136504 30831663 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank157 : Nat.primeCounting' 590105540 = 30834751 := point 140770 30832052 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank158 : Nat.primeCounting' 590112931 = 30835113 := point 144465 30832414 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank159 : Nat.primeCounting' 590119809 = 30835476 := point 147904 30832777 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank160 : Nat.primeCounting' 590126706 = 30835800 := point 151353 30833101 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank161 : Nat.primeCounting' 590132862 = 30836110 := point 154431 30833411 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank162 : Nat.primeCounting' 590138752 = 30836402 := point 157376 30833703 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank163 : Nat.primeCounting' 590144300 = 30836678 := point 160150 30833979 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank164 : Nat.primeCounting' 590149544 = 30836924 := point 162772 30834225 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank165 : Nat.primeCounting' 590154218 = 30837159 := point 165109 30834460 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank166 : Nat.primeCounting' 590158683 = 30837381 := point 167341 30834682 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank167 : Nat.primeCounting' 590162901 = 30837602 := point 169450 30834903 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank168 : Nat.primeCounting' 590167100 = 30837814 := point 171550 30835115 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank169 : Nat.primeCounting' 590171128 = 30838010 := point 173564 30835311 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank170 : Nat.primeCounting' 590174852 = 30838202 := point 175426 30835503 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank171 : Nat.primeCounting' 590178500 = 30838374 := point 177250 30835675 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank172 : Nat.primeCounting' 590181768 = 30838531 := point 178884 30835832 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank173 : Nat.primeCounting' 590184751 = 30838680 := point 180375 30835981 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank174 : Nat.primeCounting' 590187582 = 30838821 := point 181791 30836122 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank175 : Nat.primeCounting' 590190261 = 30838962 := point 183130 30836263 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank176 : Nat.primeCounting' 590192940 = 30839092 := point 184470 30836393 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank177 : Nat.primeCounting' 590195410 = 30839210 := point 185705 30836511 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank178 : Nat.primeCounting' 590197652 = 30839312 := point 186826 30836613 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank179 : Nat.primeCounting' 590199590 = 30839404 := point 187795 30836705 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank180 : Nat.primeCounting' 590201338 = 30839496 := point 188669 30836797 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank181 : Nat.primeCounting' 590203086 = 30839590 := point 189543 30836891 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank182 : Nat.primeCounting' 590204872 = 30839681 := point 190436 30836982 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank183 : Nat.primeCounting' 590206601 = 30839773 := point 191300 30837074 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank184 : Nat.primeCounting' 590208349 = 30839863 := point 192174 30837164 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank185 : Nat.primeCounting' 590210059 = 30839952 := point 193029 30837253 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank186 : Nat.primeCounting' 590211750 = 30840038 := point 193875 30837339 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank187 : Nat.primeCounting' 590213384 = 30840115 := point 194692 30837416 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank188 : Nat.primeCounting' 590214847 = 30840189 := point 195423 30837490 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank189 : Nat.primeCounting' 590216253 = 30840268 := point 196126 30837569 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank190 : Nat.primeCounting' 590217754 = 30840344 := point 196877 30837645 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank191 : Nat.primeCounting' 590219198 = 30840417 := point 197599 30837718 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank192 : Nat.primeCounting' 590220585 = 30840488 := point 198292 30837789 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank193 : Nat.primeCounting' 590221934 = 30840546 := point 198967 30837847 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank194 : Nat.primeCounting' 590223036 = 30840607 := point 199518 30837908 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank195 : Nat.primeCounting' 590224195 = 30840658 := point 200097 30837959 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank196 : Nat.primeCounting' 590225164 = 30840701 := point 200582 30838002 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank197 : Nat.primeCounting' 590225981 = 30840745 := point 200990 30838046 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank198 : Nat.primeCounting' 590226817 = 30840791 := point 201408 30838092 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank199 : Nat.primeCounting' 590227691 = 30840829 := point 201845 30838130 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank200 : Nat.primeCounting' 590228413 = 30840867 := point 202206 30838168 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank201 : Nat.primeCounting' 590229135 = 30840901 := point 202567 30838202 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank202 : Nat.primeCounting' 590229781 = 30840930 := point 202890 30838231 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank203 : Nat.primeCounting' 590230332 = 30840953 := point 203166 30838254 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank204 : Nat.primeCounting' 590230769 = 30840976 := point 203384 30838277 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank205 : Nat.primeCounting' 590231206 = 30840999 := point 203603 30838300 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank206 : Nat.primeCounting' 590231643 = 30841018 := point 203821 30838319 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank207 : Nat.primeCounting' 590232004 = 30841041 := point 204002 30838342 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank208 : Nat.primeCounting' 590232441 = 30841060 := point 204220 30838361 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank209 : Nat.primeCounting' 590232802 = 30841074 := point 204401 30838375 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank210 : Nat.primeCounting' 590233068 = 30841089 := point 204534 30838390 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank211 : Nat.primeCounting' 590233353 = 30841107 := point 204676 30838408 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank212 : Nat.primeCounting' 590233695 = 30841121 := point 204847 30838422 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank213 : Nat.primeCounting' 590233961 = 30841138 := point 204980 30838439 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank214 : Nat.primeCounting' 590234284 = 30841152 := point 205142 30838453 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank215 : Nat.primeCounting' 590234550 = 30841169 := point 205275 30838470 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank216 : Nat.primeCounting' 590234873 = 30841184 := point 205436 30838485 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank217 : Nat.primeCounting' 590235158 = 30841202 := point 205579 30838503 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank218 : Nat.primeCounting' 590235500 = 30841221 := point 205750 30838522 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank219 : Nat.primeCounting' 590235861 = 30841234 := point 205930 30838535 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank220 : Nat.primeCounting' 590236108 = 30841243 := point 206054 30838544 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank221 : Nat.primeCounting' 590236279 = 30841251 := point 206139 30838552 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank222 : Nat.primeCounting' 590236431 = 30841258 := point 206215 30838559 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank223 : Nat.primeCounting' 590236564 = 30841266 := point 206282 30838567 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank224 : Nat.primeCounting' 590236716 = 30841279 := point 206358 30838580 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank225 : Nat.primeCounting' 590236963 = 30841288 := point 206481 30838589 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank226 : Nat.primeCounting' 590237134 = 30841297 := point 206567 30838598 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank227 : Nat.primeCounting' 590237305 = 30841301 := point 206652 30838602 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank228 : Nat.primeCounting' 590237381 = 30841304 := point 206690 30838605 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank229 : Nat.primeCounting' 590237438 = 30841307 := point 206719 30838608 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank230 : Nat.primeCounting' 590237495 = 30841309 := point 206747 30838610 boundary671 ok671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank231 : Nat.primeCounting' 590237533 = 30841310 := point 206766 30838611 boundary671 ok671

open W854.Forward

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values19 : List ℕ := [299763,661410,1080450,1553168,2075726,2643825,3253330,3899842,4578711,5285243,6014968,6763131,7525341,8297560,9075281,9855485,10634314,11408567,12175328,12932412,13677715,14408831,15124319,15822333,16502083,17162634,17802764,18422342,19020823,19597849,20153526,20688090,21201148,21693351,22164710,22615750,23046539,23458128,23850870,24225230,24581785,24921258,25243931,25550753,25842138,26118832,26381367,26629805,26865145,27087751,27298779,27498472,27687464,27866423,28035502,28195573,28346840,28489580,28624203,28751493,28871852,28985651,29092974,29194200,29289790,29379879,29464889,29545026,29620467,29691620,29758693,29821918,29881329,29937303,29990162,30039996,30086938,30131083,30172760,30211989,30248851,30283550,30316351,30347158,30376277,30403508,30429233,30453464,30476351,30497904,30518345,30537489,30555392,30572341,30588172,30603038,30617159,30630335,30642652,30654241,30665263,30675616,30685321,30694398,30702992,30711117,30718700,30725859,30732490,30738742,30744605,30750135,30755348,30760159,30764643,30768858,30772846,30776649,30780276,30783685,30786913,30790006,30792932,30795689,30798243,30800679,30802982,30805130,30807143,30809073,30810850,30812527,30814113,30815613,30817014,30818356,30819604,30820817,30821967,30823073,30824118,30825105,30826030,30826919,30827729,30828519,30829265,30830005,30830677,30831304,30831880,30832427,30832948,30833443,30833914,30834363,30834752,30835114,30835477,30835801,30836111,30836403,30836679,30836925,30837160,30837382,30837603,30837815,30838011,30838203,30838375,30838532,30838681,30838822,30838963,30839093,30839211,30839313,30839405,30839497,30839591,30839682,30839774,30839864,30839953,30840039,30840116,30840190,30840269,30840345,30840418,30840489,30840547,30840608,30840659,30840702,30840746,30840792,30840830,30840868,30840902,30840931,30840954,30840977,30841000,30841019,30841042,30841061,30841075,30841090,30841108,30841122,30841139,30841153,30841170,30841185,30841203,30841222,30841235,30841244,30841252,30841259,30841267,30841280,30841289,30841298,30841302,30841305,30841308,30841310,30841311]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ranks19 : List (ℕ × ℕ) := [(4252662,299762),(9948140,661409),(16819433,1080449),(24781193,1553167),(33762835,2075725),(43691437,2643824),(54485318,3253329),(66065913,3899841),(78349641,4578710),(91248152,5285242),(104672260,6014967),(118537035,6763130),(132752132,7525340),(147234122,8297559),(161906283,9075280),(176682982,9855484),(191506858,10634313),(206304609,11408566),(221015416,12175327),(235583875,12932411),(249968471,13677714),(264129228,14408830),(278020432,15124318),(291614704,15822332),(304876970,16502082),(317792220,17162633),(330342689,17802763),(342505159,18422341),(354277141,19020822),(365648280,19597848),(376611774,20153525),(387169637,20688089),(397326353,21201147),(407074455,21693350),(416426312,22164709),(425382133,22615749),(433951893,23046538),(442136884,23458127),(449957075,23850869),(457419173,24225229),(464532013,24581784),(471306558,24921257),(477756545,25243930),(483887332,25550752),(489716950,25842137),(495253265,26118831),(500510451,26381366),(505498616,26629804),(510218938,26865144),(514690398,27087750),(518919912,27298778),(522929444,27498471),(526723611,27687463),(530314459,27866422),(533714680,28035501),(536927181,28195572),(539968530,28346839),(542842603,28489579),(545554663,28624202),(548112500,28751492),(550531010,28871851),(552817831,28985650),(554980012,29092973),(557019149,29194199),(558942443,29289789),(560758653,29379878),(562470344,29464888),(564085534,29545025),(565608137,29620466),(567041516,29691619),(568393423,29758692),(569667810,29821917),(570869085,29881328),(571997894,29937302),(573061400,29990161),(574065721,30039995),(575012567,30086937),(575904465,30131082),(576743220,30172759),(577535083,30211988),(578280434,30248850),(578980812,30283549),(579640093,30316350),(580263312,30347157),(580848645,30376276),(581401906,30403507),(581919295,30429232),(582408070,30453463),(582868459,30476350),(583303312,30497903),(583712819,30518344),(584101198,30537488),(584464934,30555391),(584805091,30572340),(585127122,30588171),(585427911,30603037),(585710365,30617158),(585978664,30630334),(586229008,30642651),(586463031,30654240),(586683222,30665262),(586892640,30675615),(587089347,30685320),(587273742,30694397),(587446205,30702991),(587609491,30711116),(587763866,30718699),(587907943,30725858),(588043964,30732489),(588169953,30738741),(588288741,30744604),(588400138,30750134),(588505208,30755347),(588604255,30760158),(588695664,30764642),(588780860,30768857),(588860945,30772845),(588936717,30776648),(589008974,30780275),(589077887,30783684),(589142658,30786912),(589203990,30790005),(589262757,30792931),(589318351,30795688),(589370734,30798242),(589419260,30800678),(589465544,30802981),(589509301,30805129),(589550113,30807142),(589588360,30809072),(589625030,30810849),(589658793,30812526),(589690656,30814112),(589720790,30815612),(589749290,30817013),(589775909,30818355),(589801407,30819603),(589825119,30820816),(589848166,30821966),(589870016,30823072),(589891030,30824117),(589910885,30825104),(589929638,30826029),(589947213,30826918),(589964104,30827728),(589979494,30828518),(589994504,30829264),(590008678,30830004),(590022738,30830676),(590035506,30831303),(590047419,30831879),(590058363,30832426),(590068756,30832947),(590078655,30833442),(590088060,30833913),(590097009,30834362),(590105540,30834751),(590112931,30835113),(590119809,30835476),(590126706,30835800),(590132862,30836110),(590138752,30836402),(590144300,30836678),(590149544,30836924),(590154218,30837159),(590158683,30837381),(590162901,30837602),(590167100,30837814),(590171128,30838010),(590174852,30838202),(590178500,30838374),(590181768,30838531),(590184751,30838680),(590187582,30838821),(590190261,30838962),(590192940,30839092),(590195410,30839210),(590197652,30839312),(590199590,30839404),(590201338,30839496),(590203086,30839590),(590204872,30839681),(590206601,30839773),(590208349,30839863),(590210059,30839952),(590211750,30840038),(590213384,30840115),(590214847,30840189),(590216253,30840268),(590217754,30840344),(590219198,30840417),(590220585,30840488),(590221934,30840546),(590223036,30840607),(590224195,30840658),(590225164,30840701),(590225981,30840745),(590226817,30840791),(590227691,30840829),(590228413,30840867),(590229135,30840901),(590229781,30840930),(590230332,30840953),(590230769,30840976),(590231206,30840999),(590231643,30841018),(590232004,30841041),(590232441,30841060),(590232802,30841074),(590233068,30841089),(590233353,30841107),(590233695,30841121),(590233961,30841138),(590234284,30841152),(590234550,30841169),(590234873,30841184),(590235158,30841202),(590235500,30841221),(590235861,30841234),(590236108,30841243),(590236279,30841251),(590236431,30841258),(590236564,30841266),(590236716,30841279),(590236963,30841288),(590237134,30841297),(590237305,30841301),(590237381,30841304),(590237438,30841307),(590237495,30841309),(590237533,30841310)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked19 : AllRanks ranks19 :=
  ⟨rank1.ge, rank2.ge, rank3.ge, rank4.ge, rank5.ge, rank6.ge, rank7.ge, rank8.ge, rank9.ge, rank10.ge, rank11.ge, rank12.ge, rank13.ge, rank14.ge, rank15.ge, rank16.ge, rank17.ge, rank18.ge, rank19.ge, rank20.ge, rank21.ge, rank22.ge, rank23.ge, rank24.ge, rank25.ge, rank26.ge, rank27.ge, rank28.ge, rank29.ge, rank30.ge, rank31.ge, rank32.ge, rank33.ge, rank34.ge, rank35.ge, rank36.ge, rank37.ge, rank38.ge, rank39.ge, rank40.ge, rank41.ge, rank42.ge, rank43.ge, rank44.ge, rank45.ge, rank46.ge, rank47.ge, rank48.ge, rank49.ge, rank50.ge, rank51.ge, rank52.ge, rank53.ge, rank54.ge, rank55.ge, rank56.ge, rank57.ge, rank58.ge, rank59.ge, rank60.ge, rank61.ge, rank62.ge, rank63.ge, rank64.ge, rank65.ge, rank66.ge, rank67.ge, rank68.ge, rank69.ge, rank70.ge, rank71.ge, rank72.ge, rank73.ge, rank74.ge, rank75.ge, rank76.ge, rank77.ge, rank78.ge, rank79.ge, rank80.ge, rank81.ge, rank82.ge, rank83.ge, rank84.ge, rank85.ge, rank86.ge, rank87.ge, rank88.ge, rank89.ge, rank90.ge, rank91.ge, rank92.ge, rank93.ge, rank94.ge, rank95.ge, rank96.ge, rank97.ge, rank98.ge, rank99.ge, rank100.ge, rank101.ge, rank102.ge, rank103.ge, rank104.ge, rank105.ge, rank106.ge, rank107.ge, rank108.ge, rank109.ge, rank110.ge, rank111.ge, rank112.ge, rank113.ge, rank114.ge, rank115.ge, rank116.ge, rank117.ge, rank118.ge, rank119.ge, rank120.ge, rank121.ge, rank122.ge, rank123.ge, rank124.ge, rank125.ge, rank126.ge, rank127.ge, rank128.ge, rank129.ge, rank130.ge, rank131.ge, rank132.ge, rank133.ge, rank134.ge, rank135.ge, rank136.ge, rank137.ge, rank138.ge, rank139.ge, rank140.ge, rank141.ge, rank142.ge, rank143.ge, rank144.ge, rank145.ge, rank146.ge, rank147.ge, rank148.ge, rank149.ge, rank150.ge, rank151.ge, rank152.ge, rank153.ge, rank154.ge, rank155.ge, rank156.ge, rank157.ge, rank158.ge, rank159.ge, rank160.ge, rank161.ge, rank162.ge, rank163.ge, rank164.ge, rank165.ge, rank166.ge, rank167.ge, rank168.ge, rank169.ge, rank170.ge, rank171.ge, rank172.ge, rank173.ge, rank174.ge, rank175.ge, rank176.ge, rank177.ge, rank178.ge, rank179.ge, rank180.ge, rank181.ge, rank182.ge, rank183.ge, rank184.ge, rank185.ge, rank186.ge, rank187.ge, rank188.ge, rank189.ge, rank190.ge, rank191.ge, rank192.ge, rank193.ge, rank194.ge, rank195.ge, rank196.ge, rank197.ge, rank198.ge, rank199.ge, rank200.ge, rank201.ge, rank202.ge, rank203.ge, rank204.ge, rank205.ge, rank206.ge, rank207.ge, rank208.ge, rank209.ge, rank210.ge, rank211.ge, rank212.ge, rank213.ge, rank214.ge, rank215.ge, rank216.ge, rank217.ge, rank218.ge, rank219.ge, rank220.ge, rank221.ge, rank222.ge, rank223.ge, rank224.ge, rank225.ge, rank226.ge, rank227.ge, rank228.ge, rank229.ge, rank230.ge, rank231.ge, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope19 : 30841311 ≤ (step 19)^[850] 1 :=
  certifiedRanks values19 ranks19 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (allRanks_sound checked19)

end W854.LastRank19

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1.H1 := W854.LastRank19.slope19
