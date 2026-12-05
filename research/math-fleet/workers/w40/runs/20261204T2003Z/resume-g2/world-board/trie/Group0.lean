import TrieCheckpoint
namespace W40TrieGroup0
open W40PackedBoard W40SharedWorlds W40SharedGeometry W40Joint W40TrieCheckpoint
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def initial : {b : Board // populate (members 0) 0 ⟨size (members 0),.empty⟩ = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c0 := seeded (members 0) initial
def ids1 : List Nat := [2, 4, 10, 12, 828, 1359, 1442, 1890, 3643, 3658, 6554, 6556, 6572, 6644, 6652, 7180, 7538, 7540, 8844, 8847, 8848, 8850, 8921, 8941, 8943, 9281, 9296, 9298, 9300, 9357, 9762, 10616]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s1 : {b : Board // sweep (ids1.map rule) (2^184-1) c0.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c1 := next c0 ids1 (2^184-1) s1
def ids2 : List Nat := [10620, 10621, 10677, 10684, 10969, 10971, 12043, 12045, 12219, 12221, 12223, 12269, 13603, 14132, 14284, 14413, 14444, 14493, 14525, 15211, 15439, 15441, 15448, 15925, 15927, 15928, 15929, 15930, 15937, 15938, 15946, 15955]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s2 : {b : Board // sweep (ids2.map rule) (2^184-1) c1.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c2 := next c1 ids2 (2^184-1) s2
def ids3 : List Nat := [15992, 16001, 16010, 16055, 16230, 16348, 16440, 16936, 17041, 17155, 17206, 17234, 17326, 17348, 17354, 17650, 17652, 17665, 17701, 17723, 17727, 17821, 17843, 17847, 17849, 17850, 18006, 18031, 18151, 18152, 18173, 18177]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s3 : {b : Board // sweep (ids3.map rule) (2^184-1) c2.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c3 := next c2 ids3 (2^184-1) s3
def ids4 : List Nat := [18179, 18305, 18336, 18346, 18361, 18515, 18546, 18556, 18559, 18571, 18574, 18769, 18839, 18895, 18917, 18921, 18927, 18928, 18929, 18935, 18938, 18939, 18951, 18954, 18957, 18994, 19000, 19003, 19009, 19010, 19012, 19051]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s4 : {b : Board // sweep (ids4.map rule) (2^184-1) c3.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c4 := next c3 ids4 (2^184-1) s4
def ids5 : List Nat := [19054, 19124, 23938, 23941, 24658, 24812, 25059, 25394, 25426, 25495, 25515, 25851, 26122, 26187, 26313, 26383, 26609, 26615, 26619, 26831, 26975, 27005, 27008, 27009, 27010, 27021, 27045, 29390, 31220, 31222, 31282, 31293]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s5 : {b : Board // sweep (ids5.map rule) (2^184-1) c4.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c5 := next c4 ids5 (2^184-1) s5
def ids6 : List Nat := [31619, 32643, 32869, 32871, 33434, 33436, 33669, 33673, 33794, 33795, 33895, 34217, 34218, 34376, 34379, 34403, 34461, 34769, 34981, 34998, 35027, 35044, 35744, 35745, 35746, 35747, 10, 3746, 4796, 6556, 6568, 6572]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s6 : {b : Board // sweep (ids6.map rule) (2^184-1) c5.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c6 := next c5 ids6 (2^184-1) s6
def ids7 : List Nat := [6641, 6644, 6646, 6740, 6764, 7083, 7176, 7204, 8861, 8921, 10684, 11254, 11257, 11929, 11931, 11941, 12045, 12210, 12212, 12214, 12269, 12439, 12882, 12884, 12890, 12892, 12940, 13104, 13552, 13570, 13572, 13725]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s7 : {b : Board // sweep (ids7.map rule) (2^184-1) c6.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c7 := next c6 ids7 (2^184-1) s7
def ids8 : List Nat := [14003, 14005, 14009, 14011, 14043, 14126, 14284, 14286, 14316, 14525, 15045, 15430, 15454, 16010, 16019, 16046, 16055, 16266, 16431, 16927, 16928, 16936, 16981, 16990, 17005, 17146, 17206, 17234, 17313, 17314, 17326, 17536]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s8 : {b : Board // sweep (ids8.map rule) (2^184-1) c7.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c8 := next c7 ids8 (2^184-1) s8
def ids9 : List Nat := [17571, 17641, 17665, 17729, 17843, 17849, 18006, 18066, 18179, 18252, 18336, 18346, 18361, 18396, 18522, 18546, 18556, 18559, 18560, 18571, 18574, 18606, 18819, 18873, 18874, 18879, 18895, 18945, 18948, 19054, 19088, 19124]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s9 : {b : Board // sweep (ids9.map rule) (2^184-1) c8.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c9 := next c8 ids9 (2^184-1) s9
def ids10 : List Nat := [19126, 19139, 19524, 20755, 20854, 20979, 21147, 21175, 21184, 21205, 21345, 21555, 21681, 23557, 23683, 24023, 24044, 24143, 24164, 24248, 24304, 24324, 24473, 24494, 24578, 24602, 24634, 24654, 24788, 24808, 24812, 24844]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s10 : {b : Board // sweep (ids10.map rule) (2^184-1) c9.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c10 := next c9 ids10 (2^184-1) s10
def ids11 : List Nat := [24970, 25265, 25286, 25390, 25426, 25446, 25580, 25600, 25604, 25636, 25656, 25660, 25762, 25855, 26042, 26062, 26066, 26098, 26118, 26122, 26224, 26353, 26357, 26605, 26609, 26619, 26635, 26731, 26735, 26737, 26741, 26745]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s11 : {b : Board // sweep (ids11.map rule) (2^184-1) c10.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c11 := next c10 ids11 (2^184-1) s11
def ids12 : List Nat := [26751, 26761, 26960, 26975, 26977, 26982, 27005, 27006, 27007, 27018, 27036, 27040, 27042, 27044, 27055, 29370, 29383, 29399, 31217, 31222, 31223, 31227, 31229, 31234, 31276, 31293, 31296, 31299, 31307, 31543, 31605, 31618]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s12 : {b : Board // sweep (ids12.map rule) (2^184-1) c11.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c12 := next c11 ids12 (2^184-1) s12
def ids13 : List Nat := [31619, 31665, 31668, 32630, 32639, 32643, 32645, 32812, 32858, 32870, 32871, 32889, 32892, 32904, 32907, 32923, 32926, 33323, 33435, 33635, 33646, 33655, 33660, 33662, 33673, 33751, 33775, 33783, 33795, 33807, 33810, 33826]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s13 : {b : Board // sweep (ids13.map rule) (2^184-1) c12.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c13 := next c12 ids13 (2^184-1) s13
def ids14 : List Nat := [33829, 33830, 33837, 34126, 34370, 34376, 34379, 34392, 34430, 34477, 34696, 34888, 34897, 34945, 34981, 34982, 34983, 34986, 34998, 35002, 35005, 35009, 35019, 35027, 35035, 35044, 35151, 35611, 35637, 35645, 35689, 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s14 : {b : Board // sweep (ids14.map rule) (2^184-1) c13.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c14 := next c13 ids14 (2^184-1) s14
def ids15 : List Nat := [1362, 1442, 1882, 1889, 3648, 3736, 3746, 3826, 3905, 6568, 6721, 7086, 7161, 7889, 8848, 8921, 8999, 9357, 9359, 9422, 9657, 9706, 10601, 10616, 10620, 10677, 11293, 11929, 12045, 12221, 12269, 12890]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s15 : {b : Board // sweep (ids15.map rule) (2^184-1) c14.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c15 := next c14 ids15 (2^184-1) s15
def ids16 : List Nat := [12908, 12940, 13164, 13166, 13277, 13601, 13612, 13614, 14316, 14364, 14413, 14468, 14493, 14525, 15439, 15441, 15512, 15937, 15938, 15946, 15955, 15992, 15993, 16001, 16010, 16055, 16064, 16128, 16134, 16230, 16275, 16440]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s16 : {b : Board // sweep (ids16.map rule) (2^184-1) c15.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c16 := next c15 ids16 (2^184-1) s16
def ids17 : List Nat := [16513, 16633, 17028, 17029, 17063, 17069, 17193, 17228, 17234, 17235, 17348, 17352, 17354, 17536, 17571, 17588, 17650, 17659, 17660, 17665, 17695, 17723, 17727, 17729, 17730, 17815, 17843, 17847, 17849, 17922, 17975, 18031]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s17 : {b : Board // sweep (ids17.map rule) (2^184-1) c16.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c17 := next c16 ids17 (2^184-1) s17
def ids18 : List Nat := [18066, 18117, 18145, 18146, 18149, 18157, 18173, 18174, 18177, 18179, 18290, 18312, 18314, 18317, 18349, 18350, 18360, 18361, 18385, 18396, 18403, 18408, 18418, 18447, 18457, 18522, 18524, 18527, 18556, 18559, 18560, 18571]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s18 : {b : Board // sweep (ids18.map rule) (2^184-1) c17.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c18 := next c17 ids18 (2^184-1) s18
def ids19 : List Nat := [18583, 18606, 18618, 18623, 18657, 18667, 18783, 18790, 18824, 18830, 18844, 18874, 18879, 18885, 18895, 18897, 18975, 19010, 19012, 19030, 19035, 19054, 19075, 19088, 19111, 19124, 19139, 19250, 19295, 19616, 20095, 20211]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s19 : {b : Board // sweep (ids19.map rule) (2^184-1) c18.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c19 := next c18 ids19 (2^184-1) s19
def ids20 : List Nat := [20331, 20706, 20826, 21156, 21161, 21205, 21340, 23959, 23995, 24008, 24010, 24023, 24115, 24120, 24143, 24164, 24248, 24304, 24324, 24445, 24450, 24473, 24494, 24598, 24634, 24844, 24864, 25237, 25270, 25286, 25426, 25446]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s20 : {b : Board // sweep (ids20.map rule) (2^184-1) c19.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c20 := next c19 ids20 (2^184-1) s20
def ids21 : List Nat := [25614, 25636, 26066, 26122, 26187, 26615, 26741, 26960, 26962, 26971, 26975, 26976, 26978, 26982, 27009, 27010, 27018, 27019, 27021, 27025, 27032, 27034, 27040, 27044, 27056, 27057, 27058, 27066, 27104, 29391, 29397, 29402]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s21 : {b : Board // sweep (ids21.map rule) (2^184-1) c20.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c21 := next c20 ids21 (2^184-1) s21
def ids22 : List Nat := [29404, 29408, 30054, 31217, 31218, 31220, 31222, 31226, 31227, 31235, 31285, 31290, 31307, 31542, 31543, 31548, 31550, 31562, 31564, 31574, 31576, 31605, 31607, 31618, 31619, 31640, 31644, 31656, 31661, 31668, 31699, 31856]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s22 : {b : Board // sweep (ids22.map rule) (2^184-1) c21.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c22 := next c21 ids22 (2^184-1) s22
def ids23 : List Nat := [32630, 32634, 32640, 32643, 32651, 32811, 32812, 32813, 32817, 32827, 32829, 32858, 32869, 32870, 32871, 32880, 32885, 32897, 32900, 32905, 32923, 33025, 33046, 33074, 33323, 33633, 33635, 33646, 33655, 33662, 33669, 33750]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s23 : {b : Board // sweep (ids23.map rule) (2^184-1) c22.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c23 := next c22 ids23 (2^184-1) s23
def ids24 : List Nat := [33751, 33752, 33754, 33783, 33794, 33795, 33807, 33808, 33810, 33826, 33834, 33912, 33918, 34218, 34376, 34430, 34461, 34477, 34480, 34824, 34885, 34888, 34897, 34945, 34981, 34986, 34987, 34998, 35002, 35005, 35009, 35019]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s24 : {b : Board // sweep (ids24.map rule) (2^184-1) c23.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c24 := next c23 ids24 (2^184-1) s24
def ids25 : List Nat := [35021, 35044, 35089, 35107, 35115, 35151, 35163, 35322, 35526, 35537, 35599, 35602, 35621, 35622, 35649, 35681, 35688, 35689, 730, 741, 828, 1362, 3658, 3746, 4796, 6568, 6588, 6612, 6644, 6646, 6652, 6668]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s25 : {b : Board // sweep (ids25.map rule) (2^184-1) c24.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c25 := next c24 ids25 (2^184-1) s25
def ids26 : List Nat := [6692, 6740, 6764, 6795, 7086, 7204, 7564, 8124, 8861, 9322, 9324, 9776, 9882, 9884, 10644, 10652, 10969, 11037, 11096, 11202, 11204, 11276, 11997, 12005, 12056, 12160, 12162, 12164, 12219, 12433, 12500, 13318]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s26 : {b : Board // sweep (ids26.map rule) (2^184-1) c25.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c26 := next c25 ids26 (2^184-1) s26
def ids27 : List Nat := [14005, 14638, 14956, 14991, 15211, 15220, 15229, 15238, 15448, 15449, 15937, 15938, 15940, 15993, 15995, 16010, 16012, 16019, 16064, 16070, 16128, 16129, 16132, 16134, 16213, 16215, 16221, 16266, 16277, 16284, 16348, 16449]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s27 : {b : Board // sweep (ids27.map rule) (2^184-1) c26.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c27 := next c26 ids27 (2^184-1) s27
def ids28 : List Nat := [16455, 16513, 16514, 16605, 16936, 17028, 17063, 17064, 17067, 17069, 17070, 17090, 17123, 17146, 17228, 17234, 17235, 17276, 17396, 17588, 17695, 17696, 17699, 17723, 17727, 17729, 17816, 17850, 17855, 17975, 18031, 18083]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s28 : {b : Board // sweep (ids28.map rule) (2^184-1) c27.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c28 := next c27 ids28 (2^184-1) s28
def ids29 : List Nat := [18145, 18146, 18157, 18173, 18179, 18180, 18221, 18305, 18312, 18353, 18354, 18378, 18392, 18413, 18456, 18515, 18527, 18532, 18559, 18578, 18588, 18595, 18613, 18618, 18623, 18819, 18887, 18897, 18928, 18954, 18988, 19000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s29 : {b : Board // sweep (ids29.map rule) (2^184-1) c28.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c29 := next c28 ids29 (2^184-1) s29
def ids30 : List Nat := [19009, 19043, 19054, 19088, 19090, 19124, 19524, 20059, 20211, 20224, 20344, 20683, 20685, 20706, 20719, 20721, 20839, 21169, 21171, 21239, 21309, 21340, 21342, 21519, 21550, 21552, 23972, 23974, 24000, 24008, 24010, 24049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s30 : {b : Board // sweep (ids30.map rule) (2^184-1) c29.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c30 := next c29 ids30 (2^184-1) s30
def ids31 : List Nat := [24115, 24120, 24124, 24128, 24130, 24143, 24268, 24299, 24301, 24304, 24458, 24460, 24598, 24612, 24629, 24631, 24685, 24723, 24839, 25286, 25295, 25390, 25426, 26093, 26095, 26098, 26741, 26959, 26960, 26962, 26967, 26971]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s31 : {b : Board // sweep (ids31.map rule) (2^184-1) c30.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c31 := next c30 ids31 (2^184-1) s31
def ids32 : List Nat := [26974, 26978, 27006, 27007, 27010, 27018, 27021, 27023, 27032, 27038, 27044, 27046, 27057, 27076, 27079, 29391, 29399, 29402, 29494, 29862, 29953, 29999, 30039, 30258, 31217, 31222, 31227, 31229, 31276, 31282, 31290, 31293]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s32 : {b : Board // sweep (ids32.map rule) (2^184-1) c31.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c32 := next c31 ids32 (2^184-1) s32
def ids33 : List Nat := [31296, 31298, 31307, 31467, 31542, 31543, 31548, 31550, 31564, 31581, 31607, 31616, 31617, 31618, 31619, 31625, 31627, 31633, 31635, 31640, 31644, 31665, 31666, 31668, 31683, 31687, 31699, 31710, 31810, 32630, 32634, 32640]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s33 : {b : Board // sweep (ids33.map rule) (2^184-1) c32.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c33 := next c32 ids33 (2^184-1) s33
def ids34 : List Nat := [32671, 32676, 32684, 32762, 32811, 32812, 32815, 32858, 32860, 32869, 32880, 32893, 32923, 32927, 32934, 33015, 33082, 33572, 33655, 33660, 33662, 33672, 33750, 33751, 33785, 33795, 33810, 33815, 33826, 33829, 33901, 33932]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s34 : {b : Board // sweep (ids34.map rule) (2^184-1) c33.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c34 := next c33 ids34 (2^184-1) s34
def ids35 : List Nat := [34126, 34370, 34379, 34411, 34430, 34461, 34481, 34537, 34775, 34888, 34897, 34945, 34981, 34982, 34984, 34986, 34989, 35002, 35005, 35021, 35028, 35029, 35044, 35052, 35059, 35088, 35089, 35107, 35109, 35140, 35151, 35163]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s35 : {b : Board // sweep (ids35.map rule) (2^184-1) c34.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c35 := next c34 ids35 (2^184-1) s35
def ids36 : List Nat := [35292, 35307, 35313, 35322, 35518, 35526, 35537, 35602, 35636, 35637, 35681, 35688, 35689, 730, 3833, 4218, 4352, 6692, 7564, 8124, 8172, 8848, 8861, 9882, 9884, 10580, 10644, 10981, 11096, 11202, 11204, 11254]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s36 : {b : Board // sweep (ids36.map rule) (2^184-1) c35.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c36 := next c35 ids36 (2^184-1) s36
def ids37 : List Nat := [11259, 11473, 11997, 12005, 12162, 12164, 12264, 12280, 12433, 12484, 12500, 13204, 14653, 15937, 15938, 15992, 15993, 15995, 16001, 16010, 16012, 16046, 16055, 16057, 16058, 16064, 16128, 16129, 16132, 16155, 16213, 16243]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s37 : {b : Board // sweep (ids37.map rule) (2^184-1) c36.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c37 := next c36 ids37 (2^184-1) s37
def ids38 : List Nat := [16266, 16275, 16348, 16634, 16936, 17041, 17155, 17171, 17194, 17235, 17348, 17588, 17641, 17695, 17729, 17735, 17750, 17847, 17898, 18038, 18177, 18185, 18200, 18252, 18349, 18361, 18368, 18378, 18392, 18413, 18424, 18454]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s38 : {b : Board // sweep (ids38.map rule) (2^184-1) c37.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c38 := next c37 ids38 (2^184-1) s38
def ids39 : List Nat := [18546, 18563, 18564, 18578, 18588, 18602, 18613, 18618, 18623, 18664, 18666, 18887, 18897, 18929, 18935, 18936, 18938, 18988, 18992, 18994, 19009, 19043, 19054, 19088, 19090, 19124, 19160, 19213, 19344, 20059, 20224, 20344]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s39 : {b : Board // sweep (ids39.map rule) (2^184-1) c38.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c39 := next c38 ids39 (2^184-1) s39
def ids40 : List Nat := [20719, 20755, 21010, 21012, 21239, 24008, 24049, 24128, 24148, 24164, 24299, 24301, 24458, 24473, 24528, 24578, 24598, 24602, 24629, 24631, 24658, 24839, 24841, 25250, 25265, 25286, 25320, 25426, 25631, 25636, 25660, 26093]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s40 : {b : Board // sweep (ids40.map rule) (2^184-1) c39.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c40 := next c39 ids40 (2^184-1) s40
def ids41 : List Nat := [26095, 26761, 26959, 26960, 26966, 26967, 26969, 26974, 26979, 26982, 27008, 27009, 27012, 27018, 27021, 27023, 27032, 27034, 27036, 27057, 27058, 29391, 29397, 29399, 29486, 29494, 29862, 29953, 30054, 30084, 30195, 31276]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s41 : {b : Board // sweep (ids41.map rule) (2^184-1) c40.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c41 := next c40 ids41 (2^184-1) s41
def ids42 : List Nat := [31279, 31288, 31290, 31296, 31299, 31301, 31307, 31373, 31420, 31426, 31432, 31462, 31542, 31543, 31548, 31550, 31562, 31574, 31605, 31607, 31616, 31617, 31618, 31619, 31628, 31633, 31635, 31640, 31644, 31655, 31656, 31661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s42 : {b : Board // sweep (ids42.map rule) (2^184-1) c41.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c42 := next c41 ids42 (2^184-1) s42
def ids43 : List Nat := [31668, 31676, 31680, 31681, 31699, 31801, 32053, 32630, 32634, 32639, 32640, 32645, 32651, 32667, 32671, 32676, 32677, 32684, 32685, 32695, 32725, 32729, 32734, 32738, 32748, 32753, 32811, 32812, 32815, 32827, 32869, 32870]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s43 : {b : Board // sweep (ids43.map rule) (2^184-1) c42.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c43 := next c42 ids43 (2^184-1) s43
def ids44 : List Nat := [32871, 32904, 32907, 32934, 33007, 33015, 33434, 33551, 33655, 33663, 33703, 33708, 33717, 33750, 33751, 33752, 33795, 33808, 33810, 33830, 33837, 33901, 33932, 34288, 34290, 34309, 34392, 34398, 34407, 34430, 34481, 34488]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s44 : {b : Board // sweep (ids44.map rule) (2^184-1) c43.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c44 := next c43 ids44 (2^184-1) s44
def ids45 : List Nat := [34537, 34547, 34548, 34553, 34569, 34696, 34775, 34794, 34824, 34844, 34885, 34888, 34897, 34945, 34981, 34982, 34983, 34986, 34989, 34995, 35002, 35003, 35005, 35009, 35019, 35021, 35026, 35027, 35035, 35044, 35052, 35059]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s45 : {b : Board // sweep (ids45.map rule) (2^184-1) c44.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c45 := next c44 ids45 (2^184-1) s45
def ids46 : List Nat := [35088, 35089, 35107, 35109, 35192, 35195, 35292, 35313, 35322, 35518, 35526, 35534, 35602, 35621, 35624, 35630, 35636, 35637, 35649, 35681, 35688, 35689, 3706, 3794, 3826, 4218, 4433, 5233, 5276, 6692, 6764, 7178]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s46 : {b : Board // sweep (ids46.map rule) (2^184-1) c45.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c46 := next c45 ids46 (2^184-1) s46
def ids47 : List Nat := [7180, 7204, 7302, 7564, 7889, 8999, 9281, 9359, 9882, 9884, 10106, 11202, 11204, 11941, 11951, 12164, 12188, 12227, 12384, 12433, 13277, 14141, 14643, 14651, 14668, 14723, 15054, 15463, 15808, 15955, 15992, 15993]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s47 : {b : Board // sweep (ids47.map rule) (2^184-1) c46.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c47 := next c46 ids47 (2^184-1) s47
def ids48 : List Nat := [16001, 16010, 16055, 16064, 16128, 16132, 16134, 16213, 16275, 16514, 16809, 16927, 16928, 17155, 17234, 17524, 17539, 17674, 17695, 17696, 17701, 17707, 17727, 17735, 17771, 17849, 17855, 17891, 17975, 17982, 18019, 18038]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s48 : {b : Board // sweep (ids48.map rule) (2^184-1) c47.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c48 := next c47 ids48 (2^184-1) s48
def ids49 : List Nat := [18066, 18185, 18305, 18349, 18403, 18427, 18563, 18578, 18595, 18602, 18613, 18618, 18637, 18666, 18826, 18832, 18860, 18874, 18887, 18897, 18935, 18988, 18990, 19009, 19043, 19045, 19088, 19124, 19139, 19160, 19211, 19213]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s49 : {b : Board // sweep (ids49.map rule) (2^184-1) c48.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c49 := next c48 ids49 (2^184-1) s49
def ids50 : List Nat := [20059, 20224, 20344, 20515, 20683, 21010, 21012, 21015, 21169, 21313, 21342, 21550, 24156, 24299, 24304, 24328, 24598, 24612, 24629, 24631, 24634, 24839, 24841, 24864, 24933, 25059, 25109, 25421, 25450, 25631, 26093, 26098]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s50 : {b : Board // sweep (ids50.map rule) (2^184-1) c49.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c50 := next c49 ids50 (2^184-1) s50
def ids51 : List Nat := [26615, 26758, 26959, 26960, 26966, 26969, 26978, 26979, 26982, 27004, 27005, 27007, 27010, 27011, 27018, 27021, 27023, 27219, 29383, 29391, 29399, 29402, 29486, 29494, 29507, 29862, 29953, 30003, 30018, 30073, 31227, 31276]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s51 : {b : Board // sweep (ids51.map rule) (2^184-1) c50.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c51 := next c50 ids51 (2^184-1) s51
def ids52 : List Nat := [31285, 31290, 31299, 31307, 31334, 31350, 31356, 31420, 31453, 31542, 31543, 31574, 31616, 31617, 31618, 31619, 31633, 31635, 31644, 31653, 31656, 31665, 31666, 31668, 31671, 31680, 31683, 31686, 31687, 31702, 31703, 31710]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s52 : {b : Board // sweep (ids52.map rule) (2^184-1) c51.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c52 := next c51 ids52 (2^184-1) s52
def ids53 : List Nat := [31864, 31885, 31932, 32053, 32630, 32634, 32639, 32640, 32643, 32645, 32651, 32667, 32677, 32685, 32725, 32735, 32738, 32739, 32745, 32748, 32751, 32812, 32858, 32869, 32870, 32878, 32897, 32912, 32923, 32934, 33009, 33015]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s53 : {b : Board // sweep (ids53.map rule) (2^184-1) c52.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c53 := next c52 ids53 (2^184-1) s53
def ids54 : List Nat := [33190, 33323, 33434, 33442, 33551, 33574, 33669, 33692, 33699, 33703, 33706, 33708, 33710, 33717, 33751, 33794, 33795, 33837, 33895, 33901, 33954, 34030, 34224, 34288, 34290, 34309, 34392, 34396, 34398, 34400, 34461, 34488]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s54 : {b : Board // sweep (ids54.map rule) (2^184-1) c53.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c54 := next c53 ids54 (2^184-1) s54
def ids55 : List Nat := [34537, 34545, 34590, 34696, 34756, 34826, 34847, 34885, 34888, 34945, 34981, 34982, 34983, 34995, 35002, 35003, 35005, 35009, 35011, 35019, 35021, 35026, 35028, 35034, 35044, 35052, 35055, 35059, 35062, 35088, 35132, 35136]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s55 : {b : Board // sweep (ids55.map rule) (2^184-1) c54.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c55 := next c54 ids55 (2^184-1) s55
def ids56 : List Nat := [35138, 35195, 35313, 35518, 35534, 35537, 35540, 35602, 35621, 35636, 35637, 35681, 35688, 35689, 3905, 3987, 5836, 6612, 8124, 9882, 9884, 11202, 11204, 11267, 11426, 11596, 12117, 12162, 12227, 13156, 13277, 13413]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s56 : {b : Board // sweep (ids56.map rule) (2^184-1) c55.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c56 := next c55 ids56 (2^184-1) s56
def ids57 : List Nat := [14253, 14641, 14643, 14668, 14723, 14956, 15362, 15955, 16010, 16012, 16013, 16026, 16046, 16055, 16071, 16128, 16135, 16176, 16275, 16348, 16352, 16354, 16355, 16927, 16936, 17146, 17349, 17641, 17702, 17707, 17714, 17850]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s57 : {b : Board // sweep (ids57.map rule) (2^184-1) c56.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c57 := next c56 ids57 (2^184-1) s57
def ids58 : List Nat := [17898, 17972, 18031, 18038, 18180, 18213, 18353, 18361, 18378, 18385, 18391, 18403, 18426, 18456, 18546, 18556, 18563, 18571, 18578, 18602, 18613, 18634, 18666, 18826, 18830, 18832, 18860, 18887, 18895, 18897, 18928, 18938]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s58 : {b : Board // sweep (ids58.map rule) (2^184-1) c57.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c58 := next c57 ids58 (2^184-1) s58
def ids59 : List Nat := [18988, 19043, 19045, 19054, 19091, 19124, 19211, 20059, 20224, 20706, 21010, 21340, 21550, 24008, 24044, 24128, 24299, 24301, 24612, 24629, 24634, 24864, 25250, 25394, 25421, 25423, 25631, 25633, 26959, 26964, 26967, 26982]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s59 : {b : Board // sweep (ids59.map rule) (2^184-1) c58.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c59 := next c58 ids59 (2^184-1) s59
def ids60 : List Nat := [27004, 27006, 27007, 27008, 27012, 27018, 27021, 27023, 27032, 27038, 27042, 27048, 27162, 27200, 29370, 29390, 29391, 29399, 29402, 29404, 29408, 29486, 29494, 29507, 29515, 29862, 29953, 30006, 30009, 30018, 30039, 31217]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s60 : {b : Board // sweep (ids60.map rule) (2^184-1) c59.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c60 := next c59 ids60 (2^184-1) s60
def ids61 : List Nat := [31222, 31276, 31285, 31290, 31293, 31373, 31462, 31543, 31548, 31574, 31616, 31619, 31636, 31644, 31656, 31665, 31666, 31680, 31681, 31683, 31699, 31702, 31703, 31710, 31790, 31803, 31804, 31879, 31932, 32111, 32138, 32630]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s61 : {b : Board // sweep (ids61.map rule) (2^184-1) c60.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c61 := next c60 ids61 (2^184-1) s61
def ids62 : List Nat := [32632, 32725, 32729, 32734, 32738, 32748, 32762, 32811, 32812, 32815, 32817, 32869, 32897, 32934, 33015, 33025, 33048, 33054, 33075, 33082, 33100, 33145, 33175, 33190, 33323, 33572, 33595, 33655, 33672, 33692, 33697, 33713]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s62 : {b : Board // sweep (ids62.map rule) (2^184-1) c61.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c62 := next c61 ids62 (2^184-1) s62
def ids63 : List Nat := [33717, 33751, 33754, 33795, 33810, 33830, 33837, 33901, 33912, 33918, 33932, 33933, 33939, 33940, 33958, 34015, 34030, 34126, 34224, 34279, 34288, 34311, 34329, 34332, 34392, 34398, 34403, 34430, 34461, 34477, 34573, 34629]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s63 : {b : Board // sweep (ids63.map rule) (2^184-1) c62.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c63 := next c62 ids63 (2^184-1) s63
def ids64 : List Nat := [34695, 34759, 34824, 34945, 34981, 34984, 34986, 34989, 34998, 35002, 35003, 35005, 35019, 35028, 35044, 35052, 35059, 35133, 35138, 35292, 35307, 35322, 35518, 35526, 35534, 35537, 35540, 35543, 35621, 35636, 35637, 35681]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s64 : {b : Board // sweep (ids64.map rule) (2^184-1) c63.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c64 := next c63 ids64 (2^184-1) s64
def ids65 : List Nat := [35688, 35689, 4216, 4218, 7132, 7204, 7604, 9596, 9884, 10989, 11228, 12160, 12253, 13174, 13204, 14141, 14485, 14641, 14651, 14653, 14668, 14706, 15937, 15940, 15993, 15995, 16010, 16055, 16068, 16128, 16135, 16288]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s65 : {b : Board // sweep (ids65.map rule) (2^184-1) c64.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c65 := next c64 ids65 (2^184-1) s65
def ids66 : List Nat := [16355, 16520, 16813, 16936, 17228, 17235, 17710, 17735, 17850, 17908, 18038, 18164, 18177, 18180, 18353, 18360, 18361, 18368, 18392, 18403, 18456, 18515, 18522, 18563, 18570, 18578, 18602, 18613, 18666, 18819, 18830, 18832]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s66 : {b : Board // sweep (ids66.map rule) (2^184-1) c65.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c66 := next c65 ids66 (2^184-1) s66
def ids67 : List Nat := [18839, 18860, 18862, 18887, 18929, 18988, 18990, 19003, 19009, 19012, 19046, 19124, 19127, 19139, 19211, 19213, 20515, 20517, 20839, 21010, 21225, 21239, 21340, 21550, 24272, 24328, 24514, 24658, 24864, 24868, 25237, 25421]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s67 : {b : Board // sweep (ids67.map rule) (2^184-1) c66.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c67 := next c66 ids67 (2^184-1) s67
def ids68 : List Nat := [25426, 25450, 25631, 25633, 25636, 25660, 26093, 26118, 26741, 26959, 26966, 26975, 26982, 27004, 27006, 27009, 27010, 27018, 27021, 27023, 27030, 27034, 27038, 27042, 27048, 27057, 29383, 29391, 29399, 29402, 29404, 29408]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s68 : {b : Board // sweep (ids68.map rule) (2^184-1) c67.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c68 := next c67 ids68 (2^184-1) s68
def ids69 : List Nat := [29486, 29494, 29507, 29515, 29862, 29953, 30018, 30039, 30073, 30258, 31226, 31285, 31334, 31346, 31420, 31467, 31543, 31562, 31564, 31574, 31576, 31616, 31619, 31627, 31644, 31665, 31680, 31681, 31703, 31709, 31710, 31802]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s69 : {b : Board // sweep (ids69.map rule) (2^184-1) c68.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c69 := next c68 ids69 (2^184-1) s69
def ids70 : List Nat := [31804, 31810, 31864, 31885, 32053, 32111, 32175, 32691, 32725, 32727, 32729, 32738, 32739, 32748, 32753, 32759, 32812, 32829, 32870, 32878, 32912, 32926, 32927, 32934, 33015, 33048, 33049, 33096, 33100, 33141, 33190, 33442]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s70 : {b : Board // sweep (ids70.map rule) (2^184-1) c69.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c70 := next c69 ids70 (2^184-1) s70
def ids71 : List Nat := [33551, 33592, 33692, 33694, 33700, 33703, 33714, 33751, 33794, 33795, 33810, 33830, 33837, 33905, 33917, 33935, 33954, 33958, 34000, 34015, 34126, 34217, 34218, 34329, 34392, 34407, 34412, 34430, 34477, 34614, 34669, 34802]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s71 : {b : Board // sweep (ids71.map rule) (2^184-1) c70.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c71 := next c70 ids71 (2^184-1) s71
def ids72 : List Nat := [34847, 34945, 34981, 34983, 34995, 35002, 35003, 35009, 35011, 35019, 35021, 35035, 35044, 35052, 35059, 35078, 35088, 35115, 35133, 35140, 35292, 35313, 35322, 35518, 35534, 35537, 35543, 35602, 35621, 35630, 35636, 35637]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s72 : {b : Board // sweep (ids72.map rule) (2^184-1) c71.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c72 := next c71 ids72 (2^184-1) s72
def ids73 : List Nat := [35681, 35688, 35689, 3736, 3905, 4218, 9776, 9882, 9908, 11202, 12162, 12219, 12532, 12605, 14197, 14651, 14706, 14723, 15460, 15937, 15992, 15993, 16055, 16128, 16134, 16164, 16275, 16354, 16440, 16519, 16928, 17041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s73 : {b : Board // sweep (ids73.map rule) (2^184-1) c72.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c73 := next c72 ids73 (2^184-1) s73
def ids74 : List Nat := [17396, 17671, 17714, 17729, 17815, 17827, 17830, 17967, 18031, 18145, 18160, 18164, 18185, 18368, 18456, 18588, 18595, 18601, 18636, 18643, 18666, 18819, 18826, 18832, 18862, 18887, 18897, 18988, 18991, 19075, 19124, 19127]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s74 : {b : Board // sweep (ids74.map rule) (2^184-1) c73.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c74 := next c73 ids74 (2^184-1) s74
def ids75 : List Nat := [19211, 19213, 20520, 21550, 24115, 24658, 25059, 25265, 25320, 25421, 25423, 25631, 25633, 26960, 26982, 27008, 27009, 27010, 27011, 27012, 27018, 27021, 27023, 27025, 27046, 27058, 29370, 29390, 29391, 29404, 29486, 29494]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s75 : {b : Board // sweep (ids75.map rule) (2^184-1) c74.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c75 := next c74 ids75 (2^184-1) s75
def ids76 : List Nat := [29515, 29862, 29953, 30084, 30195, 30265, 31276, 31290, 31346, 31444, 31543, 31616, 31619, 31644, 31657, 31699, 31703, 31710, 31801, 31804, 31810, 31813, 31851, 31852, 31932, 32053, 32110, 32139, 32175, 32725, 32738, 32759]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s76 : {b : Board // sweep (ids76.map rule) (2^184-1) c75.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c76 := next c75 ids76 (2^184-1) s76
def ids77 : List Nat := [32812, 32869, 32880, 32934, 33007, 33017, 33048, 33049, 33075, 33100, 33145, 33190, 33296, 33323, 33542, 33551, 33553, 33692, 33751, 33795, 33810, 33815, 33826, 33905, 34021, 34126, 34309, 34392, 34398, 34400, 34403, 34411]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s77 : {b : Board // sweep (ids77.map rule) (2^184-1) c76.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c77 := next c76 ids77 (2^184-1) s77
def ids78 : List Nat := [34461, 34545, 34573, 34574, 34587, 34599, 34638, 35002, 35003, 35005, 35019, 35035, 35052, 35055, 35059, 35088, 35126, 35130, 35132, 35133, 35136, 35139, 35140, 35292, 35313, 35322, 35518, 35526, 35543, 35621, 35624, 35630]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s78 : {b : Board // sweep (ids78.map rule) (2^184-1) c77.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c78 := next c77 ids78 (2^184-1) s78
def ids79 : List Nat := [35636, 35637, 35681, 35688, 35689, 105, 4218, 6610, 8848, 9884, 12162, 12253, 13301, 13335, 14641, 14651, 14708, 15993, 16046, 16064, 16068, 16128, 16132, 16164, 16520, 16928, 16936, 16945, 17671, 17830, 17883, 18221]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s79 : {b : Board // sweep (ids79.map rule) (2^184-1) c78.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c79 := next c78 ids79 (2^184-1) s79
def ids80 : List Nat := [18312, 18368, 18571, 18578, 18666, 18819, 18826, 18832, 18887, 18936, 19091, 19124, 19127, 19211, 19213, 19344, 20224, 20515, 20719, 21340, 21550, 24822, 25446, 26969, 26982, 27004, 27005, 27007, 27018, 27025, 27030, 27038]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s80 : {b : Board // sweep (ids80.map rule) (2^184-1) c79.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c80 := next c79 ids80 (2^184-1) s80
def ids81 : List Nat := [29383, 29486, 29494, 29515, 30084, 30195, 31226, 31293, 31334, 31363, 31373, 31420, 31426, 31446, 31453, 31475, 31543, 31574, 31617, 31619, 31665, 31686, 31699, 31710, 31803, 31804, 31810, 31820, 31857, 31858, 31864, 31932]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s81 : {b : Board // sweep (ids81.map rule) (2^184-1) c80.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c81 := next c80 ids81 (2^184-1) s81
def ids82 : List Nat := [32053, 32725, 32757, 32889, 33100, 33101, 33167, 33175, 33201, 33323, 33434, 33551, 33754, 33810, 34288, 34392, 34403, 34407, 34411, 34430, 34477, 34573, 34614, 34620, 35003, 35044, 35059, 35088, 35122, 35130, 35133, 35139]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s82 : {b : Board // sweep (ids82.map rule) (2^184-1) c81.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c82 := next c81 ids82 (2^184-1) s82
def ids83 : List Nat := [35140, 35292, 35322, 35518, 35621, 35636, 35637, 35681, 35688, 4433, 8124, 10322, 11267, 12317, 14723, 16064, 16071, 16129, 16135, 16275, 16355, 16927, 17229, 17714, 17834, 18185, 18353, 18361, 18368, 18391, 18862, 18887]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s83 : {b : Board // sweep (ids83.map rule) (2^184-1) c82.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c83 := next c82 ids83 (2^184-1) s83
def ids84 : List Nat := [18938, 18991, 19043, 19124, 19211, 19213, 19412, 20515, 21010, 24304, 24324, 25250, 25426, 26959, 26964, 26966, 26982, 27009, 27010, 27012, 27018, 27021, 27030, 27038, 29370, 29390, 29486, 29507, 31346, 31420, 31430, 31432]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s84 : {b : Board // sweep (ids84.map rule) (2^184-1) c83.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c84 := next c83 ids84 (2^184-1) s84
def ids85 : List Nat := [31438, 31444, 31449, 31454, 31475, 31562, 31702, 31710, 31801, 31810, 31852, 31853, 31885, 32904, 32926, 33323, 33434, 33514, 33635, 33751, 33795, 33985, 34332, 34573, 34629, 35002, 35009, 35059, 35062, 35088, 35136, 35139]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s85 : {b : Board // sweep (ids85.map rule) (2^184-1) c84.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c85 := next c84 ids85 (2^184-1) s85
def ids86 : List Nat := [35313, 35322, 35543, 35621, 35636, 35637, 105, 7204, 14641, 14668, 15142, 16001, 16055, 16135, 16396, 16936, 17070, 17146, 17408, 17678, 17834, 18213, 18361, 18571, 18819, 18938, 19075, 19344, 20224, 20719, 24598, 25423]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s86 : {b : Board // sweep (ids86.map rule) (2^184-1) c85.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c86 := next c85 ids86 (2^184-1) s86
def ids87 : List Nat := [26959, 26967, 26969, 26978, 27018, 27038, 27057, 31293, 31334, 31373, 31420, 31453, 31471, 31702, 31710, 31731, 31853, 31879, 31885, 33592, 33633, 33646, 33754, 34573, 34620, 34762, 35003, 35052, 35059, 35130, 35292, 35307]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s87 : {b : Board // sweep (ids87.map rule) (2^184-1) c86.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c87 := next c86 ids87 (2^184-1) s87
def ids88 : List Nat := [35621, 35637, 4352, 11202, 16010, 16046, 16275, 16936, 17235, 17671, 17702, 19127, 21550, 24143, 25421, 25446, 26959, 26964, 27007, 27009, 31226, 31562, 31710, 31804, 31851, 31878, 33551, 33795, 34695, 34753, 35003, 35052]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s88 : {b : Board // sweep (ids88.map rule) (2^184-1) c87.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c88 := next c87 ids88 (2^184-1) s88
def ids89 : List Nat := [35292, 35322, 10108, 14668, 15993, 21552, 26982, 27007, 27008, 27009, 29507, 30018, 31548, 33553, 33751, 33810, 9880, 15993, 26982, 27008, 29486, 29494, 29862, 29953, 31548, 32175, 4218, 19213, 31932, 32053]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def s89 : {b : Board // sweep (ids89.map rule) (2^184-1) c88.val = b} := by
  refine ⟨?value, ?eq⟩
  case eq => conv => lhs; reduce
def c89 := next c88 ids89 (2^184-1) s89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem width_eq : size (members 0) = 184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem closed : conflicts c89.val 1040 &&& (2^184-1) = 2^184-1 := by decide +kernel
theorem outcome {i : Nat} (hi : i < 1899) (inGroup : i/64=0) {h : W40Coloring.Coloring}
    (a : W40Reflection.Holds h (W40PairData.cube (W40PairData.left (W40FullPairs.record i))))
    (b : W40Reflection.Holds (W40Reflection.mirror h) (W40PairData.cube (W40PairData.right (W40FullPairs.record i)))) :
    W40Reflection.Target h := W40TrieCheckpoint.target hi inGroup c89 width_eq closed a b
end W40TrieGroup0
#print axioms W40TrieGroup0.closed
#print axioms W40TrieGroup0.outcome
