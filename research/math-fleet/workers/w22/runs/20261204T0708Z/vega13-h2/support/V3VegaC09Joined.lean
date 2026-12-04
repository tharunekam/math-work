import FlatCases
import AffineWireTree
import CompactAffineLeaf

/-! Full joined certificate for one finite threshold region. -/

namespace W22Vega13.C09
open QuadraticCertificate FlatCases
def t0 := roots 9 true
def l0 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l4 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,1,1,-1,1,-1]
def t7 := AffineClosure.positive t4 l4
def t8 := AffineClosure.negative t4 l4
def l2 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
end W22Vega13.C09

namespace W22Vega13.C09.N3
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t3
local instance : NeZero t3.length := ⟨by decide +kernel⟩
def p : Fin 6 → Policy t3.length := ![PolicyRadix.policy f 24 0x100012702012e020301000100010101000edc98be02,PolicyRadix.policy f 45 0x10100032d012a04022a020301000001010105250a240a22022002180211040e050f012a0203000052f2c0f806,PolicyRadix.policy f 88 0x10100032d022a04012a0203012d042404052a011d011b011801140112050d03000202022302142428220220061e041c041802170615061319130301010525022002180211040e050b012a022402220603000006e4a7a306,PolicyRadix.policy f 92 0x64023c026e02010001460214232822041e04170415041332050e042002030f2602f7251424782101d21d01ce197c1801ce0f400d10131423020300192a0a2528220418140e0a0f2532240a220a2006180a110c03010105b9bff80196,PolicyRadix.policy f 26 0x100010100012702012e02230403000101010002c9f7b302,PolicyRadix.policy f 98 0x10101052a3224041d041b0418041404120e052d02030001000e2c1e2507842310210c200c1f03a61d5a0e280d02b60c01fa0b1917012c052a5224322312180a0e0c03005a255a222420121b241812151211360e05111224020301010fc9c7fc5a]
def pts : List (ProductTerm t3.length) := [(0x12686564,3,34),(0x1587df,3,38),(0x34bd6556,11,36),(0x3032031,11,44),(0x1a0dadb8,12,35),(0x5e81ce,15,44),(0xd2449,16,40),(0x8f3eba,16,44),(0x206823,17,44),(0x4d0662d,18,34),(0x2295b0,18,38),(0x43413,18,43),(0x9e7068,18,44),(0x255f64,19,44),(0x292c9c8,20,34),(0x17791e22,20,35),(0x353049e,21,35),(0x2209a5,23,24),(0x1412764,23,34),(0x8b2717b,23,35),(0x4f59e4a,23,45),(0x45f5f1e,24,35),(0x5319242,24,45),(0x96e61d,25,32),(0x2d39c07,25,34),(0x3866f8a,25,39),(0x30de7,25,40),(0x15745c,25,44),(0x1d278e74,27,36),(0x9c22248,27,45),(0xdd9f158,28,36),(0x4b5b37d,30,34),(0x1909e74d,30,36),(0x5e34c25,31,36),(0x3198b28,32,45),(0x242e2e,33,44),(0x59c3b9d2,34,36),(0x784902,34,37),(0xac5b753,35,36),(0x4430e258,35,42),(0x3057b14a,35,46),(0x24c192f9,36,37),(0x17db2eb,36,38),(0xc02d68,36,44),(0x30103665,36,45),(0x2c6cda,37,38),(0x33ce6d,37,40),(0x436424,37,41),(0x181f23,37,43),(0x242207dd,37,45),(0x1493c04,40,45),(0x6edb608,42,45),(0x1e08db,3,43),(0xeb7a2d0,6,35),(0x126c8e,13,44),(0x2012e0,14,44),(37714,20,43),(0x58cff6,24,39),(0x142d94,26,44),(0x189d81,29,29),(0xa6a0679,30,45),(0xe11f38,32,37),(0x5da95fd,35,37),(0x43a84b,35,38),(0xaee1dc,36,40),(0x1a95e6fd,36,42),(0x57847,37,44),(87101,38,40),(0x5797a,39,43)]
def sqs : List (SquareTerm 13) := [(0x21891aa0,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0x1846d57e,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0xc3bc037,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(0x2066656,![0,1,-1,-1,1,0,2,0,0,0,1,-4,1]),(160,![59,54,-66,108,-87,-86,-153,183,-102,-36,178,-209,256]),(2881,![220,164,-129,-256,-13,-53,26,-53,101,101,10,-70,-79]),(0x34807,![45,-3,-12,-14,14,20,20,-20,-5,-5,-23,-64,49]),(0x8ecba,![12,10,-14,3,-3,-8,-5,-10,-11,-11,16,13,10]),(35243,![2,56,-60,10,-9,-22,-32,-1,4,4,39,64,-52]),(0x1a476f,![3,0,0,-1,1,1,-1,0,1,1,-4,-1,-3]),(6617,![52,-91,-133,-63,67,-55,112,-91,85,85,45,256,-252]),(82144,![37,-10,-7,1,-4,-7,49,26,-64,-64,27,6,-5]),(5189,![122,-256,73,28,-15,124,42,142,13,13,-115,-228,115]),(3847,![61,-16,165,-35,-12,-38,-119,24,9,9,-256,133,-139]),(199,![240,-121,-70,-70,56,2,256,-130,-191,-191,-19,182,-7]),(0x2ab9a,![12,49,46,-1,-17,-9,-10,37,-64,-64,25,-52,-31])]
def scale : ℕ := 0x31704
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t3 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N3

namespace W22Vega13.C09.N7
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t7
local instance : NeZero t7.length := ⟨by decide +kernel⟩
def p : Fin 5 → Policy t7.length := ![PolicyRadix.policy f 59 0x50201010f0200050201000126372501b4230820041e4c1d041c04160411120e4a0d46032819012619256424322316180a0b030000010107bdf210,PolicyRadix.policy f 25 0x1000100000100012e020c04012f0203000101010009b08602,PolicyRadix.policy f 52 0x1012d040904012a0203032a062404032d02030101000000012a0205250a240a22022002180211040e050f03010102c0bf06,PolicyRadix.policy f 90 0x10004020002240201d224171d171b1718171417120a0d0301000101a02e0e2c0d2602c52513ec24088623021f4219049e18401701820f01cc0e02ca0c501b022c052564232c1d0219140e140b0a060511030101000002bccf2e,PolicyRadix.policy f 61 0x10100032d012a04022a02030224020a24031d031b0318031403120a0d03000001010105250a22022002180211040e050d012a0224040300002a94fb06]
def pts : List (ProductTerm t7.length) := [(71192,6,43),(0x250b0,11,44),(0x3fb2d2,12,12),(0x5408d,12,21),(0x6bb7c,12,25),(0x358d6,12,35),(0x712d2,12,37),(0x432375,12,46),(6510,13,44),(0x59dda,14,35),(0x9b49e,14,36),(10340,15,44),(29257,16,44),(4066,17,44),(0x62d91,17,45),(0x3e143,18,35),(9398,18,38),(7455,18,43),(3095,18,44),(0x1bd16b,20,35),(0x33262,20,46),(16777,22,44),(0x4ba0d,23,35),(24430,23,45),(97856,24,24),(0x2a8a9,24,35),(0x2102a,25,37),(4666,25,38),(1011,25,40),(7009,25,43),(0x4f0e8,28,36),(4339,29,40),(0x886bf,29,46),(0x3aeeb,30,45),(0x1dbeff,31,36),(0x3d6486,35,42),(0x2b9ce,35,44),(0x13cdeb,36,37),(42425,36,40),(0x82ade9,36,45),(0x4ddb30,36,46),(20868,37,38),(2934,37,41),(0x1a6d1,37,46),(14180,38,46),(1661,44,44),(0x338ce,44,45),(0x3f7c6,45,47),(10591,6,40),(4702,10,25),(0x8508f,12,22),(0x1b92c,14,29),(5448,14,41),(35137,14,44),(0x67f6e,14,46),(47410,17,46),(0x51257,18,34),(0xcc76d,18,36),(0xc7956,18,45),(25569,20,45),(10897,22,25),(1471,23,43),(54219,27,36),(0x158ce9,27,45),(17525,28,44),(2412,30,40),(46322,32,46),(5343,33,44),(84125,34,37),(62669,35,37),(18545,35,40),(27548,36,38),(0x1ff85b,36,42),(16092,37,43),(766,38,47),(0x6285b,42,45),(0x19be7,45,46)]
def sqs : List (SquareTerm 13) := [(0x13aad7,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0xe004b,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x4bc0c9,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(3825,![4,-15,10,-1,0,7,6,1,3,3,-16,-2,-6]),(0x2af2f,![1,1,0,-1,1,-1,4,-2,-1,-1,-1,-1,3]),(21847,![3,0,0,1,-1,2,-4,1,-1,-1,-1,-3,4]),(0x246ab,![0,2,-2,-1,1,0,0,0,0,2,0,-4,2]),(68393,![1,-4,1,2,-1,2,2,2,0,-1,-1,-3,3]),(1485,![3,-4,-16,0,2,1,15,-2,-1,0,9,6,-2])]
def scale : ℕ := 0x129900
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t7 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N7

namespace W22Vega13.C09.N8
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t8
local instance : NeZero t8.length := ⟨by decide +kernel⟩
def p : Fin 3 → Policy t8.length := ![PolicyRadix.policy f 58 0x50201010f0200050201000126372501b4230820041e4c1d041c04160411120e4a0d46032819012619256424322316180a0b0300000101559510,PolicyRadix.policy f 23 0x10100012d02012a0203010000010101000000028e9e02,PolicyRadix.policy f 71 0x10001000001000000072f02142e052d012c05250a23021e021c0c1b0217141205150301052f02232f1e2e1e2d062901b425481e0c1d0c1b0c19541302ac0923170300019ccd18]
def pts : List (ProductTerm t8.length) := [(3102,6,43),(54998,6,47),(83447,11,11),(30715,11,29),(14749,11,44),(0x1b844,11,45),(98253,12,37),(5827,14,25),(7175,14,37),(1993,14,44),(3937,17,25),(5717,17,37),(93978,18,35),(75642,18,36),(1123,18,38),(59788,18,45),(22427,18,47),(20725,21,25),(404,23,38),(1854,23,43),(11195,23,47),(7810,24,24),(2514,24,25),(63254,24,35),(11215,24,36),(9711,25,29),(171,25,43),(32732,25,47),(6626,27,29),(0x1d78e,27,36),(847,27,38),(116,27,41),(44376,28,35),(9526,28,47),(6342,29,29),(830,29,38),(1342,29,43),(53582,29,46),(0x26ae4,30,36),(1105,30,38),(862,30,43),(61367,30,45),(29759,30,47),(12108,31,35),(1197,32,32),(19680,32,35),(1537,32,36),(29057,32,42),(526,32,43),(1819,32,47),(5203,34,46),(0x7e2d1,35,36),(53751,35,37),(629,35,40),(0x5f5bb,35,42),(3252,35,44),(88070,35,46),(0x224bc,35,47),(0x55998,36,37),(13539,36,40),(3201,36,43),(7424,36,44),(0x57403,36,45),(1942,37,38),(2623,37,43),(0x1b5d6,37,45),(79823,37,47),(1034,38,46),(84,40,44),(3188,40,45),(922,40,46),(703,41,46),(3849,42,43),(21,43,44),(994,43,46),(7472,44,45),(186,44,47),(53504,46,47),(1413,6,32),(13358,23,45),(126,28,38),(293,31,32)]
def sqs : List (SquareTerm 13) := [(0x1fe72,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0x2ac09,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x1e668,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(63420,![0,0,1,0,0,0,0,0,0,0,0,-1,0]),(0x200b4,![0,1,0,-1,0,0,0,0,0,0,0,0,0]),(23,![8,64,1,-32,-31,-25,19,8,-22,-22,56,-8,-18])]
def scale : ℕ := 2304
def width : ℕ := 50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t8 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N8

namespace W22Vega13.C09.N5
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t5
local instance : NeZero t5.length := ⟨by decide +kernel⟩
def p : Fin 12 → Policy t5.length := ![PolicyRadix.policy f 24 0x10001010001000101012702012e02030001cb86c702,PolicyRadix.policy f 24 0x101000100000100010000012e02012702030129c3f4e102,PolicyRadix.policy f 29 0x10001010001012b192701261907012e02030101000006bfc6bc02,PolicyRadix.policy f 131 0x98802098802010cb60200010cb6020023942a06a7260196df2502e0213f861d02e01a3f86194d8e0f46a8011e133c1202030003902d022c082b0f2a019625039022501b501402b80e1201d72503ae2403ae2201922001921801f6110c030106280201962d062b01962502ac2402ac223c1b3c1678123c0e0bd200140304de99891582,PolicyRadix.policy f 104 0x1b70201b70200520205120204ba24391d391b391839142012050d0300320201010101be2502fc2402fc224c204c184c116b0e050f262a090e040300202b39280b912516a22416a22202c01b02c01608f41204ba0e3213392d012b0a1b0a1602090305bad1d501e4,PolicyRadix.policy f 113 0x1b40202ca020102ca02059e24431d431b431843140712020d1e1202030102f2020000005f2d4b250196221e1b420e0a28253c243c222e20041d32180415041404122a116e0c1603010328020d8b2d432b07280d8b251a96241a9622059e1b059e160abc12059e0e14150317d196ea059e,PolicyRadix.policy f 84 0x100000001010001012c5a24282312180a0e0a06050d2d2e3f2c18ce2305e4222420121e0aa21d121c241a121605880e240d02f2190301022202052a05250a24022002180211040e3c02051103000005c48af612,PolicyRadix.policy f 118 0x1b70201b70200019e0205120204ba24391d391b391839142012050d03003202010101132b132607b62507b6240eec2201be2001be1b01be1801be1404ba1104ba0e1917262d020300202b39280b912516a22416a22202c01b02c01608f412780e3213392d012b0a1b0a16120e020b031ac2f3f501e4,PolicyRadix.policy f 234 0x378a02038602449002003efc2401b81d01b81b01b81801b8140a01b81230cc0904030100052423e42301ec1703b4140810ff2407c02311842203b42003b41b01c81901ec1301c81210030196e42e0196e42d04bc290196e4271099260394f1250196e4230193b61d578e193ca8180193b60f1e940d1419038212020344cc020b28020cf22d0b2b0cf2250cf22419e42204a6206e1d01dc1b05941801dc1406f01109ba0e180306e125059414059410060cf22e06912505941e05941d0594190a0313ab2d632b632813ab250bd22207de1b07de160fbc1207de0e021313ab240dc222040304b1f2b74dac,PolicyRadix.policy f 82 0x28027802015a02005a02010009267325682101f02002ca1d681a02ca1902ca0f01f00d1e130f2508180403000a2d0f2a192514220420041b0411100e101e241e2206200a180611140c0c03010121febe0196,PolicyRadix.policy f 208 0x11adc0252f202005e9c2402a21806e0143c120806e01d06e01b04be1806a4121adc090a0301000132fd2a49d1251cee215a9e20099e1d14b61a5a9e195eba1814b2136ab40f5eba0d09171d2c0a852502ac2208c41d0803011728021afa2d172b1afa251afa2435f42208fe2001e61d03cc1b0ae41803cc140eb01113e20e18030ec92e1afa2506a61e04fc190ae4140ae4100c0cb12e04be1e0ae41d05e819080348d42d02f42b02f42848d4250191a8221d881b1d88163a90121d880e01e3ac0005151d8824020305d0b5b001a1dc,PolicyRadix.policy f 146 0x29d0203d6020103f90202f224251d251b251825140a251202030102ac020002fe2b05bc2a03e72614c125089a1d089a190ab20f01a0940128110712020300012b01b92502f222581b720e020b01eb2d372532240a236422602060180a14681103860c021503014b2d022b2528461602f20e0a0b01aa2d072b01b92502f22402f2224a1b3c16019412021103029c97c405e4]
def pts : List (ProductTerm t5.length) := [(0xf19d81a,9,35),(0x1f43d660,9,36),(0x29be52f5,9,45),(0x93a55e6,11,36),(0xc1bf1,11,40),(0xcfe64c,11,43),(0x1f3e449,11,44),(0x41b3747f,11,45),(0x620c72d,12,24),(0x6674148b,12,34),(0x628b8c5,12,37),(0xd0f96,12,43),(0x1859237,12,44),(0x991a1f,14,25),(0x1be31fb,14,34),(0x84f7f1c,14,36),(0x12a518,14,43),(0x2a02cc,14,44),(0x3c8554a,16,37),(0x137748,16,43),(0xdb416,17,44),(0xe88bbc,18,24),(0x28dd7c2,18,29),(0x4d2a49f,18,34),(0x113c438,18,36),(0x1d39db,18,41),(0xa96f8b,18,44),(0xb94b3f,18,45),(0x53fb7b6,23,34),(0xb3aa9e,24,32),(0x407fcd8,24,34),(0x4e1bf3e,24,35),(0x2250f6,24,40),(0x1d256b,24,44),(0x28955a1,27,35),(0xcc870,29,32),(0x23bfc6e,29,35),(0xb5d40,29,40),(0xb9f0f,29,44),(0x78f0c,30,40),(0x26f8f08,31,34),(0x181f97,32,40),(0x1109afd,32,46),(0x182e8f2,34,40),(0xbce636,34,44),(0x1a6f0c13,34,46),(0x8d6333,36,37),(0x8bbd7f,36,40),(0x76453d,37,41),(0xe79552f,37,45),(0x1d512,38,40),(0x10bb9d1,40,45),(0x5c5020,43,46),(0xde6b05,10,37),(0xcad8f8,12,29),(0xbc1963,17,34),(0x57feae,20,34),(0x325f5,25,40),(0x9d2cb,29,38),(0x115c9be,34,36),(0x5cd38,37,38),(0x1e96bd,37,44),(0x3dea2,38,44),(0x49fd0,40,46)]
def sqs : List (SquareTerm 13) := [(24589,![16,4,13,-9,9,-3,-10,7,-57,31,-36,-30,64]),(297,![18,45,-14,-6,-11,-29,-13,4,-19,25,25,-64,52]),(2780,![147,141,-14,-53,-51,-256,191,-68,-18,-142,110,81,-169]),(10145,![55,-16,3,-176,138,-132,-61,111,-175,256,-29,-253,254]),(9122,![57,73,-45,-7,-90,66,18,38,-87,146,-19,-256,143]),(0x2de7a34,![3,0,-4,-3,4,-4,4,-3,-2,3,-1,1,0]),(2775,![80,119,11,141,-162,-93,-120,199,-2,-34,184,-256,73]),(0x2c1da,![4,1,9,-17,-8,24,5,-2,-10,64,-33,-41,21]),(0x1d2a85,![11,4,-2,-8,2,-11,5,1,-16,1,2,3,3]),(0x1da89,![11,22,3,-44,-64,27,22,10,23,9,27,33,-9]),(4407,![174,42,15,87,-172,-36,-62,219,-181,39,105,-228,256]),(18810,![51,16,-7,-21,-64,6,31,8,35,-53,34,31,-25]),(2838,![110,212,-48,54,-256,42,24,67,-87,114,140,-184,-31]),(0x344b0,![2,0,0,-10,7,-1,1,0,-13,16,-10,-5,12]),(0x5249e,![9,-2,6,2,3,-12,-6,11,-15,-16,3,-3,4])]
def scale : ℕ := 0x6e28224be071bc20b1390
def width : ℕ := 132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t5 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N5

namespace W22Vega13.C09.N6
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t6
local instance : NeZero t6.length := ⟨by decide +kernel⟩
def p : Fin 7 → Policy t6.length := ![PolicyRadix.policy f 34 0x100010100012e02012c282302151213080e0a0b2d0d0300010100001bddcb02,PolicyRadix.policy f 41 0x12e02012c2d230120131d011601130a0e010d5f0c321303000101000100010100000193faa802,PolicyRadix.policy f 179 0x1119d020dae2e262c0eec2305ac1d02b00e1dd80c0c4c1b020302bb0209bf240203ef2401ab1d01ab1b01ab1801ab1401ab120c03000ac602018712025dc22e092959d32702eeaa2356912211f72011f71b5a1a119d1911f71537ab1311f70f221903010104ba2d04ba2508f42201e42001e41801e41101e40e08f40c1001e41b020300242b01ab2821b32542e62442e62207ca1b02e8161adc120dae0e0a1306d72d1b2b01941b028e160209032ab5ae1adc,PolicyRadix.policy f 146 0x106aa020e882e04280cc02301c822282005f81d5015281003900e1c900c45a60a0b17042c0203058a0201a0240206d224751d751b751875147512020d030001c8020101012d2e0926028e255a24049c22121d12187e110e0e02e80c14028e2d481b280e0603001b2b1b2805a3250ac62402de22028e1b028e16049c12028e0e03c200051501872d01c822040364b6f10992,PolicyRadix.policy f 46 0x100012e020c04042c052a01d2230221541d02160211260e040d0a0b01d715030001010001000101000028a9d802,PolicyRadix.policy f 170 0x77ba020186d802478c2e02c52d422c1a2b1a284c96230284201ebc1d10a00e0193a20c1401812c03861401821006030102d42408901d089018089012084ecc2408901b0890140603000135c22e38eb2d03a02b03a0266c9a2335f41320c012050f05c62e04f12d2bae2320c02206c01e06c014029c130e030124c802000007a812022dda2d01ea2b01ea282dda255bb4245bb42212a41b12a41612a40e03bef0000515036ea1e801a2c0,PolicyRadix.policy f 92 0x37020132021424041d041b0418041404120c142402033202010012290c2602de2528213c20281a3c0d0f0f0418020300052e232d0a2514220220021d0a1b0611080e0213012619250a24322204180a11320c020f0301012af0ae50]
def pts : List (ProductTerm t6.length) := [(0x17c0f58,11,36),(0x763a77,11,37),(0x21f6d1,11,45),(0x43fa41,12,24),(0x728e97,12,37),(0x14d319,13,14),(0xe4b1a,13,37),(0x4e3ec,14,14),(0x225324,14,37),(95364,14,43),(97814,15,44),(84065,16,17),(0x109aa7,16,36),(0xfc9c5,16,37),(55115,16,38),(84904,16,44),(0x1af0b3,16,46),(0x8d402,17,18),(0x808a5,17,20),(0x2117da,17,27),(0xc6470f,17,36),(43830,17,40),(62348,17,44),(0x770ef,18,24),(75297,18,25),(0xde4c7,18,29),(0x1f31fa,18,35),(0x197bd,18,43),(0x2c9f3,18,44),(0x1e28f6,18,45),(0x11c89f,20,35),(0x4f47c,24,29),(0x122f69,24,34),(0x19fb15b,24,35),(0x3018f,24,44),(0x8f757,25,37),(0xb2f13,27,29),(96507,27,44),(0x574d6,29,31),(0x5b85ea,29,36),(0x2b25d,29,44),(0x2609a,29,46),(0x2b970,31,34),(0x443504,31,35),(78556,33,44),(0xfbc973,34,36),(0x86b092,35,36),(0xc35d11,36,37),(0x10eb81f,36,46),(20588,37,40),(0x40bc7,37,44),(87969,40,45),(0x80753,11,24),(0x40ed9,11,25),(0x94421,11,30),(0x9ebc0,11,31),(0x204a10,12,14),(0x164d69,12,20),(0x55131,12,44),(91517,13,44),(0x6c267,14,36),(32698,14,44),(0x379f7,16,45),(92261,17,29),(11728,18,38),(35177,19,44),(0x6cdbe,19,46),(0x39f59,20,32),(947,20,38),(26689,20,43),(3529,25,40),(0xaaef5,27,35),(0x70e39,30,37),(2781,35,37),(59098,35,40),(18715,37,38)]
def sqs : List (SquareTerm 13) := [(87,![82,153,-174,97,-51,82,45,83,-256,-225,0,256,120]),(36556,![6,-4,0,-5,4,-15,10,1,-9,8,3,12,-16]),(203,![39,-47,-23,15,3,-147,-72,117,-88,-86,167,-51,256]),(88750,![6,0,-4,2,-1,-3,7,1,-8,-10,1,16,-5]),(6048,![11,-9,-4,-7,7,-1,7,7,-16,16,-12,-2,2]),(2229,![20,-20,11,-14,22,-64,25,-23,14,13,4,35,15]),(0xd1713,![0,1,-1,0,-1,-2,1,2,-1,-4,4,1,-4]),(1895,![28,-34,-6,5,-3,-9,-6,42,-64,9,11,-10,47])]
def scale : ℕ := 0xb8180011000
def width : ℕ := 88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t6 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N6

namespace W22Vega13.C09
open FlatCases
theorem solve3 : AffineWireTree.Solves t3 goal := N3.conclusion
theorem solve7 : AffineWireTree.Solves t7 goal := N7.conclusion
theorem solve8 : AffineWireTree.Solves t8 goal := N8.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve7 solve8
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve5 : AffineWireTree.Solves t5 goal := N5.conclusion
theorem solve6 : AffineWireTree.Solves t6 goal := N6.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C09
#print axioms W22Vega13.C09.solve0
