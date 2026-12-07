import W854MiddleRange

/-! Additional uses of the original checked W854 slope-19 source. The segmented sieve is due to @tushargupta-hy. The trajectory proof and rank adapters are due to @tharunekam, for @Wrosoly's reduction of Khai-Hoan Nguyen-Dang's counterexample. -/
open scoped BigOperators
namespace W854.OriginalCover

private theorem cap_early1 : Nat.primeCounting 524288 = 43390 :=
  H2TargetRank.pi_from_fc (z := 524288) (k := 15430) (a := 262144)
    (b := 15429) (c := 41589) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary1 W854.SingleRank18.basePrimes

private theorem cap_early2 : Nat.primeCounting 1048576 = 82025 :=
  H2TargetRank.pi_from_fc (z := 1048576) (k := 15430) (a := 524288)
    (b := 15429) (c := 80224) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary2 W854.SingleRank18.basePrimes

private theorem cap_early3 : Nat.primeCounting 1572864 = 119268 :=
  H2TargetRank.pi_from_fc (z := 1572864) (k := 15430) (a := 786432)
    (b := 15429) (c := 117467) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary3 W854.SingleRank18.basePrimes

private theorem cap_early4 : Nat.primeCounting 2097152 = 155611 :=
  H2TargetRank.pi_from_fc (z := 2097152) (k := 15430) (a := 1048576)
    (b := 15429) (c := 153810) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary4 W854.SingleRank18.basePrimes

private theorem cap_early5 : Nat.primeCounting 2621440 = 191308 :=
  H2TargetRank.pi_from_fc (z := 2621440) (k := 15430) (a := 1310720)
    (b := 15429) (c := 189507) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary5 W854.SingleRank18.basePrimes

private theorem cap_early6 : Nat.primeCounting 3145728 = 226549 :=
  H2TargetRank.pi_from_fc (z := 3145728) (k := 15430) (a := 1572864)
    (b := 15429) (c := 224748) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary6 W854.SingleRank18.basePrimes

private theorem cap_early7 : Nat.primeCounting 3670016 = 261378 :=
  H2TargetRank.pi_from_fc (z := 3670016) (k := 15430) (a := 1835008)
    (b := 15429) (c := 259577) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary7 W854.SingleRank18.basePrimes

private theorem cap_early8 : Nat.primeCounting 4194304 = 295947 :=
  H2TargetRank.pi_from_fc (z := 4194304) (k := 15430) (a := 2097152)
    (b := 15429) (c := 294146) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary8 W854.SingleRank18.basePrimes

private theorem cap_early10 : Nat.primeCounting 5242880 = 364195 :=
  H2TargetRank.pi_from_fc (z := 5242880) (k := 15430) (a := 2621440)
    (b := 15429) (c := 362394) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary10 W854.SingleRank18.basePrimes

private theorem cap_early12 : Nat.primeCounting 6291456 = 431502 :=
  H2TargetRank.pi_from_fc (z := 6291456) (k := 15430) (a := 3145728)
    (b := 15429) (c := 429701) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary12 W854.SingleRank18.basePrimes

private theorem cap_early14 : Nat.primeCounting 7340032 = 498177 :=
  H2TargetRank.pi_from_fc (z := 7340032) (k := 15430) (a := 3670016)
    (b := 15429) (c := 496376) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary14 W854.SingleRank18.basePrimes

private theorem cap_early16 : Nat.primeCounting 8388608 = 564163 :=
  H2TargetRank.pi_from_fc (z := 8388608) (k := 15430) (a := 4194304)
    (b := 15429) (c := 562362) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary16 W854.SingleRank18.basePrimes

private theorem cap_early20 : Nat.primeCounting 10485760 = 694716 :=
  H2TargetRank.pi_from_fc (z := 10485760) (k := 15430) (a := 5242880)
    (b := 15429) (c := 692915) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary20 W854.SingleRank18.basePrimes

private theorem cap_early23 : Nat.primeCounting 12058624 = 791652 :=
  H2TargetRank.pi_from_fc (z := 12058624) (k := 15430) (a := 6029312)
    (b := 15429) (c := 789851) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary23 W854.SingleRank18.basePrimes

private theorem cap_early27 : Nat.primeCounting 14155776 = 919552 :=
  H2TargetRank.pi_from_fc (z := 14155776) (k := 15430) (a := 7077888)
    (b := 15429) (c := 917751) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary27 W854.SingleRank18.basePrimes

private theorem cap_early32 : Nat.primeCounting 16777216 = 1077871 :=
  H2TargetRank.pi_from_fc (z := 16777216) (k := 15430) (a := 8388608)
    (b := 15429) (c := 1076070) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary32 W854.SingleRank18.basePrimes

private theorem cap_early39 : Nat.primeCounting 20447232 = 1297106 :=
  H2TargetRank.pi_from_fc (z := 20447232) (k := 15430) (a := 10223616)
    (b := 15429) (c := 1295305) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary39 W854.SingleRank18.basePrimes

private theorem cap_early46 : Nat.primeCounting 24117248 = 1514022 :=
  H2TargetRank.pi_from_fc (z := 24117248) (k := 15430) (a := 12058624)
    (b := 15429) (c := 1512221) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary46 W854.SingleRank18.basePrimes

private theorem cap_early54 : Nat.primeCounting 28311552 = 1759651 :=
  H2TargetRank.pi_from_fc (z := 28311552) (k := 15430) (a := 14155776)
    (b := 15429) (c := 1757850) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary54 W854.SingleRank18.basePrimes

private theorem cap_early64 : Nat.primeCounting 33554432 = 2063689 :=
  H2TargetRank.pi_from_fc (z := 33554432) (k := 15430) (a := 16777216)
    (b := 15429) (c := 2061888) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary64 W854.SingleRank18.basePrimes

private theorem cap_early77 : Nat.primeCounting 40370176 = 2454858 :=
  H2TargetRank.pi_from_fc (z := 40370176) (k := 15430) (a := 20185088)
    (b := 15429) (c := 2453057) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary77 W854.SingleRank18.basePrimes

private theorem cap_early91 : Nat.primeCounting 47710208 = 2871770 :=
  H2TargetRank.pi_from_fc (z := 47710208) (k := 15430) (a := 23855104)
    (b := 15429) (c := 2869969) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary91 W854.SingleRank18.basePrimes

private theorem cap_early108 : Nat.primeCounting 56623104 = 3373243 :=
  H2TargetRank.pi_from_fc (z := 56623104) (k := 15430) (a := 28311552)
    (b := 15429) (c := 3371442) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary108 W854.SingleRank18.basePrimes

private theorem cap_early128 : Nat.primeCounting 67108864 = 3957809 :=
  H2TargetRank.pi_from_fc (z := 67108864) (k := 15430) (a := 33554432)
    (b := 15429) (c := 3956008) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary128 W854.SingleRank18.basePrimes

private theorem cap_early153 : Nat.primeCounting 80216064 = 4681194 :=
  H2TargetRank.pi_from_fc (z := 80216064) (k := 15430) (a := 40108032)
    (b := 15429) (c := 4679393) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary153 W854.SingleRank18.basePrimes

private theorem cap_early182 : Nat.primeCounting 95420416 = 5512603 :=
  H2TargetRank.pi_from_fc (z := 95420416) (k := 15430) (a := 47710208)
    (b := 15429) (c := 5510802) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary182 W854.SingleRank18.basePrimes

private theorem cap_early216 : Nat.primeCounting 113246208 = 6478392 :=
  H2TargetRank.pi_from_fc (z := 113246208) (k := 15430) (a := 56623104)
    (b := 15429) (c := 6476591) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary216 W854.SingleRank18.basePrimes

private theorem cap_early256 : Nat.primeCounting 134217728 = 7603553 :=
  H2TargetRank.pi_from_fc (z := 134217728) (k := 15430) (a := 67108864)
    (b := 15429) (c := 7601752) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary256 W854.SingleRank18.basePrimes

private theorem cap_early305 : Nat.primeCounting 159907840 = 8969570 :=
  H2TargetRank.pi_from_fc (z := 159907840) (k := 15430) (a := 79953920)
    (b := 15429) (c := 8967769) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary305 W854.SingleRank18.basePrimes

private theorem cap_early363 : Nat.primeCounting 190316544 = 10572091 :=
  H2TargetRank.pi_from_fc (z := 190316544) (k := 15430) (a := 95158272)
    (b := 15429) (c := 10570290) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary363 W854.SingleRank18.basePrimes

private theorem cap_early431 : Nat.primeCounting 225968128 = 12433091 :=
  H2TargetRank.pi_from_fc (z := 225968128) (k := 15430) (a := 112984064)
    (b := 15429) (c := 12431290) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary431 W854.SingleRank18.basePrimes

private theorem cap_late58 : Nat.primeCounting 268435456 = 14630843 :=
  H2TargetRank.pi_from_fc (z := 268435456) (k := 24299) (a := 134217728)
    (b := 24298) (c := 14628144) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary58 W854.LastRank19.basePrimes

private theorem cap_late155 : Nat.primeCounting 319291392 = 17239027 :=
  H2TargetRank.pi_from_fc (z := 319291392) (k := 24299) (a := 159645696)
    (b := 24298) (c := 17236328) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary155 W854.LastRank19.basePrimes

private theorem cap_late271 : Nat.primeCounting 380108800 = 20330906 :=
  H2TargetRank.pi_from_fc (z := 380108800) (k := 24299) (a := 190054400)
    (b := 24298) (c := 20328207) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary271 W854.LastRank19.basePrimes

private theorem cap_late408 : Nat.primeCounting 451936256 = 23950156 :=
  H2TargetRank.pi_from_fc (z := 451936256) (k := 24299) (a := 225968128)
    (b := 24298) (c := 23947457) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary408 W854.LastRank19.basePrimes

private theorem cap_late570 : Nat.primeCounting 536870912 = 28192750 :=
  H2TargetRank.pi_from_fc (z := 536870912) (k := 24299) (a := 268435456)
    (b := 24298) (c := 28190051) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary570 W854.LastRank19.basePrimes

private theorem cap_early26 : Nat.primeCounting 13631488 = 887642 :=
  H2TargetRank.pi_from_fc (z := 13631488) (k := 15430) (a := 6815744)
    (b := 15429) (c := 885841) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary26 W854.SingleRank18.basePrimes

private theorem cap_early34 : Nat.primeCounting 17825792 = 1140879 :=
  H2TargetRank.pi_from_fc (z := 17825792) (k := 15430) (a := 8912896)
    (b := 15429) (c := 1139078) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary34 W854.SingleRank18.basePrimes

private theorem cap_early43 : Nat.primeCounting 22544384 = 1421284 :=
  H2TargetRank.pi_from_fc (z := 22544384) (k := 15430) (a := 11272192)
    (b := 15429) (c := 1419483) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary43 W854.SingleRank18.basePrimes

private theorem cap_early68 : Nat.primeCounting 35651584 = 2184255 :=
  H2TargetRank.pi_from_fc (z := 35651584) (k := 15430) (a := 17825792)
    (b := 15429) (c := 2182454) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary68 W854.SingleRank18.basePrimes

private theorem cap_early85 : Nat.primeCounting 44564480 = 2693393 :=
  H2TargetRank.pi_from_fc (z := 44564480) (k := 15430) (a := 22282240)
    (b := 15429) (c := 2691592) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary85 W854.SingleRank18.basePrimes

private theorem cap_early107 : Nat.primeCounting 56098816 = 3343885 :=
  H2TargetRank.pi_from_fc (z := 56098816) (k := 15430) (a := 28049408)
    (b := 15429) (c := 3342084) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary107 W854.SingleRank18.basePrimes

private theorem cap_early135 : Nat.primeCounting 70778880 = 4161148 :=
  H2TargetRank.pi_from_fc (z := 70778880) (k := 15430) (a := 35389440)
    (b := 15429) (c := 4159347) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary135 W854.SingleRank18.basePrimes

private theorem cap_early171 : Nat.primeCounting 89653248 = 5198132 :=
  H2TargetRank.pi_from_fc (z := 89653248) (k := 15430) (a := 44826624)
    (b := 15429) (c := 5196331) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary171 W854.SingleRank18.basePrimes

private theorem cap_early219 : Nat.primeCounting 114819072 = 6562911 :=
  H2TargetRank.pi_from_fc (z := 114819072) (k := 15430) (a := 57409536)
    (b := 15429) (c := 6561110) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary219 W854.SingleRank18.basePrimes

private theorem cap_early283 : Nat.primeCounting 148373504 = 8358040 :=
  H2TargetRank.pi_from_fc (z := 148373504) (k := 15430) (a := 74186752)
    (b := 15429) (c := 8356239) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary283 W854.SingleRank18.basePrimes

private theorem cap_early370 : Nat.primeCounting 193986560 = 10764338 :=
  H2TargetRank.pi_from_fc (z := 193986560) (k := 15430) (a := 96993280)
    (b := 15429) (c := 10762537) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary370 W854.SingleRank18.basePrimes

private theorem cap_late35 : Nat.primeCounting 256376832 = 14008913 :=
  H2TargetRank.pi_from_fc (z := 256376832) (k := 24299) (a := 128188416)
    (b := 24298) (c := 14006214) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary35 W854.LastRank19.basePrimes

private theorem cap_late201 : Nat.primeCounting 343408640 = 18468207 :=
  H2TargetRank.pi_from_fc (z := 343408640) (k := 24299) (a := 171704320)
    (b := 24298) (c := 18465508) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary201 W854.LastRank19.basePrimes

private theorem cap_late436 : Nat.primeCounting 466616320 = 24686297 :=
  H2TargetRank.pi_from_fc (z := 466616320) (k := 24299) (a := 233308160)
    (b := 24298) (c := 24683598) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary436 W854.LastRank19.basePrimes

private theorem cap_late672 : Nat.primeCounting 590348288 = 30846804 :=
  H2TargetRank.pi_from_fc (z := 590348288) (k := 24299) (a := 295174144)
    (b := 24298) (c := 30844105) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary672 W854.LastRank19.basePrimes

private def quarterCuts (i : ℕ) : ℕ :=
  ([1,1,1,1,2,2,3,3,4,5,6,7,9,11,13,15,19,22,26,31,38,45,53,63,76,90,107,127,152,181,215,255,304,362,430,511,608,724,861,1023,1217,1448,1722,2047,2435,2896,3444,4095,4870,5792,6888,8191,9741,11585,13777,16383,19483,23170,27554,32767,38967,46340,55108,65535,77935,524288,524288,524288,524288,524288,524288,524288,524288,524288,524288,524288,1048576,1048576,1048576,1048576,1572864,1572864,2097152,2097152,2621440,3145728,3670016,4194304,5242880,6291456,7340032,8388608,10485760,12058624,14155776,16777216,20447232,24117248,28311552,33554432,40370176,47710208,56623104,67108864,80216064,95420416,113246208,134217728,159907840,190316544,225968128,268435456,319291392,380108800,451936256,536870912] : List ℕ).getD i 0

private def quarterCaps (i : ℕ) : ℕ :=
  ([2,2,2,2,3,3,4,4,5,6,7,8,10,12,14,16,20,23,27,32,39,46,54,64,77,91,108,128,153,182,216,256,305,363,431,512,609,725,862,1024,1218,1449,1723,2048,2436,2897,3445,4096,4871,5793,6889,8192,9742,11586,13778,16384,19484,23171,27555,35791,35791,35791,35791,41551,41551,43390,43390,43390,43390,43390,43390,43390,43390,43390,43390,43390,82025,82025,82025,82025,119268,119268,155611,155611,191308,226549,261378,295947,364195,431502,498177,564163,694716,791652,919552,1077871,1297106,1514022,1759651,2063689,2454858,2871770,3373243,3957809,4681194,5512603,6478392,7603553,8969570,10572091,12433091,14630843,17239027,20330906,23950156,28192750] : List ℕ).getD i 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem quarter_ranks (i : ℕ) (h : i < 116) :
    Nat.primeCounting (quarterCuts i) ≤ quarterCaps i := by
  interval_cases i
  · exact rank_upper30030 1
  · exact rank_upper30030 1
  · exact rank_upper30030 1
  · exact rank_upper30030 1
  · exact rank_upper30030 2
  · exact rank_upper30030 2
  · exact rank_upper30030 3
  · exact rank_upper30030 3
  · exact rank_upper30030 4
  · exact rank_upper30030 5
  · exact rank_upper30030 6
  · exact rank_upper30030 7
  · exact rank_upper30030 9
  · exact rank_upper30030 11
  · exact rank_upper30030 13
  · exact rank_upper30030 15
  · exact rank_upper30030 19
  · exact rank_upper30030 22
  · exact rank_upper30030 26
  · exact rank_upper30030 31
  · exact rank_upper30030 38
  · exact rank_upper30030 45
  · exact rank_upper30030 53
  · exact rank_upper30030 63
  · exact rank_upper30030 76
  · exact rank_upper30030 90
  · exact rank_upper30030 107
  · exact rank_upper30030 127
  · exact rank_upper30030 152
  · exact rank_upper30030 181
  · exact rank_upper30030 215
  · exact rank_upper30030 255
  · exact rank_upper30030 304
  · exact rank_upper30030 362
  · exact rank_upper30030 430
  · exact rank_upper30030 511
  · exact rank_upper30030 608
  · exact rank_upper30030 724
  · exact rank_upper30030 861
  · exact rank_upper30030 1023
  · exact rank_upper30030 1217
  · exact rank_upper30030 1448
  · exact rank_upper30030 1722
  · exact rank_upper30030 2047
  · exact rank_upper30030 2435
  · exact rank_upper30030 2896
  · exact rank_upper30030 3444
  · exact rank_upper30030 4095
  · exact rank_upper30030 4870
  · exact rank_upper30030 5792
  · exact rank_upper30030 6888
  · exact rank_upper30030 8191
  · exact rank_upper30030 9741
  · exact rank_upper30030 11585
  · exact rank_upper30030 13777
  · exact rank_upper30030 16383
  · exact rank_upper30030 19483
  · exact rank_upper30030 23170
  · exact rank_upper30030 27554
  · exact rank_upper30030 32767
  · exact rank_upper30030 38967
  · exact rank_upper30030 46340
  · exact rank_upper30030 55108
  · exact rank_upper30030 65535
  · exact rank_upper30030 77935
  · exact cap_early1.le
  · exact cap_early1.le
  · exact cap_early1.le
  · exact cap_early1.le
  · exact cap_early1.le
  · exact cap_early1.le
  · exact cap_early1.le
  · exact cap_early1.le
  · exact cap_early1.le
  · exact cap_early1.le
  · exact cap_early1.le
  · exact cap_early2.le
  · exact cap_early2.le
  · exact cap_early2.le
  · exact cap_early2.le
  · exact cap_early3.le
  · exact cap_early3.le
  · exact cap_early4.le
  · exact cap_early4.le
  · exact cap_early5.le
  · exact cap_early6.le
  · exact cap_early7.le
  · exact cap_early8.le
  · exact cap_early10.le
  · exact cap_early12.le
  · exact cap_early14.le
  · exact cap_early16.le
  · exact cap_early20.le
  · exact cap_early23.le
  · exact cap_early27.le
  · exact cap_early32.le
  · exact cap_early39.le
  · exact cap_early46.le
  · exact cap_early54.le
  · exact cap_early64.le
  · exact cap_early77.le
  · exact cap_early91.le
  · exact cap_early108.le
  · exact cap_early128.le
  · exact cap_early153.le
  · exact cap_early182.le
  · exact cap_early216.le
  · exact cap_early256.le
  · exact cap_early305.le
  · exact cap_early363.le
  · exact cap_early431.le
  · exact cap_late58.le
  · exact cap_late155.le
  · exact cap_late271.le
  · exact cap_late408.le
  · exact cap_late570.le

private theorem quarter_thresholds : ∀ i : Fin 116,
    2^(i.val+1) ≤ (quarterCuts i.val+1)^4 := by decide +kernel

private theorem quarter_upper (n e : ℕ) (h : e ≤ 116) :
    e*Nat.primeCounting n ≤ 8*n + ∑ i ∈ Finset.range e, quarterCaps i := by
  have weights := weighted_upper n 4 e quarterCuts (fun i hi =>
    quarter_thresholds ⟨i, lt_of_lt_of_le hi h⟩)
  have caps := Finset.sum_le_sum (s := Finset.range e) (fun i hi =>
    quarter_ranks i (lt_of_lt_of_le (Finset.mem_range.mp hi) h))
  exact weights.trans (Nat.add_le_add_left caps _)

theorem slope_fourteen {m : ℕ} (hm : 0 < m) : Nat.primeCounting (argument 14 m) < m := by
  by_contra! possible
  by_cases zero : argument 14 m = 0
  · simp [zero] at possible
    omega
  have arg : argument 14 m + 20868473 = 14*(m+1322164) := by
    unfold argument at zero ⊢
    omega
  have l := quarter_upper (argument 14 m) 93 (by decide)
  have h := quarter_upper (argument 14 m) 116 (le_refl _)
  have sl : (∑ i ∈ Finset.range 93, quarterCaps i) = 5282553 := by decide +kernel
  have sh : (∑ i ∈ Finset.range 116, quarterCaps i) = 187957952 := by decide +kernel
  rw [sl] at l
  rw [sh] at h
  have lo : 714888 ≤ m := by omega
  have hi : m ≤ 42273134 := by omega
  have exclude {x v : ℕ} (rank : Nat.primeCounting x = v)
      (before : argument 14 m ≤ x) (after : v < m) : False := by
    have bound := Nat.monotone_primeCounting before
    rw [rank] at bound
    omega
  by_cases h0 : m ≤ 917424
  · exact exclude cap_early20 (by omega) (by omega)
  by_cases h1 : m ≤ 1142118
  · exact exclude cap_early26 (by omega) (by omega)
  by_cases h2 : m ≤ 1441712
  · exact exclude cap_early34 (by omega) (by omega)
  by_cases h3 : m ≤ 1778754
  · exact exclude cap_early43 (by omega) (by omega)
  by_cases h4 : m ≤ 2190694
  · exact exclude cap_early54 (by omega) (by omega)
  by_cases h5 : m ≤ 2714982
  · exact exclude cap_early68 (by omega) (by omega)
  by_cases h6 : m ≤ 3351618
  · exact exclude cap_early85 (by omega) (by omega)
  by_cases h7 : m ≤ 4175499
  · exact exclude cap_early107 (by omega) (by omega)
  by_cases h8 : m ≤ 5224075
  · exact exclude cap_early135 (by omega) (by omega)
  by_cases h9 : m ≤ 6572244
  · exact exclude cap_early171 (by omega) (by omega)
  by_cases h10 : m ≤ 8369803
  · exact exclude cap_early219 (by omega) (by omega)
  by_cases h11 : m ≤ 10766548
  · exact exclude cap_early283 (by omega) (by omega)
  by_cases h12 : m ≤ 14024624
  · exact exclude cap_early370 (by omega) (by omega)
  by_cases h13 : m ≤ 18481072
  · exact exclude cap_late35 (by omega) (by omega)
  by_cases h14 : m ≤ 24697629
  · exact exclude cap_late201 (by omega) (by omega)
  by_cases h15 : m ≤ 33498178
  · exact exclude cap_late436 (by omega) (by omega)
  exact exclude cap_late672 (by omega) (by omega)

theorem original_of_15_through_46
    (remaining : ∀ k : ℕ, 15 ≤ k → k ≤ 46 → originalBlockGoal k) :
    OMA.R_OeisA247824_conjecture_2_R1.H2 := by
  apply original_of_14_through_46
  intro k bottom top
  by_cases e : k = 14
  · subst k
    refine ⟨(Finset.Icc 1 1748116320731).image (fun m : ℕ => (m,m)), ?_, ?_⟩
    · intro m lo hi
      exact ⟨(m,m),Finset.mem_image.mpr ⟨m,Finset.mem_Icc.mpr ⟨lo,by omega⟩,rfl⟩, le_refl _,le_refl _⟩
    · intro b hb
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hb
      exact Or.inl (slope_fourteen (Finset.mem_Icc.mp hm).1)
  · exact remaining k (by omega) top

end W854.OriginalCover

#print axioms W854.OriginalCover.slope_fourteen
#print axioms W854.OriginalCover.original_of_15_through_46
