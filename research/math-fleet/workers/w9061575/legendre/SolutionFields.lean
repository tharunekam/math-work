import FoldFields
import CommonPrimeTest

namespace A257926Finite.Legendre

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked)
open FoldFields (tested extend)

private theorem at_small (rank p : ℕ) (h : p < 200000 ∧ 0 < rank ∧
    primePrefix p = rank-1 ∧ primePrefix (p+1) = rank) : prime rank = p := by
  obtain ⟨hb, hr, h0, h1⟩ := h
  have c0 := (primePrefix_correct (n:=p) (by omega)).trans h0
  have c1 := (primePrefix_correct (n:=p+1) (by omega)).trans h1
  have hp : p.Prime := (Nat.count_succ_eq_succ_count_iff (p:=Nat.Prime) (n:=p)).mp (by omega)
  exact prime_at_of_count hp c0

private theorem ranked_211 : prime 47 = 211 := at_small 47 211 (by decide +kernel)

private theorem ranked_227 : prime 49 = 227 := at_small 49 227 (by decide +kernel)

private theorem ranked_229 : prime 50 = 229 := at_small 50 229 (by decide +kernel)

private theorem ranked_271 : prime 58 = 271 := at_small 58 271 (by decide +kernel)

private theorem ranked_281 : prime 60 = 281 := at_small 60 281 (by decide +kernel)

private theorem ranked_311 : prime 64 = 311 := at_small 64 311 (by decide +kernel)

private theorem ranked_331 : prime 67 = 331 := at_small 67 331 (by decide +kernel)

private theorem ranked_337 : prime 68 = 337 := at_small 68 337 (by decide +kernel)

private theorem ranked_353 : prime 71 = 353 := at_small 71 353 (by decide +kernel)

private theorem ranked_401 : prime 79 = 401 := at_small 79 401 (by decide +kernel)

private theorem ranked_409 : prime 80 = 409 := at_small 80 409 (by decide +kernel)

private theorem ranked_419 : prime 81 = 419 := at_small 81 419 (by decide +kernel)

private theorem ranked_421 : prime 82 = 421 := at_small 82 421 (by decide +kernel)

private theorem ranked_433 : prime 84 = 433 := at_small 84 433 (by decide +kernel)

private theorem ranked_569 : prime 104 = 569 := at_small 104 569 (by decide +kernel)

private theorem ranked_593 : prime 108 = 593 := at_small 108 593 (by decide +kernel)

private theorem ranked_613 : prime 112 = 613 := at_small 112 613 (by decide +kernel)

private theorem ranked_743 : prime 132 = 743 := at_small 132 743 (by decide +kernel)

private theorem ranked_827 : prime 144 = 827 := at_small 144 827 (by decide +kernel)

private theorem ranked_881 : prime 152 = 881 := at_small 152 881 (by decide +kernel)

private theorem ranked_911 : prime 156 = 911 := at_small 156 911 (by decide +kernel)

private theorem ranked_977 : prime 165 = 977 := at_small 165 977 (by decide +kernel)

private theorem ranked_1019 : prime 171 = 1019 := at_small 171 1019 (by decide +kernel)

private theorem ranked_1367 : prime 219 = 1367 := at_small 219 1367 (by decide +kernel)

private theorem ranked_1453 : prime 231 = 1453 := at_small 231 1453 (by decide +kernel)

private theorem ranked_1579 : prime 249 = 1579 := at_small 249 1579 (by decide +kernel)

private theorem ranked_1613 : prime 255 = 1613 := at_small 255 1613 (by decide +kernel)

private theorem ranked_1627 : prime 258 = 1627 := at_small 258 1627 (by decide +kernel)

private theorem ranked_1657 : prime 260 = 1657 := at_small 260 1657 (by decide +kernel)

private theorem ranked_1783 : prime 276 = 1783 := at_small 276 1783 (by decide +kernel)

private theorem ranked_1811 : prime 280 = 1811 := at_small 280 1811 (by decide +kernel)

private theorem ranked_2011 : prime 305 = 2011 := at_small 305 2011 (by decide +kernel)

private theorem ranked_2087 : prime 315 = 2087 := at_small 315 2087 (by decide +kernel)

private theorem ranked_2137 : prime 322 = 2137 := at_small 322 2137 (by decide +kernel)

private theorem ranked_2383 : prime 354 = 2383 := at_small 354 2383 (by decide +kernel)

private theorem ranked_3181 : prime 450 = 3181 := at_small 450 3181 (by decide +kernel)

private theorem ranked_3571 : prime 500 = 3571 := at_small 500 3571 (by decide +kernel)

private theorem ranked_3697 : prime 516 = 3697 := at_small 516 3697 (by decide +kernel)

private theorem ranked_4073 : prime 561 = 4073 := at_small 561 4073 (by decide +kernel)

private theorem ranked_4337 : prime 592 = 4337 := at_small 592 4337 (by decide +kernel)

private theorem ranked_4657 : prime 630 = 4657 := at_small 630 4657 (by decide +kernel)

private theorem ranked_5101 : prime 682 = 5101 := at_small 682 5101 (by decide +kernel)

private theorem ranked_5171 : prime 689 = 5171 := at_small 689 5171 (by decide +kernel)

private theorem ranked_5939 : prime 780 = 5939 := at_small 780 5939 (by decide +kernel)

private theorem ranked_6359 : prime 828 = 6359 := at_small 828 6359 (by decide +kernel)

private theorem ranked_6619 : prime 855 = 6619 := at_small 855 6619 (by decide +kernel)

private theorem ranked_6701 : prime 864 = 6701 := at_small 864 6701 (by decide +kernel)

private theorem ranked_6857 : prime 882 = 6857 := at_small 882 6857 (by decide +kernel)

private theorem ranked_8521 : prime 1062 = 8521 := at_small 1062 8521 (by decide +kernel)

private theorem ranked_8971 : prime 1116 = 8971 := at_small 1116 8971 (by decide +kernel)

private theorem ranked_9871 : prime 1218 = 9871 := at_small 1218 9871 (by decide +kernel)

private theorem ranked_11717 : prime 1406 = 11717 := at_small 1406 11717 (by decide +kernel)

private theorem ranked_15607 : prime 1820 = 15607 := at_small 1820 15607 (by decide +kernel)

private theorem ranked_17669 : prime 2030 = 17669 := at_small 2030 17669 (by decide +kernel)

private theorem ranked_17783 : prime 2040 = 17783 := at_small 2040 17783 (by decide +kernel)

private theorem ranked_18133 : prime 2079 = 18133 := at_small 2079 18133 (by decide +kernel)

private theorem ranked_19661 : prime 2226 = 19661 := at_small 2226 19661 (by decide +kernel)

private theorem ranked_20747 : prime 2336 = 20747 := at_small 2336 20747 (by decide +kernel)

private theorem ranked_23567 : prime 2622 = 23567 := at_small 2622 23567 (by decide +kernel)

private theorem ranked_30047 : prime 3249 = 30047 := at_small 3249 30047 (by decide +kernel)

private theorem ranked_30469 : prime 3290 = 30469 := at_small 3290 30469 (by decide +kernel)

private theorem ranked_33377 : prime 3575 = 33377 := at_small 3575 33377 (by decide +kernel)

private theorem ranked_37397 : prime 3960 = 37397 := at_small 3960 37397 (by decide +kernel)

private theorem ranked_39113 : prime 4118 = 39113 := at_small 4118 39113 (by decide +kernel)

private theorem ranked_41849 : prime 4374 = 41849 := at_small 4374 41849 (by decide +kernel)

private theorem ranked_45887 : prime 4753 = 45887 := at_small 4753 45887 (by decide +kernel)

private theorem ranked_69493 : prime 6900 = 69493 := at_small 6900 69493 (by decide +kernel)

private theorem ranked_74611 : prime 7360 = 74611 := at_small 7360 74611 (by decide +kernel)

private theorem ranked_75611 : prime 7448 = 75611 := at_small 7448 75611 (by decide +kernel)

private theorem ranked_76243 : prime 7503 = 76243 := at_small 7503 76243 (by decide +kernel)

private theorem ranked_85601 : prime 8330 = 85601 := at_small 8330 85601 (by decide +kernel)

private theorem ranked_92243 : prime 8910 = 92243 := at_small 8910 92243 (by decide +kernel)

private theorem ranked_94613 : prime 9126 = 94613 := at_small 9126 94613 (by decide +kernel)

private theorem ranked_125683 : prime 11792 = 125683 := at_small 11792 125683 (by decide +kernel)

private theorem ranked_126011 : prime 11820 = 126011 := at_small 11820 126011 (by decide +kernel)

private theorem ranked_144271 : prime 13363 = 144271 := at_small 13363 144271 (by decide +kernel)

private theorem ranked_151153 : prime 13944 = 151153 := at_small 13944 151153 (by decide +kernel)

private theorem ranked_175937 : prime 15984 = 175937 := at_small 15984 175937 (by decide +kernel)

private def v0 (j : ℕ) : ℕ := (0x1e7000fc8008d800510002d500185000df8008ac00000000000000000000000000 >>> (21*j))%2097152
private abbrev p0 := Packet 219187

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h0_0 : p0 0 86 26092 := tested v0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_219187 : prime 19544 = 219187 :=
  ranked 86 219187 19544 26092 (certify 219187 (by decide +kernel)) (by decide +kernel)
    h0_0 (by decide +kernel)

private def v1 (j : ℕ) : ℕ := (0x4ae0029200158000c2400702003f10021d80136400c1000000000000000000000000000 >>> (21*j))%2097152
private abbrev p1 := Packet 304009

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1_0 : p1 0 96 36949 := tested v1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_304009 : prime 26322 = 304009 :=
  ranked 96 304009 26322 36949 (certify 304009 (by decide +kernel)) (by decide +kernel)
    h1_0 (by decide +kernel)

private def v2 (j : ℕ) : ℕ := (0x16a800bb40063c00375001d280107c009800055b002e3801a780106800000000000000000000000000 >>> (21*j))%2097152
private abbrev p2 := Packet 412589

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h2_0 : p2 0 111 51032 := tested v2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_412589 : prime 34816 = 412589 :=
  ranked 111 412589 34816 51032 (certify 412589 (by decide +kernel)) (by decide +kernel)
    h2_0 (by decide +kernel)

private def v3 (j : ℕ) : ℕ := (0xe240078c003f6002290011f8009a600563002d60019d800ef80086a0048b002988019b200000000000000000000000000 >>> (21*j))%2097152
private abbrev p3 := Packet 645083

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3_0 : p3 0 128 81669 := tested v3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3_1 : p3 0 134 81725 := extend v3 6 56 h3_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_645083 : prime 52456 = 645083 :=
  ranked 134 645083 52456 81725 (certify 645083 (by decide +kernel)) (by decide +kernel)
    h3_1 (by decide +kernel)

private def v4 (j : ℕ) : ℕ := (0xe7c007c0004160023a80128c009fa00591002ee001ab400f78008b4004b2002aec01a8e00000000000000000000000000 >>> (21*j))%2097152
private abbrev p4 := Packet 666529

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4_0 : p4 0 128 84488 := tested v4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4_1 : p4 0 136 84580 := extend v4 8 92 h4_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_666529 : prime 54060 = 666529 :=
  ranked 136 666529 54060 84580 (certify 666529 (by decide +kernel)) (by decide +kernel)
    h4_1 (by decide +kernel)

private def v5 (j : ℕ) : ℕ := (0x2038011840097400500002b98016b000c32006d40039a0020e80130600aae005c48034b80209600000000000000000000000000 >>> (21*j))%2097152
private abbrev p5 := Packet 817757

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h5_0 : p5 0 128 104303 := tested v5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h5_1 : p5 0 149 104826 := extend v5 21 523 h5_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_817757 : prime 65250 = 817757 :=
  ranked 149 817757 65250 104826 (certify 817757 (by decide +kernel)) (by decide +kernel)
    h5_1 (by decide +kernel)

private def v6 (j : ℕ) : ℕ := (0x866004450023b80127200a660056e002c900175e00c0a006560037f001e6e01045008f5804b1002878016b500bfb006d1c03f020234e012fb80ace806a8a00000000000000000000000000 >>> (21*j))%2097152
private abbrev p6 := Packet 2675039

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_0 : p6 0 128 342016 := tested v6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_1 : p6 0 253 361172 := extend v6 125 19156 h6_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2675039 : prime 194938 = 2675039 :=
  ranked 253 2675039 194938 361172 (certify 2675039 (by decide +kernel)) (by decide +kernel)
    h6_1 (by decide +kernel)

private def v7 (j : ℕ) : ℕ := (0x26980138c00a7900551802c940171a00d0d006d200383401d8000f36008058046f002696014a600b59805f080335601cc100f2b808a2004fac02ca4017fc80da600869000000000000000000000000000 >>> (21*j))%2097152
private abbrev p7 := Packet 3379289

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_0 : p7 0 128 430824 := tested v7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_1 : p7 0 256 459803 := extend v7 128 28979 h7_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_2 : p7 0 277 460307 := extend v7 21 504 h7_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3379289 : prime 242164 = 3379289 :=
  ranked 277 3379289 242164 460307 (certify 3379289 (by decide +kernel)) (by decide +kernel)
    h7_2 (by decide +kernel)

private def v8 (j : ℕ) : ℕ := (0x534002b08015ce00bb5005f7003214019f600eb9007b4803f6c0214c0112f0090e00503c02b9c0174600cd5006b6c039f6020780111e809bc4059f00324f01b0b00f63c097ba00000000000000000000000000 >>> (21*j))%2097152
private abbrev p8 := Packet 3810269

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_0 : p8 0 128 485083 := tested v8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_1 : p8 0 256 519955 := extend v8 128 34872 h8_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_2 : p8 0 292 521377 := extend v8 36 1422 h8_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3810269 : prime 270664 = 3810269 :=
  ranked 292 3810269 270664 521377 (certify 3810269 (by decide +kernel)) (by decide +kernel)
    h8_2 (by decide +kernel)

private def v9 (j : ℕ) : ℕ := (0x563002cc4016b200c2d0063580342801b1000f5900805004220022b6011ee009708053a802d820185000d6280701003c84021e1011dd80a28805dc60347c01c358100b809e3800000000000000000000000000 >>> (21*j))%2097152
private abbrev p9 := Packet 3973691

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_0 : p9 0 128 505600 := tested v9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_1 : p9 0 256 542693 := extend v9 128 37093 h9_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_2 : p9 0 296 544554 := extend v9 40 1861 h9_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3973691 : prime 281448 = 3973691 :=
  ranked 296 3973691 281448 544554 (certify 3973691 (by decide +kernel)) (by decide +kernel)
    h9_2 (by decide +kernel)

private def v10 (j : ℕ) : ℕ := (0xdc2006f58039a401dd200f4e007f7004278021dc0124800954004e98028dc0173c00c2f006474034dc01b4900e63807f78045680250a0146680aa9805bfe0338201b2080f67808e0804f6a02aa781847c0ef7200000000000000000000000000 >>> (21*j))%2097152
private abbrev p10 := Packet 6015017

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_0 : p10 0 128 760988 := tested v10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_1 : p10 0 256 825008 := extend v10 128 64020 h10_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_2 : p10 0 358 836405 := extend v10 102 11397 h10_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6015017 : prime 413832 = 6015017 :=
  ranked 358 6015017 413832 836405 (certify 6015017 (by decide +kernel)) (by decide +kernel)
    h10_2 (by decide +kernel)

private def v11 (j : ℕ) : ℕ := (0x1bdc00e9f00765003d4001fba010500087b8047100243a0137d009f60053fc02bb4018e100d0b006b8c0388001d3200f6680885404a3a027a2015d000b6780626a0371101d0101076c097ce054de02d99019f380ffea00000000000000000000000000 >>> (21*j))%2097152
private abbrev p11 := Packet 6428957

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_0 : p11 0 128 812640 := tested v11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_1 : p11 0 256 881960 := extend v11 128 69320 h11_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_2 : p11 0 365 896007 := extend v11 109 14047 h11_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6428957 : prime 440249 = 6428957 :=
  ranked 365 6428957 440249 896007 (certify 6428957 (by decide +kernel)) (by decide +kernel)
    h11_2 (by decide +kernel)

private def v12 (j : ℕ) : ℕ := (0x4ab40274e014d100a8600563802bb00172200bbf0061a4032ca01a3100da900727003a6601fa2010318088b4047480288e0154b00af9805c5802fb20192700de940792c040a40238d8128ec0a00c0596e02f0a01aae40f5c608970049d582a07c19ea600000000000000000000000000 >>> (21*j))%2097152
private abbrev p12 := Packet 10416347

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_0 : p12 0 128 1308041 := tested v12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_1 : p12 0 256 1426969 := extend v12 128 118928 h12_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_2 : p12 0 384 1469377 := extend v12 128 42408 h12_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_3 : p12 0 451 1474480 := extend v12 67 5103 h12_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_10416347 : prime 690410 = 10416347 :=
  ranked 451 10416347 690410 1474480 (certify 10416347 (by decide +kernel)) (by decide +kernel)
    h12_3 (by decide +kernel)

private def v13 (j : ℕ) : ℕ := (0xb40005aac02e7c017a400bee80612c0335601b3a00dcb80714c0397e01e7800f798080e004348022b50122480983404dba02a1b0158d00b62805ee40360c01c5a00e9cc07afa03f810217e8128500a11e055e602f37018a700d45a0769803e5a8235a0145aa0b619061dc037b342259000000000000000000000000000 >>> (21*j))%2097152
private abbrev p13 := Packet 13806887

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_0 : p13 0 128 1727582 := tested v13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_1 : p13 0 256 1887036 := extend v13 128 159454 h13_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_2 : p13 0 384 1952775 := extend v13 128 65739 h13_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_3 : p13 0 512 1971114 := extend v13 128 18339 h13_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_4 : p13 0 513 1971117 := extend v13 1 3 h13_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_13806887 : prime 898363 = 13806887 :=
  ranked 513 13806887 898363 1971117 (certify 13806887 (by decide +kernel)) (by decide +kernel)
    h13_4 (by decide +kernel)

private def v14 (j : ℕ) : ℕ := (0xba0005dc402ffa0186800c538064900353001c3900e4d80754003b8e01f8d0100c0085b8045b8023f8012cf009dd0050aa02baa0165900bce8062700380f01d6880f27007f96041de022b981332c0a7120590d030f50198d80dc2207aea040a2024a54151860bcc50656a839bac2399800000000000000000000000000 >>> (21*j))%2097152
private abbrev p14 := Packet 14310557

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_0 : p14 0 128 1789861 := tested v14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_1 : p14 0 256 1955274 := extend v14 128 165413 h14_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_2 : p14 0 384 2024391 := extend v14 128 69117 h14_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_3 : p14 0 512 2045121 := extend v14 128 20730 h14_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_4 : p14 0 521 2045214 := extend v14 9 93 h14_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_14310557 : prime 928935 = 14310557 :=
  ranked 521 14310557 928935 2045214 (certify 14310557 (by decide +kernel)) (by decide +kernel)
    h14_4 (by decide +kernel)

private def v15 (j : ℕ) : ℕ := (0x66fc034aa01ae500e0280711803a1801d9a00ef6807a24040c00226d01174008f60048d4026b3013ae00a3ec0558c02c210171e00c1e006312035ae01b7900e84007922044fe02429012a3809cc2050e602aa88179280cd3006d5203c0a81f56410dbc0969e04f2902ce3819d820e73807c41846bc42b9ee00000000000000000000000000 >>> (21*j))%2097152
private abbrev p15 := Packet 17534729

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_0 : p15 0 49 1874347 := tested v15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_1 : p15 0 177 2287073 := extend v15 128 412726 h15_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_2 : p15 0 305 2434001 := extend v15 128 146928 h15_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_3 : p15 0 433 2500465 := extend v15 128 66464 h15_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_4 : p15 0 561 2520602 := extend v15 128 20137 h15_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_5 : p15 0 569 2520684 := extend v15 8 82 h15_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_17534729 : prime 1123470 = 17534729 :=
  ranked 569 17534729 1123470 2520684 (certify 17534729 (by decide +kernel)) (by decide +kernel)
    h15_5 (by decide +kernel)

private def v16 (j : ℕ) : ℕ := (0x1ca600e6c8075ec03c5601ee901019008210042d4022110113e808ce804ad4027db0143b80a6040545802ccc016cc80be18063400334301ad500e11c0731203e4a01fea010e0008ca405009029fb815a200b5ee05de50318001b5780edde07eba045988244d8138660ae6305ba8033f781deb610bb908fdd051ea03283200000000000000000000000000 >>> (21*j))%2097152
private abbrev p16 := Packet 20305541

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_0 : p16 0 46 2146458 := tested v16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_1 : p16 0 174 2637736 := extend v16 128 491278 h16_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_2 : p16 0 302 2812512 := extend v16 128 174776 h16_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_3 : p16 0 430 2896095 := extend v16 128 83583 h16_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_4 : p16 0 558 2928729 := extend v16 128 32634 h16_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_5 : p16 0 605 2931205 := extend v16 47 2476 h16_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_20305541 : prime 1288737 = 20305541 :=
  ranked 605 20305541 1288737 2931205 (certify 20305541 (by decide +kernel)) (by decide +kernel)
    h16_5 (by decide +kernel)

private def v17 (j : ℕ) : ℕ := (0x213601128808a400463a023e40121b00943404bf6026f70145300a474054aa02b38015e400b30c05f20032b8019c580d3ac06b9e0393f01d2000f30007ef80418d02250011fe00932a04fbf028d401591c0b3d006659035a901ba3c0e878077f003f30022e5812f580a197058b082e3dc18dd60de09074b304229c26188154f10b7378685204055600000000000000000000000000 >>> (21*j))%2097152
private abbrev p17 := Packet 25860797

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_0 : p17 0 42 2690540 := tested v17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_1 : p17 0 170 3339606 := extend v17 128 649066 h17_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_2 : p17 0 298 3568711 := extend v17 128 229105 h17_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_3 : p17 0 426 3685674 := extend v17 128 116963 h17_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_4 : p17 0 554 3742470 := extend v17 128 56796 h17_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_5 : p17 0 674 3757994 := extend v17 120 15524 h17_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_25860797 : prime 1616355 = 25860797 :=
  ranked 674 25860797 1616355 3757994 (certify 25860797 (by decide +kernel)) (by decide +kernel)
    h17_5 (by decide +kernel)

private def v18 (j : ℕ) : ℕ := (0x21c701178008cc804772024870126c8096e004d60027aa014b280a7840563002c000164c80b668060e6033ab01a4000d7d006dc803a4b01db000f7c40815a042cd022f38125700960c0514202999815fc00b74806852036ae81c2b80ecee07a32040648238cc135240a49d05a5c02f1c0195640e232076e584369026d0415b5a0baaa06a48c418b000000000000000000000000000 >>> (21*j))%2097152
private abbrev p18 := Packet 26347247

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_0 : p18 0 42 2741297 := tested v18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_1 : p18 0 170 3401698 := extend v18 128 660401 h18_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_2 : p18 0 298 3635159 := extend v18 128 233461 h18_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_3 : p18 0 426 3754862 := extend v18 128 119703 h18_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_4 : p18 0 554 3813589 := extend v18 128 58727 h18_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_5 : p18 0 680 3830640 := extend v18 126 17051 h18_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_26347247 : prime 1644797 = 26347247 :=
  ranked 680 26347247 1644797 3830640 (certify 26347247 (by decide +kernel)) (by decide +kernel)
    h18_5 (by decide +kernel)

private def v19 (j : ℕ) : ℕ := (0x43f802381012580093f004b160266d0135f809ecc05158029bf015c700b06c05ad802e690178600c0680662e0368a01bb600e3ac073b803d9101f5d0105600887004676024ea0135e009e74055cb02bed0173600c17006e15039b481dbc00fa02080ed043f182580c146200adaa05f49031ae81ab700ee9007d6084716828ee016e4b0c4d707015c4520000000000000000000000000000 >>> (21*j))%2097152
private abbrev p19 := Packet 27785969

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_0 : p19 0 41 2878290 := tested v19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_1 : p19 0 169 3582487 := extend v19 128 704197 h19_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_2 : p19 0 297 3830038 := extend v19 128 247551 h19_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_3 : p19 0 425 3958359 := extend v19 128 128321 h19_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_4 : p19 0 553 4023271 := extend v19 128 64912 h19_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_5 : p19 0 681 4045241 := extend v19 128 21970 h19_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_6 : p19 0 693 4045425 := extend v19 12 184 h19_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_27785969 : prime 1728980 = 27785969 :=
  ranked 693 27785969 1728980 4045425 (certify 27785969 (by decide +kernel)) (by decide +kernel)
    h19_6 (by decide +kernel)

private def v20 (j : ℕ) : ℕ := (0x453c02433012b48096c404c9e02723013c280a1d0052fc02a920163c00b40405cc602f650180100c4440684c037ab01c4880e86c0763003ede02000010af408b40047f5025b2013c880a1c20579102cd8817b240c5920706403aee01e5a00ff28083a60455d0264a414ce60b14306140032b7c1b4580f37807ff70488dc29c6e175db0c8ec072698468e400000000000000000000000000 >>> (21*j))%2097152
private abbrev p20 := Packet 28361147

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_0 : p20 0 41 2938005 := tested v20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_1 : p20 0 169 3655778 := extend v20 128 717773 h20_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_2 : p20 0 297 3908447 := extend v20 128 252669 h20_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_3 : p20 0 425 4039951 := extend v20 128 131504 h20_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_4 : p20 0 553 4107172 := extend v20 128 67221 h20_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_5 : p20 0 681 4131020 := extend v20 128 23848 h20_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_6 : p20 0 700 4131417 := extend v20 19 397 h20_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_28361147 : prime 1762512 = 28361147 :=
  ranked 700 28361147 1762512 4131417 (certify 28361147 (by decide +kernel)) (by decide +kernel)
    h20_6 (by decide +kernel)

private def v21 (j : ℕ) : ℕ := (0x122f80925c04a20026b80140300a1880520e029fc0153180adb40591402dc6017ed00c1a0063b6032f5019d100d3600704c03bf501e7c00fa5c07f58043a002273811f780962404d97028a081550c0ae3605e5c030530198940d4c60791103f76020b14112c808db504aac82938c1665a0bebd068a70369081d57a105ee089ae84e0e42cf1c192450d83087b1944be9e00000000000000000000000000 >>> (21*j))%2097152
private abbrev p21 := Packet 30515897

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_0 : p21 0 40 3146449 := tested v21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_1 : p21 0 168 3927331 := extend v21 128 780882 h21_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_2 : p21 0 296 4200586 := extend v21 128 273255 h21_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_3 : p21 0 424 4344516 := extend v21 128 143930 h21_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_4 : p21 0 552 4420892 := extend v21 128 76376 h21_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_5 : p21 0 680 4451825 := extend v21 128 30933 h21_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_6 : p21 0 725 4453854 := extend v21 45 2029 h21_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30515897 : prime 1887840 = 30515897 :=
  ranked 725 30515897 1887840 4453854 (certify 30515897 (by decide +kernel)) (by decide +kernel)
    h21_6 (by decide +kernel)

private def v22 (j : ℕ) : ℕ := (0x123c8092c804a5a026d40141400a2100524802a190154200ae3c0596602dec017fe00c23c0640c0331d019e480d418070aa03c2801e9600fb4807fbc043d90229201207c0969e04dd9028c201562c0aed805ead030800199ec0d5760797d03faf020ccc113b808e3204aed8295bc167920bf5c06901036bf41d6fe106d308a2304e5282d186193a00d8e907b8284c2ac00000000000000000000000000 >>> (21*j))%2097152
private abbrev p22 := Packet 30617891

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_0 : p22 0 40 3156997 := tested v22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_1 : p22 0 168 3940263 := extend v22 128 783266 h22_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_2 : p22 0 296 4214400 := extend v22 128 274137 h22_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_3 : p22 0 424 4358888 := extend v22 128 144488 h22_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_4 : p22 0 552 4435672 := extend v22 128 76784 h22_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_5 : p22 0 680 4466932 := extend v22 128 31260 h22_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_6 : p22 0 727 4469065 := extend v22 47 2133 h22_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30617891 : prime 1893825 = 30617891 :=
  ranked 727 30617891 1893825 4469065 (certify 30617891 (by decide +kernel)) (by decide +kernel)
    h22_6 (by decide +kernel)

private def v23 (j : ℕ) : ℕ := (0x125a0093c404aca027130143600a328052d602a5f0156180af60059f802e3a0182780c39c064b80337501a1600d59c0717003c9a01ec900fcf4080a604459022ce01225c097ac04e5e0290a0158600b00005f56030d3019cb80d6fc07a590401f8210401159408f2e04b72029a40169ee0c0a9069b50371e01da221089d08b1104eda82d668196570da6087c5744cae800000000000000000000000000 >>> (21*j))%2097152
private abbrev p23 := Packet 30824681

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_0 : p23 0 40 3178344 := tested v23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_1 : p23 0 168 3966544 := extend v23 128 788200 h23_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_2 : p23 0 296 4242524 := extend v23 128 275980 h23_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_3 : p23 0 424 4388147 := extend v23 128 145623 h23_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_4 : p23 0 552 4465765 := extend v23 128 77618 h23_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_5 : p23 0 680 4497669 := extend v23 128 31904 h23_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_6 : p23 0 727 4500020 := extend v23 47 2351 h23_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30824681 : prime 1905840 = 30824681 :=
  ranked 727 30824681 1905840 4500020 (certify 30824681 (by decide +kernel)) (by decide +kernel)
    h23_6 (by decide +kernel)

private def v24 (j : ℕ) : ℕ := (0x2585013018098f804d6402878014f000a8ec055c202bf00162d00b60805d6a02ff20191280caf4068960357101b1780ddac075e003ee201ff481069c0858c0470602427012db809da20516a02aa00166080b6e806313032b981ac880df5207f0b042938224a01204c094b504e5982b3e0177ca0c80306dc00393741ec26112a80905b051d8c2f2081a5cf0e2af0811384f9ac00000000000000000000000000 >>> (21*j))%2097152
private abbrev p24 := Packet 31998557

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_0 : p24 0 39 3283351 := tested v24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_1 : p24 0 167 4112860 := extend v24 128 829509 h24_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_2 : p24 0 295 4400742 := extend v24 128 287882 h24_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_3 : p24 0 423 4553482 := extend v24 128 152740 h24_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_4 : p24 0 551 4636273 := extend v24 128 82791 h24_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_5 : p24 0 679 4672241 := extend v24 128 35968 h24_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_6 : p24 0 739 4676074 := extend v24 60 3833 h24_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_31998557 : prime 1973720 = 31998557 :=
  ranked 739 31998557 1973720 4676074 (certify 31998557 (by decide +kernel)) (by decide +kernel)
    h24_6 (by decide +kernel)

private def v25 (j : ℕ) : ℕ := (0x263401352809b9c04ec0029300154e80ac0c0575e02cbb0169780b97805f2c030e30198780cee006a8c0367c01b9b80e1d80782a0401c02091810b780881804867024dc0133b40a0ac0530402b76816cdc0ba6a064fa033b001b51c0e3ae08176043dc822f44125e80979604fd702c12c17efe0cbda06fd683a4d01f592117e40931b853688300681add90e7040838b0511f600000000000000000000000000 >>> (21*j))%2097152
private abbrev p25 := Packet 32609327

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_0 : p25 0 39 3346147 := tested v25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_1 : p25 0 167 4190519 := extend v25 128 844372 h25_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_2 : p25 0 295 4483744 := extend v25 128 293225 h25_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_3 : p25 0 423 4639845 := extend v25 128 156101 h25_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_4 : p25 0 551 4725085 := extend v25 128 85240 h25_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_5 : p25 0 679 4762948 := extend v25 128 37863 h25_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_6 : p25 0 746 4767620 := extend v25 67 4672 h25_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_32609327 : prime 2009095 = 32609327 :=
  ranked 746 32609327 2009095 4767620 (certify 32609327 (by decide +kernel)) (by decide +kernel)
    h25_6 (by decide +kernel)

private def v26 (j : ℕ) : ℕ := (0x4f2602927014d700a7d80550802c810171200ba4405eaa030870187f00c8f4067400350701bb480e07c073ba03b3001e0180f58808276045a4023690123040940404ec00281b014e740aed805a4102f44018cbc0cab806dcc0383a01db140f78208cc1049cc82601413f620a4b3056c202fdec19fee0dd610797183f4e42209a12fe009fba85a8e0342641d2c20fad308ed745816200000000000000000000000000 >>> (21*j))%2097152
private abbrev p26 := Packet 35409089

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_0 : p26 0 37 3596599 := tested v26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_1 : p26 0 165 4539442 := extend v26 128 942843 h26_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_2 : p26 0 293 4860871 := extend v26 128 321429 h26_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_3 : p26 0 421 5033852 := extend v26 128 172981 h26_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_4 : p26 0 549 5131179 := extend v26 128 97327 h26_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_5 : p26 0 677 5178343 := extend v26 128 47164 h26_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_6 : p26 0 775 5188192 := extend v26 98 9849 h26_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_35409089 : prime 2170320 = 35409089 :=
  ranked 775 35409089 2170320 5188192 (certify 35409089 (by decide +kernel)) (by decide +kernel)
    h26_6 (by decide +kernel)

private def v27 (j : ℕ) : ℕ := (0x15ec00b46005bca02fd90184180c3880632c0340b01af800d9dc06ed2038d501cb880ebb00791403e370208b0107c8087f604587023430120f4099a40520c029bb81570c0ae7605cd402f47018a300cdfc06a60037b001d3800eef00815004234822f801237c0a5c1056d682cb54177c20c1bc066038384401e8e81042508eab84a5e027faa164f20bb9a86a6043d42222453126b08a7d10677dc00000000000000000000000000 >>> (21*j))%2097152
private abbrev p27 := Packet 41601071

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_0 : p27 0 35 4178893 := tested v27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_1 : p27 0 61 4619377 := extend v27 26 440484 h27_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_2 : p27 0 189 5416953 := extend v27 128 797576 h27_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_3 : p27 0 317 5747813 := extend v27 128 330860 h27_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_4 : p27 0 445 5934961 := extend v27 128 187148 h27_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_5 : p27 0 573 6044675 := extend v27 128 109714 h27_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_6 : p27 0 701 6102362 := extend v27 128 57687 h27_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_7 : p27 0 829 6120239 := extend v27 128 17877 h27_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_8 : p27 0 832 6120253 := extend v27 3 14 h27_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_41601071 : prime 2524962 = 41601071 :=
  ranked 832 41601071 2524962 6120253 (certify 41601071 (by decide +kernel)) (by decide +kernel)
    h27_8 (by decide +kernel)

private def v28 (j : ℕ) : ℕ := (0xb96c05e4a02fa3017f580c540064720346201a9200d65006cbc0391901d9c80ef40079a603e5501f850103000851404474023d781227c095c404c9c026d7813e140a94205a7002df98179e00c030066440341601b2700e2f00753903d660202f81073408e8a048f902687c1411a0b67605f9e83139019db40d5420704303deb8219c811e2009ce8051c842bf841888d0ce590750004361825b1e1442a8b899471d7200000000000000000000000000 >>> (21*j))%2097152
private abbrev p28 := Packet 45761069

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_0 : p28 0 33 4540680 := tested v28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_1 : p28 0 58 5041296 := extend v28 25 500616 h28_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_2 : p28 0 186 5940904 := extend v28 128 899608 h28_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_3 : p28 0 314 6309585 := extend v28 128 368681 h28_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_4 : p28 0 442 6519978 := extend v28 128 210393 h28_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_5 : p28 0 570 6646453 := extend v28 128 126475 h28_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_6 : p28 0 698 6717693 := extend v28 128 71240 h28_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_7 : p28 0 826 6746389 := extend v28 128 28696 h28_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_8 : p28 0 866 6748122 := extend v28 40 1733 h28_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_45761069 : prime 2761542 = 45761069 :=
  ranked 866 45761069 2761542 6748122 (certify 45761069 (by decide +kernel)) (by decide +kernel)
    h28_8 (by decide +kernel)

private def v29 (j : ℕ) : ℕ := (0x31450190680cc70067de0348601a7000d9cc06f0e039f401d6600ed4c0786603f2b020ce010940086fc0454d02307811fec093ea04c14027da0142f80a67a0552c02b338161e40bc3c064950332501a4740d5e0071c5039f301e3780fc74082640444a023d24124e609e8a0512382ad68164f40cae306a47036b741cbba0eced07cbb844c942556013db50ae3b05ad0430d181b3de0e515881eb04ad2229dc6167f90ccfd87e6be00000000000000000000000000 >>> (21*j))%2097152
private abbrev p29 := Packet 50816627

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_0 : p29 0 32 5009665 := tested v29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_1 : p29 0 56 5567927 := extend v29 24 558262 h29_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_2 : p29 0 184 6581619 := extend v29 128 1013692 h29_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_3 : p29 0 312 6993738 := extend v29 128 412119 h29_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_4 : p29 0 440 7231282 := extend v29 128 237544 h29_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_5 : p29 0 568 7377605 := extend v29 128 146323 h29_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_6 : p29 0 696 7464283 := extend v29 128 86678 h29_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_7 : p29 0 824 7505810 := extend v29 128 41527 h29_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_8 : p29 0 908 7513039 := extend v29 84 7229 h29_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_50816627 : prime 3047172 = 50816627 :=
  ranked 908 50816627 3047172 7513039 (certify 50816627 (by decide +kernel)) (by decide +kernel)
    h29_8 (by decide +kernel)

private def v30 (j : ℕ) : ℕ := (0x743603aa701de000f2b407ab403e4d01fb001036808410042f0021b301161408dc404a26025aa81306009a940514302a3e8155ac0ade40594202d290173540bede0623b0337801a1640d74806e35037df81c9c80f39a0823104238022078114f80935004b040271b4146b20a8bb0585202e53817ac40ccdd068dc83759c1ccfe105f208931846988250da1317b0a0c10589b03013c1991e0e054074eb43ed9623129127010a74c0605ac35e951cfa1908074a2d2e00000000000000000000000000 >>> (21*j))%2097152
private abbrev p30 := Packet 65449247

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_0 : p30 0 29 6312716 := tested v30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_1 : p30 0 49 7015631 := extend v30 20 702915 h30_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_2 : p30 0 70 7425607 := extend v30 21 409976 h30_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_3 : p30 0 198 8532446 := extend v30 128 1106839 h30_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_4 : p30 0 326 9023518 := extend v30 128 491072 h30_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_5 : p30 0 454 9318101 := extend v30 128 294583 h30_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_6 : p30 0 582 9508668 := extend v30 128 190567 h30_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_7 : p30 0 710 9630676 := extend v30 128 122008 h30_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_8 : p30 0 838 9702266 := extend v30 128 71590 h30_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_9 : p30 0 966 9733078 := extend v30 128 30812 h30_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_10 : p30 0 1012 9735347 := extend v30 46 2269 h30_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_65449247 : prime 3865512 = 65449247 :=
  ranked 1012 65449247 3865512 9735347 (certify 65449247 (by decide +kernel)) (by decide +kernel)
    h30_10 (by decide +kernel)

private def v31 (j : ℕ) : ℕ := (0xe7f00760403b9701e5e00f6c007ca603f610203a8107dc0865c0440c02248011ac40903804b83026540135ac09d48052ae02afa815b7c0b0f405adf02df98179ec0c258063fa0346781a9040db440702b038e201d2180f8000849004367822a6011a0e095fa04c5c027d0014cb00abc2059ed02f2a8181840d0a206abc03859c1d56a10aa908ba6847dc825b60136eb0a39e05a2b030ed61a05d0e44e876fc83ff5e23b2012c3d0aa43c6211c36de71d7e210cb90a5b8400000000000000000000000000 >>> (21*j))%2097152
private abbrev p31 := Packet 66613289

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_0 : p31 0 29 6425024 := tested v31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_1 : p31 0 49 7140657 := extend v31 20 715633 h31_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_2 : p31 0 70 7557783 := extend v31 21 417126 h31_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_3 : p31 0 198 8682668 := extend v31 128 1124885 h31_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_4 : p31 0 326 9182092 := extend v31 128 499424 h31_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_5 : p31 0 454 9482092 := extend v31 128 300000 h31_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_6 : p31 0 582 9676671 := extend v31 128 194579 h31_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_7 : p31 0 710 9801951 := extend v31 128 125280 h31_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_8 : p31 0 838 9876131 := extend v31 128 74180 h31_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_9 : p31 0 966 9909350 := extend v31 128 33219 h31_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_10 : p31 0 1019 9912405 := extend v31 53 3055 h31_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_66613289 : prime 3930340 = 66613289 :=
  ranked 1019 66613289 3930340 9912405 (certify 66613289 (by decide +kernel)) (by decide +kernel)
    h31_10 (by decide +kernel)

private def v32 (j : ℕ) : ℕ := (0xedf00792603d2d01f2e00fd84080340412802127810f4c08a2c045f40233e0122b00944604da20276b813e7c0a1d00551302c3681659c0b62605d8502f4e8184f00c7fa066fb035ee01b57c0e1840736603a8c81dfd40ff600887b0456a023ae81225009a5604e99828fd0156680b0ce05c970308b018cc80d6b406de0839fec1e31e1126408fb0049ef026cfe13fe50a85985cca03257c1ac610eadf87a6ac41d0624b9e134e38af2d064e663873e1e5821147b8aa81600000000000000000000000000 >>> (21*j))%2097152
private abbrev p32 := Packet 68536547

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_0 : p32 0 29 6610652 := tested v32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_1 : p32 0 48 7320939 := extend v32 19 710287 h32_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_2 : p32 0 68 7743282 := extend v32 20 422343 h32_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_3 : p32 0 196 8920188 := extend v32 128 1176906 h32_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_4 : p32 0 324 9438282 := extend v32 128 518094 h32_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_5 : p32 0 452 9749458 := extend v32 128 311176 h32_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_6 : p32 0 580 9951875 := extend v32 128 202417 h32_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_7 : p32 0 708 10083504 := extend v32 128 131629 h32_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_8 : p32 0 836 10162711 := extend v32 128 79207 h32_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_9 : p32 0 964 10200371 := extend v32 128 37660 h32_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_10 : p32 0 1033 10205376 := extend v32 69 5005 h32_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_68536547 : prime 4037022 = 68536547 :=
  ranked 1033 68536547 4037022 10205376 (certify 68536547 (by decide +kernel)) (by decide +kernel)
    h32_10 (by decide +kernel)

private def v33 (j : ℕ) : ℕ := (0x1e9800fa4c07f9e0406a020e4010b3c08726044bf022f3811e000919e049cc0253181331009c9e05201029af0150a00ab00059e502ebd817a040c08a062de0320d019b680d39806cde038ff01ce700ee9e07a1f03df501fb9c10e3e0905f0496b025b94132fc0a34f0532582b5b416a3c0bb11061e80335981a3a60e3110743083d5401feae12217097e984e2782904a152300b1eb0620d0353301c4b20f82f0815e0458a226cfb1466e0b91fc6aa183ba8f2011812430cb431400000000000000000000000000 >>> (21*j))%2097152
private abbrev p33 := Packet 72430157

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_0 : p33 0 28 6928244 := tested v33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_1 : p33 0 46 7678906 := extend v33 18 750662 h33_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_2 : p33 0 66 8147726 := extend v33 20 468820 h33_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_3 : p33 0 194 9410682 := extend v33 128 1262956 h33_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_4 : p33 0 322 9962032 := extend v33 128 551350 h33_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_5 : p33 0 450 10293626 := extend v33 128 331594 h33_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_6 : p33 0 578 10510868 := extend v33 128 217242 h33_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_7 : p33 0 706 10654253 := extend v33 128 143385 h33_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_8 : p33 0 834 10743110 := extend v33 128 88857 h33_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_9 : p33 0 962 10789035 := extend v33 128 45925 h33_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_10 : p33 0 1055 10798899 := extend v33 93 9864 h33_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_72430157 : prime 4252584 = 72430157 :=
  ranked 1055 72430157 4252584 10798899 (certify 72430157 (by decide +kernel)) (by decide +kernel)
    h33_10 (by decide +kernel)

private def v34 (j : ℕ) : ℕ := (0x442c022630116c008c020478f023fa8127040967404bfb026cf813b9c09fb0051550295e8152c80aca80579002c27816cb40ba20061890318c8190800cb8806b07037aa01c27c0e586075ea03bb301eb0c0fc92082020441a82286811cec091d4049fc825e44142a00ac60057aa82d0ac16e980c2f806347833c2c1b04e0df35074d483d3d41f49610ecd08a8604918426098159a20b4f705d16c30d841927f0d3c1074ad83f49e21a741274a099e5052bbc2e2d3184620dc4907ee2e46ff22629715bb68d66ec00000000000000000000000000 >>> (21*j))%2097152
private abbrev p34 := Packet 86192441

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_0 : p34 0 27 8174180 := tested v34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_1 : p34 0 43 9029409 := extend v34 16 855229 h34_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_2 : p34 0 61 9585236 := extend v34 18 555827 h34_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_3 : p34 0 79 9953809 := extend v34 18 368573 h34_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_4 : p34 0 207 11267930 := extend v34 128 1314121 h34_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_5 : p34 0 335 11880985 := extend v34 128 613055 h34_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_6 : p34 0 463 12259838 := extend v34 128 378853 h34_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_7 : p34 0 591 12514914 := extend v34 128 255076 h34_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_8 : p34 0 719 12688849 := extend v34 128 173935 h34_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_9 : p34 0 847 12803826 := extend v34 128 114977 h34_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_10 : p34 0 975 12871596 := extend v34 128 67770 h34_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_11 : p34 0 1103 12900426 := extend v34 128 28830 h34_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_12 : p34 0 1145 12902264 := extend v34 42 1838 h34_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_86192441 : prime 5009004 = 86192441 :=
  ranked 1145 86192441 5009004 12902264 (certify 86192441 (by decide +kernel)) (by decide +kernel)
    h34_12 (by decide +kernel)

private def v35 (j : ℕ) : ℕ := (0x11a4408e180481d024598127640970c04c200263b81347c09ce004f7f028238145580a384053aa02a150159180b0260592002d848172800bbb005f96030ac018f140cb54067260340501ada80db8a0731603a8101d8dc0f08407e97041db8214dc10fa208b730469382448812ab4099ba0508f828d94151620aca20579282cd7417de00cbf9067af8354bc1b1be0e69c0756883d3741ff3c107ee08a1684866c24fac13ff10a3a805657c2ced61981d0d59706dd7839a001dad00f9c20899704aa1627b0315c2a0b57986192a367491ca10103d1895a9a53bdc2d03d99a258fcee600000000000000000000000000 >>> (21*j))%2097152
private abbrev p35 := Packet 101667029

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_0 : p35 0 27 9641895 := tested v35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_1 : p35 0 41 10558402 := extend v35 14 916507 h35_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_2 : p35 0 57 11190065 := extend v35 16 631663 h35_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_3 : p35 0 74 11636530 := extend v35 17 446465 h35_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_4 : p35 0 93 12010041 := extend v35 19 373511 h35_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_5 : p35 0 221 13372627 := extend v35 128 1362586 h35_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_6 : p35 0 349 14047996 := extend v35 128 675369 h35_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_7 : p35 0 477 14475877 := extend v35 128 427881 h35_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_8 : p35 0 605 14770564 := extend v35 128 294687 h35_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_9 : p35 0 733 14976835 := extend v35 128 206271 h35_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_10 : p35 0 861 15119749 := extend v35 128 142914 h35_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_11 : p35 0 989 15211710 := extend v35 128 91961 h35_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_12 : p35 0 1117 15260997 := extend v35 128 49287 h35_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_13 : p35 0 1232 15274964 := extend v35 115 13967 h35_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_101667029 : prime 5851889 = 101667029 :=
  ranked 1232 101667029 5851889 15274964 (certify 101667029 (by decide +kernel)) (by decide +kernel)
    h35_13 (by decide +kernel)

private def v36 (j : ℕ) : ℕ := (0x8d64047ef02414012284092a6049f60251a012b780971804ccb026c301372409d1204f60028528145cc0a8140545502b17015c780af920591802ce5016cec0bb0805e6002f6c017ecc0c304062d1031f00195400cbe80687c0349981af900dca806fb20392081d1600ebc80780e03d3381f62010006081ef0418f821dec114ee0912a049cd8254b812f9209fe80533182a14c1571e0b0500594382de0c179e40c283065ec033aa41aa820da3a06eb9038b381e2de101d1083130435a82240a123640945b04d560285ca14d420ae5d05b5fc2ea841939a0ce6b06cde438a162022310d0d88a57c488ba255be13a538ad2605dea631f0b1b6288e46047acbe448a5240969470d4bc696696ca38ab4a045593e69c00000000000000000000000000 >>> (21*j))%2097152
private abbrev p36 := Packet 127987787

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_0 : p36 0 25 11910608 := tested v36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_1 : p36 0 37 13023192 := extend v36 12 1112584 h36_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_2 : p36 0 51 13832673 := extend v36 14 809481 h36_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_3 : p36 0 66 14415780 := extend v36 15 583107 h36_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_4 : p36 0 81 14840236 := extend v36 15 424456 h36_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_5 : p36 0 96 15182662 := extend v36 15 342426 h36_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_6 : p36 0 194 16556441 := extend v36 98 1373779 h36_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_7 : p36 0 322 17498976 := extend v36 128 942535 h36_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_8 : p36 0 450 18083920 := extend v36 128 584944 h36_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_9 : p36 0 578 18488625 := extend v36 128 404705 h36_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_10 : p36 0 706 18780792 := extend v36 128 292167 h36_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_11 : p36 0 834 18993129 := extend v36 128 212337 h36_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_12 : p36 0 962 19144042 := extend v36 128 150913 h36_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_13 : p36 0 1090 19245026 := extend v36 128 100984 h36_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_14 : p36 0 1218 19303952 := extend v36 128 58926 h36_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_15 : p36 0 1346 19325590 := extend v36 128 21638 h36_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_16 : p36 0 1362 19325864 := extend v36 16 274 h36_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_127987787 : prime 7270366 = 127987787 :=
  ranked 1362 127987787 7270366 19325864 (certify 127987787 (by decide +kernel)) (by decide +kernel)
    h36_16 (by decide +kernel)

private def v37 (j : ℕ) : ℕ := (0x1177408db80481b0242b81232c0930204a2502530812c240977204cfb026db8137e809d7404f930286c0146940a8740548802b31015d4c0afee0594b02cff016e100bb7605e9b02f88817fd00c380063170320c8196400cc60068c3034bb01b0c00dd3a06ffa0394781d2800ec680786103d5981f750100aa08247041b2821f481159e0918404a03025654130560a0530536382a30c157fc0b0c30598102dffc17acc0c30006630833ce81aba00dad606f04038da01e41e102800836a0438902257c12426094bf04d8802876414e190aecf05b9bc2ec76194a40cef686d25838c6a2037a10dbd88ab4848ba62573c13b200ad9845e272321201b7450e4f607b1c644b6e2420f947e30bce4269b1e38d07a05a993f3a400000000000000000000000000 >>> (21*j))%2097152
private abbrev p37 := Packet 128315177

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_0 : p37 0 25 11941074 := tested v37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_1 : p37 0 37 13056517 := extend v37 12 1115443 h37_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_2 : p37 0 51 13868128 := extend v37 14 811611 h37_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_3 : p37 0 66 14452716 := extend v37 15 584588 h37_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_4 : p37 0 81 14878247 := extend v37 15 425531 h37_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_5 : p37 0 96 15221498 := extend v37 15 343251 h37_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_6 : p37 0 110 15490773 := extend v37 14 269275 h37_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_7 : p37 0 238 16985157 := extend v37 128 1494384 h37_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_8 : p37 0 366 17772123 := extend v37 128 786966 h37_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_9 : p37 0 494 18284491 := extend v37 128 512368 h37_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_10 : p37 0 622 18646954 := extend v37 128 362463 h37_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_11 : p37 0 750 18909558 := extend v37 128 262604 h37_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_12 : p37 0 878 19099768 := extend v37 128 190210 h37_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_13 : p37 0 1006 19233344 := extend v37 128 133576 h37_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_14 : p37 0 1134 19319299 := extend v37 128 85955 h37_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_15 : p37 0 1262 19365701 := extend v37 128 46402 h37_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_16 : p37 0 1364 19376390 := extend v37 102 10689 h37_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_128315177 : prime 7287872 = 128315177 :=
  ranked 1364 128315177 7287872 19376390 (certify 128315177 (by decide +kernel)) (by decide +kernel)
    h37_16 (by decide +kernel)

private def v38 (j : ℕ) : ℕ := (0x2366011bfc08f320483c02453812388093e204b38025ba812fa40993e04d58026c981392809e1405051028898145380a426052e202a280154cc0afbe0582a02d07816c400b7a605d3c02efc817dec0c3c4062ca031a90190d00cc120678a0345581a8e80d5bc06da10373201c5380e7920754103bf281e8600f78a07e0c0403c820ec010cd008867044d7023968122cc0988604d8602730413f100a7eb0576582c380168920b95205dcd0303a818d0c0cc6406b0f0364741c0380e5600745a03b95c1fb6610ef8089bd846c2823fc81322809bd60513a02a64815e120b72305ff88310261a7d90d8c50725283b75e21be211a748913944c29e27369149f38b5c4c62942346ca1cbec8efbfc80e8447f2925d45957570c5cba6eacd3b7dca1e0d94e45400000000000000000000000000 >>> (21*j))%2097152
private abbrev p38 := Packet 134361629

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_0 : p38 0 25 12503645 := tested v38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_1 : p38 0 37 13672166 := extend v38 12 1168521 h38_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_2 : p38 0 50 14473382 := extend v38 13 801216 h38_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_3 : p38 0 64 15066020 := extend v38 14 592638 h38_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_4 : p38 0 79 15527391 := extend v38 15 461371 h38_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_5 : p38 0 93 15873051 := extend v38 14 345660 h38_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_6 : p38 0 107 16162283 := extend v38 14 289232 h38_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_7 : p38 0 235 17754114 := extend v38 128 1591831 h38_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_8 : p38 0 363 18585761 := extend v38 128 831647 h38_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_9 : p38 0 491 19126639 := extend v38 128 540878 h38_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_10 : p38 0 619 19510355 := extend v38 128 383716 h38_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_11 : p38 0 747 19789622 := extend v38 128 279267 h38_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_12 : p38 0 875 19993878 := extend v38 128 204256 h38_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_13 : p38 0 1003 20139036 := extend v38 128 145158 h38_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_14 : p38 0 1131 20235553 := extend v38 128 96517 h38_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_15 : p38 0 1259 20290992 := extend v38 128 55439 h38_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_16 : p38 0 1387 20309388 := extend v38 128 18396 h38_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_17 : p38 0 1389 20309396 := extend v38 2 8 h38_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_134361629 : prime 7611296 = 134361629 :=
  ranked 1389 134361629 7611296 20309396 (certify 134361629 (by decide +kernel)) (by decide +kernel)
    h38_17 (by decide +kernel)

private def v39 (j : ℕ) : ℕ := (0x119dc08e02047640244e812354092fa04a1802542012ae00978a04d27026b201376c09d1a04f51027cc8141300a214052450298a814d780a8580550702b3d015d700b41a05a6002e340175ac0bc5405f9d030348187c80c8ca06555032ed819b6c0d1a606a4e035ba81b4800dbb6070aa038b381d18c0ede40786d03d9f01f5d00fe340817c04200021d881144408c45046c48248e412aea09ce304fc18284c8147e60aca9059d782d77c172e60be86060730319701983e0d21d06e19037d181cccc0ebda077a503d44c209921168508d94848c1c2500813aba0a03c8538382b954167df0bc41862a6c3260c1b39e0dec90757cc3d1a622aca122478953d04e44e284c51530b0bac48654d235def1d8a98f65a88476249ef326df9960d5ccb41671bc03d22ca2d0795781800000000000000000000000000 >>> (21*j))%2097152
private abbrev p39 := Packet 138074411

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_0 : p39 0 25 12849086 := tested v39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_1 : p39 0 37 14050210 := extend v39 12 1201124 h39_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_2 : p39 0 50 14873973 := extend v39 13 823763 h39_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_3 : p39 0 64 15483305 := extend v39 14 609332 h39_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_4 : p39 0 78 15929448 := extend v39 14 446143 h39_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_5 : p39 0 92 16288899 := extend v39 14 359451 h39_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_6 : p39 0 106 16588670 := extend v39 14 299771 h39_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_7 : p39 0 232 18214934 := extend v39 126 1626264 h39_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_8 : p39 0 360 19078328 := extend v39 128 863394 h39_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_9 : p39 0 488 19638951 := extend v39 128 560623 h39_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_10 : p39 0 616 20036835 := extend v39 128 397884 h39_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_11 : p39 0 744 20327093 := extend v39 128 290258 h39_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_12 : p39 0 872 20540654 := extend v39 128 213561 h39_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_13 : p39 0 1000 20693556 := extend v39 128 152902 h39_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_14 : p39 0 1128 20796883 := extend v39 128 103327 h39_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_15 : p39 0 1256 20858231 := extend v39 128 61348 h39_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_16 : p39 0 1384 20882270 := extend v39 128 24039 h39_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_17 : p39 0 1404 20882736 := extend v39 20 466 h39_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_138074411 : prime 7809460 = 138074411 :=
  ranked 1404 138074411 7809460 20882736 (certify 138074411 (by decide +kernel)) (by decide +kernel)
    h39_17 (by decide +kernel)

private def v40 (j : ℕ) : ℕ := (0x22e6011a0808ec80482b024980127bc0951e04aee0261881319809a1604db50271501398409f30050f7028978146980a4c00532a029b58150c40a9fe0565f02b96015df80b0a40592c02d54816e900bd0a05ede0307e8188240c5b00645a03299019ba80d31606a960359581b1140dc9c070000389601cba00e7560769303bb581ea680fa7e07edd040db02109010bcc0886e04596023ab012346093cb04a978268e813b640a5580540f02a7a8159da0b63005ed102ff901873c0c8fe065bb8344d01ae7a0dda60742983ae381e6280f8c507e2e8409d822628125cf0955a84cbb02706c14bf00a8fa0581002df4a17b720c684068008351b21cb410ead787bd54406a8248a8131e389d430527aa2a763165488c4cb86abca38c311f2049039908b9464de8e28f6c173cacd630477da5406c424afbd69fb200000000000000000000000000 >>> (21*j))%2097152
private abbrev p40 := Packet 145499897

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_0 : p40 0 24 13390291 := tested v40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_1 : p40 0 35 14634830 := extend v40 11 1244539 h40_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_2 : p40 0 48 15563385 := extend v40 13 928555 h40_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_3 : p40 0 61 16199846 := extend v40 13 636461 h40_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_4 : p40 0 75 16697323 := extend v40 14 497477 h40_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_5 : p40 0 89 17090557 := extend v40 14 393234 h40_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_6 : p40 0 103 17416514 := extend v40 14 325957 h40_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_7 : p40 0 116 17681789 := extend v40 13 265275 h40_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_8 : p40 0 244 19293200 := extend v40 128 1611411 h40_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_9 : p40 0 372 20159108 := extend v40 128 865908 h40_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_10 : p40 0 500 20729330 := extend v40 128 570222 h40_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_11 : p40 0 628 21137490 := extend v40 128 408160 h40_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_12 : p40 0 756 21437117 := extend v40 128 299627 h40_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_13 : p40 0 884 21659508 := extend v40 128 222391 h40_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_14 : p40 0 1012 21820033 := extend v40 128 160525 h40_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_15 : p40 0 1140 21930381 := extend v40 128 110348 h40_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_16 : p40 0 1268 21998266 := extend v40 128 67885 h40_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_17 : p40 0 1396 22028168 := extend v40 128 29902 h40_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_18 : p40 0 1439 22030067 := extend v40 43 1899 h40_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_145499897 : prime 8205120 = 145499897 :=
  ranked 1439 145499897 8205120 22030067 (certify 145499897 (by decide +kernel)) (by decide +kernel)
    h40_18 (by decide +kernel)

private def v41 (j : ℕ) : ℕ := (0x1190808d3e04724023d68121c4092e004a280258f812fb80992604cfe027248139fc09e5e04fe9028288142280a35405327029b3814f9c0a9580557a02ae0815a1c0aeb4058b902cc48167480b57a05bac02e988178b00c24206176031cc8192e40cb08067370341001a7640d95806db90372f81bde40e3200734703a3d81d9200ee1607a2403d7a01f8d0101e808295042d102205c113f408c91047a4824bf012c1a0984004cdc827c04144fa0aa61056a982bcb0164560bbc1061b8031734193220cf15068d4835e4c1bbb40e476077b603cae41f4ce100550820b842984236e812ebc099e784f11c28376156120ae1f85abcc2f594186f70cc8006b24436b3c1d90d0f1ea87f91c425c425a3c13b128a1fe454f0c2bbc016ff20cab106dee83a76f200ed90b5c48fc2a503ea2a31517eef4dc9d47b723425aa25c95d74d6000000000000000000000000000 >>> (21*j))%2097152
private abbrev p41 := Packet 149862551

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_0 : p41 0 24 13791699 := tested v41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_1 : p41 0 34 14980874 := extend v41 10 1189175 h41_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_2 : p41 0 46 15907203 := extend v41 12 926329 h41_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_3 : p41 0 59 16598575 := extend v41 13 691372 h41_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_4 : p41 0 73 17133701 := extend v41 14 535126 h41_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_5 : p41 0 87 17550720 := extend v41 14 417019 h41_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_6 : p41 0 101 17894174 := extend v41 14 343454 h41_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_7 : p41 0 114 18171128 := extend v41 13 276954 h41_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_8 : p41 0 136 18573237 := extend v41 22 402109 h41_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_9 : p41 0 264 20037736 := extend v41 128 1464499 h41_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_10 : p41 0 392 20863662 := extend v41 128 825926 h41_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_11 : p41 0 520 21419354 := extend v41 128 555692 h41_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_12 : p41 0 648 21820205 := extend v41 128 400851 h41_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_13 : p41 0 776 22116322 := extend v41 128 296117 h41_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_14 : p41 0 904 22336758 := extend v41 128 220436 h41_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_15 : p41 0 1032 22495983 := extend v41 128 159225 h41_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_16 : p41 0 1160 22605685 := extend v41 128 109702 h41_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_17 : p41 0 1288 22673271 := extend v41 128 67586 h41_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_18 : p41 0 1416 22702727 := extend v41 128 29456 h41_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_19 : p41 0 1458 22704620 := extend v41 42 1893 h41_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_149862551 : prime 8437113 = 149862551 :=
  ranked 1458 149862551 8437113 22704620 (certify 149862551 (by decide +kernel)) (by decide +kernel)
    h41_19 (by decide +kernel)

private def v42 (j : ℕ) : ℕ := (0x8c560468702385011f0409034048a9024a18127f8095d804bb30265e01364409c6604ea2027ff0140c80a1b20517f028fb8148c40a6d2054ea02a988156e80acf80574502bc70161600b24e05a8f02dbd016f3c0b96805d9702f9301808c0c64c06381032d9019bb00cf9a069710353301b1140de3e070330386b01c7d00e832075d803b8e81e40c0f39a07cdb03edd020414107d0085970445f022d2c11a4208fcf049520259bc1333209be404eab828a8414c5c0ae69058ae82cd1416ce80c0320640103297019c9a0d3f506b498372d41c62a0e9df07a8503e190200aa10664085218442a02444c135e209d81850f1c2928e15e120b23105cda83074c190150d14886da5837fc01e41a0f78b0828b843e60268301425a8a5b7056e7e2cbe6178708cf5a4707603bd0120cc21118ac9313e521862b2ad987c8ce1b5e7e4be43e3526a8f57d72800000000000000000000000000 >>> (21*j))%2097152
private abbrev p42 := Packet 153324671

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_0 : p42 0 24 14110220 := tested v42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_1 : p42 0 34 15327116 := extend v42 10 1216896 h42_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_2 : p42 0 46 16275239 := extend v42 12 948123 h42_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_3 : p42 0 59 16982876 := extend v42 13 707637 h42_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_4 : p42 0 72 17496273 := extend v42 13 513397 h42_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_5 : p42 0 86 17929188 := extend v42 14 432915 h42_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_6 : p42 0 100 18284527 := extend v42 14 355339 h42_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_7 : p42 0 113 18569777 := extend v42 13 285250 h42_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_8 : p42 0 125 18805989 := extend v42 12 236212 h42_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_9 : p42 0 253 20402889 := extend v42 128 1596900 h42_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_10 : p42 0 381 21281748 := extend v42 128 878859 h42_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_11 : p42 0 509 21867690 := extend v42 128 585942 h42_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_12 : p42 0 637 22289553 := extend v42 128 421863 h42_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_13 : p42 0 765 22601169 := extend v42 128 311616 h42_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_14 : p42 0 893 22834347 := extend v42 128 233178 h42_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_15 : p42 0 1021 23004164 := extend v42 128 169817 h42_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_16 : p42 0 1149 23122937 := extend v42 128 118773 h42_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_17 : p42 0 1277 23198850 := extend v42 128 75913 h42_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_18 : p42 0 1405 23235463 := extend v42 128 36613 h42_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_19 : p42 0 1473 23240446 := extend v42 68 4983 h42_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_153324671 : prime 8620703 = 153324671 :=
  ranked 1473 153324671 8620703 23240446 (certify 153324671 (by decide +kernel)) (by decide +kernel)
    h42_19 (by decide +kernel)

private def v43 (j : ℕ) : ℕ := (0x22d68117f808c840465c0234e011ebc0902a04839024748124200934a04a0b02517012b44095ec04b5d025d4813214099e804d84026fc8139b809d7004fd5028228142ec0a2100519d0293a814ca40a6fc0554502ace8157140ac560577602be6815fec0b0c0059b102d59016ba80b6b205b9702e528173600bc3c05f32030668184fc0c456062a5031ad81913c0c9920658e0332d019dc80d174069d6035aa81b2000dac606e06037ec81c0a40e24a072120395c01cc380e978076d303b9781df840f1ea07a1f03d3f81ee700f9b007eec040218202fc10464083a404300821e281186a08cf704835824934127600964904bdd0269c013d620a06c050be828ce414cfc0a9300558e82b7c415e5e0b3dd05aa182e8e017cf60c0fe062c78325a81986e0d03a06a3c0368401bd460e2080721903afbc1e2800fd24080c384113c211be11710091360497a425764133ea09bdd05023c29396153920b1e705a2e42e85e17cd70c132862e1c349bc1c1560e45c8754b03ba261fb18102090866dc461e8242c412ea009e81050e8c2bb4e165750bc68c61f3a378851d0b28eed947d3904077c21e5a92ac08a20b8562ea2f43398a36cd3ff67658b3e3b3234ded456dcb618861e1437bd0e25f3e00000000000000000000000000 >>> (21*j))%2097152
private abbrev p43 := Packet 221057231

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_0 : p43 0 23 20103859 := tested v43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_1 : p43 0 30 21490523 := extend v43 7 1386664 h43_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_2 : p43 0 38 22621259 := extend v43 8 1130736 h43_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_3 : p43 0 48 23657437 := extend v43 10 1036178 h43_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_4 : p43 0 59 24501682 := extend v43 11 844245 h43_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_5 : p43 0 70 25143650 := extend v43 11 641968 h43_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_6 : p43 0 82 25703191 := extend v43 12 559541 h43_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_7 : p43 0 93 26133180 := extend v43 11 429989 h43_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_8 : p43 0 104 26498355 := extend v43 11 365175 h43_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_9 : p43 0 115 26827788 := extend v43 11 329433 h43_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_10 : p43 0 126 27126230 := extend v43 11 298442 h43_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_11 : p43 0 137 27396800 := extend v43 11 270570 h43_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_12 : p43 0 147 27623668 := extend v43 10 226868 h43_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_13 : p43 0 157 27834476 := extend v43 10 210808 h43_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_14 : p43 0 167 28030805 := extend v43 10 196329 h43_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_15 : p43 0 176 28198333 := extend v43 9 167528 h43_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_16 : p43 0 304 29899845 := extend v43 128 1701512 h43_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_17 : p43 0 432 30944961 := extend v43 128 1045116 h43_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_18 : p43 0 560 31678824 := extend v43 128 733863 h43_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_19 : p43 0 688 32227877 := extend v43 128 549053 h43_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_20 : p43 0 816 32650186 := extend v43 128 422309 h43_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_21 : p43 0 944 32979500 := extend v43 128 329314 h43_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_22 : p43 0 1072 33234853 := extend v43 128 255353 h43_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_23 : p43 0 1200 33430768 := extend v43 128 195915 h43_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_24 : p43 0 1328 33575479 := extend v43 128 144711 h43_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_25 : p43 0 1456 33674333 := extend v43 128 98854 h43_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_26 : p43 0 1584 33733984 := extend v43 128 59651 h43_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_27 : p43 0 1712 33757611 := extend v43 128 23627 h43_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_28 : p43 0 1736 33758186 := extend v43 24 575 h43_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_221057231 : prime 12177525 = 221057231 :=
  ranked 1736 221057231 12177525 33758186 (certify 221057231 (by decide +kernel)) (by decide +kernel)
    h43_28 (by decide +kernel)

private def v44 (j : ℕ) : ℕ := (0x1162408bb40465302356011c1408e8c04762023d481233c0926c04957024f88128540957204b20025a0012fe00983204c860266581369c09c2e04ea902795813e7809fd4050f4028b401477c0a464052dd029da0151880a97c0567d02b6f815c2c0aee4058b602c898164fc0b34c05b1802e0e0171400b97605ceb02f000178cc0bf040609f03118818ab00c72e06410032620197180cc9a0671d033ef81a3b40d4a006b820367981b8800de1606fa6038be81c7300e58c073c403a3581d3000ed0e0788903c7581e6ac0f57407bd703e2101f5e00fd62080d404123020b3c1086c085a0044090226b811cc208f250495782529812c04098a304d078273bc142900a2f4051ff829760152700abe9056f402c3281641c0b6d205c1302f4e0183240c41b0646c0332d419f160d3ae06bfe0376a41c4880e5a6073ee03bf481ea5c10151082e484226021a8a11ba9093a104ab242613e138ff09e7385171c29e641591f0b4d185bab82f48e1830d0c44f86482c357561c8b00e8140773883c9d4203471063f8889cc4742224c35133820a1148523842c68f16b3c0bf74463886386c71d82d0f2b107f3e6418092271492f8cca4a74579213006619091cd76a07840e3f3bd23df7d4aacab908363754b8a30e2ed2200000000000000000000000000 >>> (21*j))%2097152
private abbrev p44 := Packet 224620271

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_0 : p44 0 23 20427849 := tested v44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_1 : p44 0 30 21836871 := extend v44 7 1409022 h44_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_2 : p44 0 38 22985990 := extend v44 8 1149119 h44_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_3 : p44 0 48 24039098 := extend v44 10 1053108 h44_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_4 : p44 0 59 24897256 := extend v44 11 858158 h44_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_5 : p44 0 70 25549734 := extend v44 11 652478 h44_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_6 : p44 0 81 26075065 := extend v44 11 525331 h44_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_7 : p44 0 92 26518524 := extend v44 11 443459 h44_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_8 : p44 0 103 26894122 := extend v44 11 375598 h44_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_9 : p44 0 114 27231064 := extend v44 11 336942 h44_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_10 : p44 0 125 27536928 := extend v44 11 305864 h44_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_11 : p44 0 136 27813839 := extend v44 11 276911 h44_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_12 : p44 0 146 28045593 := extend v44 10 231754 h44_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_13 : p44 0 156 28261034 := extend v44 10 215441 h44_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_14 : p44 0 166 28461602 := extend v44 10 200568 h44_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_15 : p44 0 175 28632725 := extend v44 9 171123 h44_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_16 : p44 0 303 30367699 := extend v44 128 1734974 h44_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_17 : p44 0 431 31431998 := extend v44 128 1064299 h44_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_18 : p44 0 559 32179223 := extend v44 128 747225 h44_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_19 : p44 0 687 32738473 := extend v44 128 559250 h44_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_20 : p44 0 815 33169123 := extend v44 128 430650 h44_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_21 : p44 0 943 33505485 := extend v44 128 336362 h44_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_22 : p44 0 1071 33766854 := extend v44 128 261369 h44_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_23 : p44 0 1199 33968062 := extend v44 128 201208 h44_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_24 : p44 0 1327 34117605 := extend v44 128 149543 h44_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_25 : p44 0 1455 34220668 := extend v44 128 103063 h44_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_26 : p44 0 1583 34284276 := extend v44 128 63608 h44_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_27 : p44 0 1711 34311560 := extend v44 128 27284 h44_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_28 : p44 0 1749 34312947 := extend v44 38 1387 h44_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_224620271 : prime 12363148 = 224620271 :=
  ranked 1749 224620271 12363148 34312947 (certify 224620271 (by decide +kernel)) (by decide +kernel)
    h44_28 (by decide +kernel)

private def v45 (j : ℕ) : ℕ := (0x23080119a808d8004736023ce011fe4090740485c0244f0126f00944204a440256f012c000975c04c1b026220133c809a3604d80026e7813a9c09e4e04fc0028150142700a1d6051f902939014bdc0a68e053f502a6781562c0abb0057a202bfd0160b80b11c059d902d1d8169b40b5aa05c4802ea18175f40bbda05e2102f97817da80c188061d7031b6818f940c9a8065570330a819ca80cf4a0686e0349c01a9440d78206ce50372f81be4c0e0e6071210397b01cd1c0e8900754803afc81d9540eff607a2603d4081ecac0f8aa07d7d03ef581fc88100c2082a30420202124810be208765044f8822e38120f00913104a5a825aa01301409aad04e1b027c94146fe0a54a0532d02a0e0157300ae570583302cd38169300b96005d6482ffa8188960c6f0065de833e801a5260d6bf06d8b0383281caec0e8fe0759d83cd401f1821050c084cd0431cc2225a11fb3095c404bc7c26a0413d840a0b7852a182a81e15e200b77205cfa82ff6e188950c725865fa0363aa1cf360eb68078f303d7e220aaf10a0608a8f84846225494137ed0a3624536502d0b6170678c22a064f083939c1deda0f61f0810a4426d822edd133dc4a6fa458cf330b479963c0da76079f59402142461a94f5d0bba6b64de1b9708636be000000000000000000000000000 >>> (21*j))%2097152
private abbrev p45 := Packet 227803907

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_0 : p45 0 23 20717274 := tested v45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_1 : p45 0 30 22146307 := extend v45 7 1429033 h45_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_2 : p45 0 37 23185956 := extend v45 7 1039649 h45_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_3 : p45 0 46 24191035 := extend v45 9 1005079 h45_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_4 : p45 0 57 25112077 := extend v45 11 921042 h45_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_5 : p45 0 68 25803763 := extend v45 11 691686 h45_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_6 : p45 0 79 26355670 := extend v45 11 551907 h45_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_7 : p45 0 90 26818456 := extend v45 11 462786 h45_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_8 : p45 0 101 27210412 := extend v45 11 391956 h45_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_9 : p45 0 112 27557383 := extend v45 11 346971 h45_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_10 : p45 0 123 27873361 := extend v45 11 315978 h45_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_11 : p45 0 134 28158707 := extend v45 11 285346 h45_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_12 : p45 0 144 28396575 := extend v45 10 237868 h45_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_13 : p45 0 154 28618174 := extend v45 10 221599 h45_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_14 : p45 0 164 28824110 := extend v45 10 205936 h45_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_15 : p45 0 173 28999146 := extend v45 9 175036 h45_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_16 : p45 0 182 29165702 := extend v45 9 166556 h45_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_17 : p45 0 310 30865857 := extend v45 128 1700155 h45_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_18 : p45 0 438 31921417 := extend v45 128 1055560 h45_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_19 : p45 0 566 32666174 := extend v45 128 744757 h45_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_20 : p45 0 694 33225080 := extend v45 128 558906 h45_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_21 : p45 0 822 33656637 := extend v45 128 431557 h45_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_22 : p45 0 950 33994033 := extend v45 128 337396 h45_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_23 : p45 0 1078 34256670 := extend v45 128 262637 h45_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_24 : p45 0 1206 34459279 := extend v45 128 202609 h45_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_25 : p45 0 1334 34610094 := extend v45 128 150815 h45_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_26 : p45 0 1462 34714260 := extend v45 128 104166 h45_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_27 : p45 0 1590 34779131 := extend v45 128 64871 h45_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_28 : p45 0 1718 34807418 := extend v45 128 28287 h45_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_29 : p45 0 1758 34809204 := extend v45 40 1786 h45_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_227803907 : prime 12528435 = 227803907 :=
  ranked 1758 227803907 12528435 34809204 (certify 227803907 (by decide +kernel)) (by decide +kernel)
    h45_29 (by decide +kernel)

private def v46 (j : ℕ) : ℕ := (0x458f022d28117bc08c540464102395811ec4090b8048bb0246e0124c8092fe049b902532012b500965a04b8b026158132a009a8804d6402763813cec09f3e0501c0283f0143980a24a0514b028c5014b740a6880536b02a148151400aa380558b02ad80159c80ad460571e02bb98161900b1c00598202d02816a3c0b5d805c3002e5f0175000bb4805e5b02fa78180500c106062750316e018c280c6ee064e7032ac01964c0cbfe0679d0345c81a3f00d2f8069b60357b01acec0d96c06e06037eb81c1840e2ec072050396f81d0080e9360757e03b3581de780f23407a6403df901f5280fc9e07f030409082061810542083c30423a02135010d860893a044db822a54117e608d54046f0023db0121c00936504a7f82568012e9c098ff04dfb027780146d60a4550543182aaac158b60af85058a602d240173320bb9905e7082fbb8185b80c60606436832ee019a6c0d2c006a328368dc1be8c0e23c073e183b0e81df3a0f44e07ca183ff4820a801094f085e10453e423662129390973284c67826e06147a80aa820564342bf94169650b6ec05e0b43061818e850d0ba869cdc3695e1bed10e29f0740103db5020ef810bc808989045ea82524012e6409d840522722a6091627a8b9a185ebb4332b51a27b8dc82472a2840f8e21f9d917690927e64b6a827a7495d7d4bd93064d4f374c01cd3e4f80dc8a7b448d2129500d7cd1ad51777289dc13972838ba00000000000000000000000000 >>> (21*j))%2097152
private abbrev p46 := Packet 258678281

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_0 : p46 0 22 23238328 := tested v46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_1 : p46 0 29 24953326 := extend v46 7 1714998 h46_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_2 : p46 0 36 26176861 := extend v46 7 1223535 h46_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_3 : p46 0 44 27246215 := extend v46 8 1069354 h46_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_4 : p46 0 53 28171182 := extend v46 9 924967 h46_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_5 : p46 0 63 28975514 := extend v46 10 804332 h46_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_6 : p46 0 74 29666922 := extend v46 11 691408 h46_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_7 : p46 0 85 30232939 := extend v46 11 566017 h46_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_8 : p46 0 96 30712164 := extend v46 11 479225 h46_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_9 : p46 0 106 31086376 := extend v46 10 374212 h46_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_10 : p46 0 117 31460551 := extend v46 11 374175 h46_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_11 : p46 0 127 31769588 := extend v46 10 309037 h46_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_12 : p46 0 137 32052521 := extend v46 10 282933 h46_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_13 : p46 0 147 32314441 := extend v46 10 261920 h46_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_14 : p46 0 157 32557997 := extend v46 10 243556 h46_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_15 : p46 0 166 32762663 := extend v46 9 204666 h46_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_16 : p46 0 175 32957429 := extend v46 9 194766 h46_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_17 : p46 0 184 33142544 := extend v46 9 185115 h46_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_18 : p46 0 192 33298043 := extend v46 8 155499 h46_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_19 : p46 0 200 33446836 := extend v46 8 148793 h46_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_20 : p46 0 328 35211565 := extend v46 128 1764729 h46_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_21 : p46 0 456 36338572 := extend v46 128 1127007 h46_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_22 : p46 0 584 37147106 := extend v46 128 808534 h46_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_23 : p46 0 712 37760163 := extend v46 128 613057 h46_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_24 : p46 0 840 38239620 := extend v46 128 479457 h46_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_25 : p46 0 968 38618928 := extend v46 128 379308 h46_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_26 : p46 0 1096 38918323 := extend v46 128 299395 h46_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_27 : p46 0 1224 39154259 := extend v46 128 235936 h46_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_28 : p46 0 1352 39335588 := extend v46 128 181329 h46_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_29 : p46 0 1480 39467502 := extend v46 128 131914 h46_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_30 : p46 0 1608 39557264 := extend v46 128 89762 h46_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_31 : p46 0 1736 39608794 := extend v46 128 51530 h46_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_32 : p46 0 1864 39625463 := extend v46 128 16669 h46_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_33 : p46 0 1866 39625473 := extend v46 2 10 h46_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_258678281 : prime 14127728 = 258678281 :=
  ranked 1866 258678281 14127728 39625473 (certify 258678281 (by decide +kernel)) (by decide +kernel)
    h46_33 (by decide +kernel)

/-- The 86 positive indices from the accepted finite reduction. -/
theorem solution86 : OMA.R_oeis_a257926_R1.H1 := by
  intro n hn hm
  interval_cases n
  · refine ⟨194938, 58, 1218, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨97469, 29, 609, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨635280, 210, 285, by decide, by decide, by decide, ?_⟩
    change prime 1905840 + 2 = prime 630 * prime 855
    rw [ranked_30824681, ranked_4657, ranked_6619]
  · refine ⟨432245, 33, 990, by decide, by decide, by decide, ?_⟩
    change prime 1728980 + 2 = prime 132 * prime 3960
    rw [ranked_27785969, ranked_743, ranked_37397]
  · refine ⟨381168, 126, 171, by decide, by decide, by decide, ?_⟩
    change prime 1905840 + 2 = prime 630 * prime 855
    rw [ranked_30824681, ranked_4657, ranked_6619]
  · refine ⟨46908, 18, 144, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨98630, 7, 679, by decide, by decide, by decide, ?_⟩
    change prime 690410 + 2 = prime 49 * prime 4753
    rw [ranked_10416347, ranked_227, ranked_45887]
  · refine ⟨951412, 14, 2443, by decide, by decide, by decide, ?_⟩
    change prime 7611296 + 2 = prime 112 * prime 19544
    rw [ranked_134361629, ranked_613, ranked_219187]
  · refine ⟨211760, 70, 95, by decide, by decide, by decide, ?_⟩
    change prime 1905840 + 2 = prime 630 * prime 855
    rw [ranked_30824681, ranked_4657, ranked_6619]
  · refine ⟨6525, 5, 50, by decide, by decide, by decide, ?_⟩
    change prime 65250 + 2 = prime 50 * prime 500
    rw [ranked_817757, ranked_229, ranked_3571]
  · refine ⟨157180, 12, 360, by decide, by decide, by decide, ?_⟩
    change prime 1728980 + 2 = prime 132 * prime 3960
    rw [ranked_27785969, ranked_743, ranked_37397]
  · refine ⟨23454, 9, 72, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨18628, 8, 60, by decide, by decide, by decide, ?_⟩
    change prime 242164 + 2 = prime 104 * prime 780
    rw [ranked_3379289, ranked_569, ranked_5939]
  · refine ⟨543664, 8, 1396, by decide, by decide, by decide, ?_⟩
    change prime 7611296 + 2 = prime 112 * prime 19544
    rw [ranked_134361629, ranked_613, ranked_219187]
  · refine ⟨127056, 42, 57, by decide, by decide, by decide, ?_⟩
    change prime 1905840 + 2 = prime 630 * prime 855
    rw [ranked_30824681, ranked_4657, ranked_6619]
  · refine ⟨455492, 4, 2176, by decide, by decide, by decide, ?_⟩
    change prime 7287872 + 2 = prime 64 * prime 34816
    rw [ranked_128315177, ranked_311, ranked_412589]
  · refine ⟨250152, 33, 120, by decide, by decide, by decide, ?_⟩
    change prime 4252584 + 2 = prime 561 * prime 2040
    rw [ranked_72430157, ranked_4073, ranked_17783]
  · refine ⟨15636, 6, 48, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨99675, 9, 171, by decide, by decide, by decide, ?_⟩
    change prime 1893825 + 2 = prime 171 * prime 3249
    rw [ranked_30617891, ranked_1019, ranked_30047]
  · refine ⟨108516, 3, 591, by decide, by decide, by decide, ?_⟩
    change prime 2170320 + 2 = prime 60 * prime 11820
    rw [ranked_35409089, ranked_281, ranked_126011]
  · refine ⟨44235, 15, 42, by decide, by decide, by decide, ?_⟩
    change prime 928935 + 2 = prime 315 * prime 882
    rw [ranked_14310557, ranked_2087, ranked_6857]
  · refine ⟨78590, 6, 180, by decide, by decide, by decide, ?_⟩
    change prime 1728980 + 2 = prime 132 * prime 3960
    rw [ranked_27785969, ranked_743, ranked_37397]
  · refine ⟨11768, 12, 14, by decide, by decide, by decide, ?_⟩
    change prime 270664 + 2 = prime 276 * prime 322
    rw [ranked_3810269, ranked_1783, ranked_2137]
  · refine ⟨341880, 6, 666, by decide, by decide, by decide, ?_⟩
    change prime 8205120 + 2 = prime 144 * prime 15984
    rw [ranked_145499897, ranked_827, ranked_175937]
  · refine ⟨2610, 2, 20, by decide, by decide, by decide, ?_⟩
    change prime 65250 + 2 = prime 50 * prime 500
    rw [ranked_817757, ranked_229, ranked_3571]
  · refine ⟨9314, 4, 30, by decide, by decide, by decide, ?_⟩
    change prime 242164 + 2 = prime 104 * prime 780
    rw [ranked_3379289, ranked_569, ranked_5939]
  · refine ⟨10424, 4, 32, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨271832, 4, 698, by decide, by decide, by decide, ?_⟩
    change prime 7611296 + 2 = prime 112 * prime 19544
    rw [ranked_134361629, ranked_613, ranked_219187]
  · refine ⟨6722, 2, 42, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨72344, 2, 394, by decide, by decide, by decide, ?_⟩
    change prime 2170320 + 2 = prime 60 * prime 11820
    rw [ranked_35409089, ranked_281, ranked_126011]
  · refine ⟨89082, 22, 36, by decide, by decide, by decide, ?_⟩
    change prime 2761542 + 2 = prime 682 * prime 1116
    rw [ranked_45761069, ranked_5101, ranked_8971]
  · refine ⟨227746, 2, 1088, by decide, by decide, by decide, ?_⟩
    change prime 7287872 + 2 = prime 64 * prime 34816
    rw [ranked_128315177, ranked_311, ranked_412589]
  · refine ⟨122334, 4, 270, by decide, by decide, by decide, ?_⟩
    change prime 4037022 + 2 = prime 132 * prime 8910
    rw [ranked_68536547, ranked_743, ranked_92243]
  · refine ⟨363622, 2, 1590, by decide, by decide, by decide, ?_⟩
    change prime 12363148 + 2 = prime 68 * prime 54060
    rw [ranked_224620271, ranked_337, ranked_666529]
  · refine ⟨56392, 8, 58, by decide, by decide, by decide, ?_⟩
    change prime 1973720 + 2 = prime 280 * prime 2030
    rw [ranked_31998557, ranked_1811, ranked_17669]
  · refine ⟨7818, 3, 24, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨82356, 16, 38, by decide, by decide, by decide, ?_⟩
    change prime 3047172 + 2 = prime 592 * prime 1406
    rw [ranked_50816627, ranked_4337, ranked_11717]
  · refine ⟨103430, 4, 196, by decide, by decide, by decide, ?_⟩
    change prime 3930340 + 2 = prime 152 * prime 7448
    rw [ranked_66613289, ranked_881, ranked_75611]
  · refine ⟨128436, 4, 234, by decide, by decide, by decide, ?_⟩
    change prime 5009004 + 2 = prime 156 * prime 9126
    rw [ranked_86192441, ranked_911, ranked_94613]
  · refine ⟨47196, 2, 184, by decide, by decide, by decide, ?_⟩
    change prime 1887840 + 2 = prime 80 * prime 7360
    rw [ranked_30515897, ranked_409, ranked_74611]
  · refine ⟨177326, 2, 642, by decide, by decide, by decide, ?_⟩
    change prime 7270366 + 2 = prime 82 * prime 26322
    rw [ranked_127987787, ranked_421, ranked_304009]
  · refine ⟨92036, 2, 332, by decide, by decide, by decide, ?_⟩
    change prime 3865512 + 2 = prime 84 * prime 13944
    rw [ranked_65449247, ranked_433, ranked_151153]
  · refine ⟨9624, 6, 12, by decide, by decide, by decide, ?_⟩
    change prime 413832 + 2 = prime 258 * prime 516
    rw [ranked_6015017, ranked_1627, ranked_3697]
  · refine ⟨39295, 3, 90, by decide, by decide, by decide, ?_⟩
    change prime 1728980 + 2 = prime 132 * prime 3960
    rw [ranked_27785969, ranked_743, ranked_37397]
  · refine ⟨42352, 14, 19, by decide, by decide, by decide, ?_⟩
    change prime 1905840 + 2 = prime 630 * prime 855
    rw [ranked_30824681, ranked_4657, ranked_6619]
  · refine ⟨5884, 6, 7, by decide, by decide, by decide, ?_⟩
    change prime 270664 + 2 = prime 276 * prime 322
    rw [ranked_3810269, ranked_1783, ranked_2137]
  · refine ⟨9367, 1, 70, by decide, by decide, by decide, ?_⟩
    change prime 440249 + 2 = prime 47 * prime 3290
    rw [ranked_6428957, ranked_211, ranked_30469]
  · refine ⟨170940, 3, 333, by decide, by decide, by decide, ?_⟩
    change prime 8205120 + 2 = prime 144 * prime 15984
    rw [ranked_145499897, ranked_827, ranked_175937]
  · refine ⟨14090, 1, 97, by decide, by decide, by decide, ?_⟩
    change prime 690410 + 2 = prime 49 * prime 4753
    rw [ranked_10416347, ranked_227, ranked_45887]
  · refine ⟨1305, 1, 10, by decide, by decide, by decide, ?_⟩
    change prime 65250 + 2 = prime 50 * prime 500
    rw [ranked_817757, ranked_229, ranked_3571]
  · refine ⟨83384, 11, 40, by decide, by decide, by decide, ?_⟩
    change prime 4252584 + 2 = prime 561 * prime 2040
    rw [ranked_72430157, ranked_4073, ranked_17783]
  · refine ⟨4657, 2, 15, by decide, by decide, by decide, ?_⟩
    change prime 242164 + 2 = prime 104 * prime 780
    rw [ranked_3379289, ranked_569, ranked_5939]
  · refine ⟨110413, 13, 42, by decide, by decide, by decide, ?_⟩
    change prime 5851889 + 2 = prime 689 * prime 2226
    rw [ranked_101667029, ranked_5171, ranked_19661]
  · refine ⟨5212, 2, 16, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨36529, 3, 65, by decide, by decide, by decide, ?_⟩
    change prime 2009095 + 2 = prime 165 * prime 3575
    rw [ranked_32609327, ranked_977, ranked_33377]
  · refine ⟨135916, 2, 349, by decide, by decide, by decide, ?_⟩
    change prime 7611296 + 2 = prime 112 * prime 19544
    rw [ranked_134361629, ranked_613, ranked_219187]
  · refine ⟨33225, 3, 57, by decide, by decide, by decide, ?_⟩
    change prime 1893825 + 2 = prime 171 * prime 3249
    rw [ranked_30617891, ranked_1019, ranked_30047]
  · refine ⟨3361, 1, 21, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨21843, 6, 18, by decide, by decide, by decide, ?_⟩
    change prime 1288737 + 2 = prime 354 * prime 1062
    rw [ranked_20305541, ranked_2383, ranked_8521]
  · refine ⟨36172, 1, 197, by decide, by decide, by decide, ?_⟩
    change prime 2170320 + 2 = prime 60 * prime 11820
    rw [ranked_35409089, ranked_281, ranked_126011]
  · refine ⟨141323, 5, 123, by decide, by decide, by decide, ?_⟩
    change prime 8620703 + 2 = prime 305 * prime 7503
    rw [ranked_153324671, ranked_2011, ranked_76243]
  · refine ⟨44541, 11, 18, by decide, by decide, by decide, ?_⟩
    change prime 2761542 + 2 = prime 682 * prime 1116
    rw [ranked_45761069, ranked_5101, ranked_8971]
  · refine ⟨14745, 5, 14, by decide, by decide, by decide, ?_⟩
    change prime 928935 + 2 = prime 315 * prime 882
    rw [ranked_14310557, ranked_2087, ranked_6857]
  · refine ⟨113873, 1, 544, by decide, by decide, by decide, ?_⟩
    change prime 7287872 + 2 = prime 64 * prime 34816
    rw [ranked_128315177, ranked_311, ranked_412589]
  · refine ⟨24867, 4, 28, by decide, by decide, by decide, ?_⟩
    change prime 1616355 + 2 = prime 260 * prime 1820
    rw [ranked_25860797, ranked_1657, ranked_15607]
  · refine ⟨61167, 2, 135, by decide, by decide, by decide, ?_⟩
    change prime 4037022 + 2 = prime 132 * prime 8910
    rw [ranked_68536547, ranked_743, ranked_92243]
  · refine ⟨37686, 1, 176, by decide, by decide, by decide, ?_⟩
    change prime 2524962 + 2 = prime 67 * prime 11792
    rw [ranked_41601071, ranked_331, ranked_125683]
  · refine ⟨181811, 1, 795, by decide, by decide, by decide, ?_⟩
    change prime 12363148 + 2 = prime 68 * prime 54060
    rw [ranked_224620271, ranked_337, ranked_666529]
  · refine ⟨122277, 12, 38, by decide, by decide, by decide, ?_⟩
    change prime 8437113 + 2 = prime 828 * prime 2622
    rw [ranked_149862551, ranked_6359, ranked_23567]
  · refine ⟨28196, 4, 29, by decide, by decide, by decide, ?_⟩
    change prime 1973720 + 2 = prime 280 * prime 2030
    rw [ranked_31998557, ranked_1811, ranked_17669]
  · refine ⟨12653, 1, 58, by decide, by decide, by decide, ?_⟩
    change prime 898363 + 2 = prime 71 * prime 4118
    rw [ranked_13806887, ranked_353, ranked_39113]
  · refine ⟨113960, 2, 222, by decide, by decide, by decide, ?_⟩
    change prime 8205120 + 2 = prime 144 * prime 15984
    rw [ranked_145499897, ranked_827, ranked_175937]
  · refine ⟨24144, 3, 32, by decide, by decide, by decide, ?_⟩
    change prime 1762512 + 2 = prime 219 * prime 2336
    rw [ranked_28361147, ranked_1367, ranked_20747]
  · refine ⟨41178, 8, 19, by decide, by decide, by decide, ?_⟩
    change prime 3047172 + 2 = prime 592 * prime 1406
    rw [ranked_50816627, ranked_4337, ranked_11717]
  · refine ⟨162367, 6, 92, by decide, by decide, by decide, ?_⟩
    change prime 12177525 + 2 = prime 450 * prime 6900
    rw [ranked_221057231, ranked_3181, ranked_69493]
  · refine ⟨51715, 2, 98, by decide, by decide, by decide, ?_⟩
    change prime 3930340 + 2 = prime 152 * prime 7448
    rw [ranked_66613289, ranked_881, ranked_75611]
  · refine ⟨21361, 3, 27, by decide, by decide, by decide, ?_⟩
    change prime 1644797 + 2 = prime 231 * prime 2079
    rw [ranked_26347247, ranked_1453, ranked_18133]
  · refine ⟨64218, 2, 117, by decide, by decide, by decide, ?_⟩
    change prime 5009004 + 2 = prime 156 * prime 9126
    rw [ranked_86192441, ranked_911, ranked_94613]
  · refine ⟨178832, 1, 664, by decide, by decide, by decide, ?_⟩
    change prime 14127728 + 2 = prime 79 * prime 52456
    rw [ranked_258678281, ranked_401, ranked_645083]
  · refine ⟨23598, 1, 92, by decide, by decide, by decide, ?_⟩
    change prime 1887840 + 2 = prime 80 * prime 7360
    rw [ranked_30515897, ranked_409, ranked_74611]
  · refine ⟨13870, 1, 54, by decide, by decide, by decide, ?_⟩
    change prime 1123470 + 2 = prime 81 * prime 4374
    rw [ranked_17534729, ranked_419, ranked_41849]
  · refine ⟨88663, 1, 321, by decide, by decide, by decide, ?_⟩
    change prime 7270366 + 2 = prime 82 * prime 26322
    rw [ranked_127987787, ranked_421, ranked_304009]
  · refine ⟨150945, 3, 161, by decide, by decide, by decide, ?_⟩
    change prime 12528435 + 2 = prime 249 * prime 13363
    rw [ranked_227803907, ranked_1579, ranked_144271]
  · refine ⟨46018, 1, 166, by decide, by decide, by decide, ?_⟩
    change prime 3865512 + 2 = prime 84 * prime 13944
    rw [ranked_65449247, ranked_433, ranked_151153]
  · refine ⟨91876, 3, 98, by decide, by decide, by decide, ?_⟩
    change prime 7809460 + 2 = prime 255 * prime 8330
    rw [ranked_138074411, ranked_1613, ranked_85601]
  · refine ⟨4812, 3, 6, by decide, by decide, by decide, ?_⟩
    change prime 413832 + 2 = prime 258 * prime 516
    rw [ranked_6015017, ranked_1627, ranked_3697]

end A257926Finite.Legendre

theorem OMA.solution : OMA.R_oeis_a257926_R1.H1 := A257926Finite.Legendre.solution86
