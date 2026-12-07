import RankPacket
import CommonPrimeTest

namespace A257926Finite.Legendre

open OMA.S_oeis_a257926 ShortPi RankPacket CommonPrimeTest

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

private def d219187 (j : ℕ) : ℕ :=
  (0x1200001e702000003f203800008d806000014400a00002d501000006140180000df802000022b0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p0 := Packet inclusive d219187 219187

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h0_0 : p0 0 86 26092 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_219187 : prime 19544 = 219187 :=
  ranked d219187 86 219187 19544 26092 (certify 219187 (by decide +kernel)) (by decide +kernel)
    h0_0 (by decide +kernel)

private def d304009 (j : ℕ) : ℕ :=
  (0xa000012b812000029202000005600380000c240600001c080a00003f1010000087601800013640200003040000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p1 := Packet inclusive d304009 304009

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1_0 : p1 0 96 36949 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_304009 : prime 26322 = 304009 :=
  ranked d304009 96 304009 26322 36949 (certify 304009 (by decide +kernel)) (by decide +kernel)
    h1_0 (by decide +kernel)

private def d412589 (j : ℕ) : ℕ :=
  (0x3000005aa0580000bb40a000018f0120000375020000074a038000107c06000026000a000055b0100000b8e0180001a7802000041a0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p2 := Packet inclusive d412589 412589

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h2_0 : p2 0 111 51032 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_412589 : prime 34816 = 412589 :=
  ranked d412589 111 412589 34816 51032 (certify 412589 (by decide +kernel)) (by decide +kernel)
    h2_0 (by decide +kernel)

private def d645083 (j : ℕ) : ℕ :=
  (0x780000e240e00001e301a00003f603000008a405800011f80a000026981200005630200000b5803800019d80600003be00a000086a010000122c018000298802000066c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p3 := Packet inclusive d645083 645083

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3_0 : p3 0 128 81669 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3_1 : p3 128 6 56 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_645083 : prime 52456 = 645083 :=
  ranked d645083 134 645083 52456 81725 (certify 645083 (by decide +kernel)) (by decide +kernel)
    (combine h3_0 h3_1) (by decide +kernel)

private def d666529 (j : ℕ) : ℕ :=
  (0x780000e7c0e00001f001a000041603000008ea058000128c0a000027e81200005910200000bb80380001ab40600003de00a00008b401000012c80180002aec0200006a38000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p4 := Packet inclusive d666529 666529

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4_0 : p4 0 128 84488 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4_1 : p4 128 8 92 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_666529 : prime 54060 = 666529 :=
  ranked d666529 136 666529 54060 84580 (certify 666529 (by decide +kernel)) (by decide +kernel)
    (combine h4_0 h4_1) (by decide +kernel)

private def d817757 (j : ℕ) : ℕ :=
  (0x40000080e07800011840e000025d01a00005000300000ae605800016b00a000030c81200006d40200000e6803800020e80600004c180a0000aae010000171201800034b80200008258000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p5 := Packet inclusive d817757 817757

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h5_0 : p5 0 128 104303 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h5_1 : p5 128 21 523 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_817757 : prime 65250 = 817757 :=
  ranked d817757 149 817757 65250 104826 (certify 817757 (by decide +kernel)) (by decide +kernel)
    (combine h5_0 h5_1) (by decide +kernel)

private def d2675039 (j : ℕ) : ℕ :=
  (0x32000086606000011140b800023b816000049c82a0000a6605000015b80980002c901200005d78260000c0a048000195808800037f010000079b81e000104504400023d60800004b100f0000a1e01c00016b50340002fec0600006d1c0f0000fc081c000234e0240004bee028000ace8020001aa28000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p6 := Packet inclusive d2675039 2675039

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_0 : p6 0 128 342016 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_1 : p6 128 125 19156 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2675039 : prime 194938 = 2675039 :=
  ranked d2675039 253 2675039 194938 361172 (certify 2675039 (by decide +kernel)) (by decide +kernel)
    (combine h6_0 h6_1) (by decide +kernel)

private def d3379289 (j : ℕ) : ℕ :=
  (0xd800026981a00004e30320000a7906000015460b80002c941800005c682e0000d0d0580001b480a800038341400007600260000f3604800020160a000046f01300009a582400014a60440002d660800005f080f0000cd581c0001cc10440003cae0800008a200f00013eb01c0002ca40240005ff2028000da600200021a40000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p7 := Packet inclusive d3379289 3379289

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_0 : p7 0 128 430824 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_1 : p7 128 128 28979 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_2 : p7 256 21 504 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3379289 : prime 242164 = 3379289 :=
  ranked d3379289 277 3379289 242164 460307 (certify 3379289 (by decide +kernel)) (by decide +kernel)
    (combine h7_0 (combine h7_1 h7_2)) (by decide +kernel)

private def d3810269 (j : ℕ) : ℕ :=
  (0x7000014d00d80002b081a00005738360000bb506800017dc0c8000321418000067d82e0000eb90580001ed20c00003f6c17000085302c000112f05400024380a0000503c130000ae7024000174604400033540800006b6c130000e7d8240002078044000447a0800009bc414000167c01c000324f0240006c2c028000f63c0200025ee8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p8 := Packet inclusive d3810269 3810269

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_0 : p8 0 128 485083 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_1 : p8 128 128 34872 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_2 : p8 256 36 1422 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3810269 : prime 270664 = 3810269 :=
  ranked d3810269 292 3810269 270664 521377 (certify 3810269 (by decide +kernel)) (by decide +kernel)
    (combine h8_0 (combine h8_1 h8_2)) (by decide +kernel)

private def d3973691 (j : ℕ) : ℕ :=
  (0x70000158c0e80002cc41c00005ac8360000c2d06800018d60c800034281800006c402e0000f5906400020140c000042201700008ad82c00011ee05400025c20a000053a8130000b608240001850044000358a0800007010130000f2102400021e104400047760a8000a28814000177181c000347c02400070d602800100b802000278e0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p9 := Packet inclusive d3973691 3973691

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_0 : p9 0 128 505600 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_1 : p9 128 128 37093 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_2 : p9 256 40 1861 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_3973691 : prime 281448 = 3973691 :=
  ranked d3973691 296 3973691 281448 544554 (certify 3973691 (by decide +kernel)) (by decide +kernel)
    (combine h9_0 (combine h9_1 h9_2)) (by decide +kernel)

private def d6015017 (j : ℕ) : ℕ :=
  (0x460000dc20880001bd610800039a42300007748440000f4e0840001fdc10000042781f000087703c000124807400025500e00004e981b0000a37034000173c06400030bc0e000064741b0000d370340001b49064000398e0c00007f781c000115a036000250a068000519a0c8000aa981e00016ff83a00033820700006c820d8000f67814000238201c0004f6a024000aa9e028001847c020003bdc8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p10 := Packet inclusive d6015017 6015017

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_0 : p10 0 128 760988 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_1 : p10 128 128 64020 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_2 : p10 256 102 11397 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6015017 : prime 413832 = 6015017 :=
  ranked d6015017 358 6015017 413832 836405 (certify 6015017 (by decide +kernel)) (by decide +kernel)
    (combine h10_0 (combine h10_1 h10_2)) (by decide +kernel)

private def d6428957 (j : ℕ) : ℕ :=
  (0x2400006f70460000e9f0940001d941200003d402300007ee844000105008400021ee10000047101f000090e83c000137d07400027d80e000053fc1b0000aed03c00018e1074000342c0e00006b8c1b0000e200340001d320640003d9a0c000088541c000128e83600027a208000057400f8000b6781e000189a83a000371107000074040d8001076c1400025f381c00054de024000b6640280019f38020003ffa8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p11 := Packet inclusive d6428957 6428957

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_0 : p11 0 128 812640 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_1 : p11 128 128 69320 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_2 : p11 256 109 14047 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_6428957 : prime 440249 = 6428957 :=
  ranked d6428957 365 6428957 440249 896007 (certify 6428957 (by decide +kernel)) (by decide +kernel)
    (combine h11_0 (combine h11_1 h11_2)) (by decide +kernel)

private def d10416347 (j : ℕ) : ℕ :=
  (0x1600004ab42b00009d385400014d10a40002a181400005638270000aec05400017220a40002efc14000061a4270000cb284c0001a3109400036a41200007270230000e9984e0001fa209800040c612800088b42400011d2052000288e0a0000552c138000af9826000171604a0002fb2090000649c118000de94290001e4b05000040a409c0008e3613000128ec250002803058000596e08c000bc280d8001aae4140003d7181c00089700240012756028002a07c0200067a98000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p12 := Packet inclusive d10416347 10416347

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_0 : p12 0 128 1308041 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_1 : p12 128 128 118928 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_2 : p12 256 128 42408 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_3 : p12 384 67 5103 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_10416347 : prime 690410 = 10416347 :=
  ranked d10416347 451 10416347 690410 1474480 (certify 10416347 (by decide +kernel)) (by decide +kernel)
    (combine (combine h12_0 h12_1) (combine h12_2 h12_3)) (by decide +kernel)

private def d13806887 (j : ℕ) : ℕ :=
  (0xd40002d001a00005aac330000b9f06400017a40c40002fba180000612c2f0000cd585c0001b3a0b4000372e160000714c2b0000e5f85e0001e780b80003de616800080e02c00010d205600022b50c0000489217800098342e000136e85a0002a1b0b00005634158000b6282a00017b9060000360c0bc0007168170000e9cc2d0001ebe8580003f810ac00085fa150001285031000284786000055e60bc000bcdc1700018a702d0003516858000769808c000f96a0d800235a014000516a81c000b61902400187700280037b340200089640000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p13 := Packet inclusive d13806887 13806887

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_0 : p13 0 128 1727582 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_1 : p13 128 128 159454 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_2 : p13 256 128 65739 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_3 : p13 384 128 18339 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_4 : p13 512 1 3 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_13806887 : prime 898363 = 13806887 :=
  ranked d13806887 513 13806887 898363 1971117 (certify 13806887 (by decide +kernel)) (by decide +kernel)
    (combine (combine h13_0 h13_1) (combine h13_2 (combine h13_3 h13_4))) (by decide +kernel)

private def d14310557 (j : ℕ) : ℕ :=
  (0xd40002e801a00005dc4330000bfe86400018680c4000314e18000064902f0000d4c05c0001c390c800039361880007540300000ee385e0001f8d0b8000403016800085b82c000116e06200023f80c00004b3c1780009dd02e000142a85a0002baa0b00005964158000bce82a000189c060000380f0bc00075a2170000f2702d0001fe585800041de0ac0008ae6150001332c3100029c4860000590d0bc000c3d417000198d83600037088580007aea08c00102880d80024a5414000546181c000bcc502400195aa0280039bac020008e660000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p14 := Packet inclusive d14310557 14310557

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_0 : p14 0 128 1789861 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_1 : p14 128 128 165413 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_2 : p14 256 128 69117 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_3 : p14 384 128 20730 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_4 : p14 512 9 93 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_14310557 : prime 928935 = 14310557 :=
  ranked d14310557 521 14310557 928935 2045214 (certify 14310557 (by decide +kernel)) (by decide +kernel)
    (combine (combine h14_0 h14_1) (combine h14_2 (combine h14_3 h14_4))) (by decide +kernel)

private def d17534729 (j : ℕ) : ℕ :=
  (0x1c000066fc370000d2a86c0001ae50e8000380a1c80007118380000e8606e0001d9a0d80003bda1a80007a24340001030072000226d0e000045d01b80008f6036000123506a00026b30d00004eb8198000a3ec3200015630620002c210c00005c78178000c1e03500018c486800035ae0cc0006de4190000e840310001e4886000044fe0bc00090a41700012a3835000273086800050e60cc000aaa2190001792831000334c0720006d520e0000f02a1b8001f56436000436f058000969e08c0013ca40d8002ce3814000676081c000e738024001f1060280046bc402000ae7b8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p15 := Packet inclusive d17534729 17534729

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_0 : p15 0 49 1874347 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_1 : p15 49 128 412726 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_2 : p15 177 128 146928 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_3 : p15 305 128 66464 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_4 : p15 433 128 20137 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_5 : p15 561 8 82 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_17534729 : prime 1123470 = 17534729 :=
  ranked d17534729 569 17534729 1123470 2520684 (certify 17534729 (by decide +kernel)) (by decide +kernel)
    (combine (combine h15_0 (combine h15_1 h15_2)) (combine h15_3 (combine h15_4 h15_5))) (by decide +kernel)

private def d20305541 (j : ℕ) : ℕ :=
  (0x7e0001ca60f800039b21e800075ec3c0000f158760001ee90e800040641c800082103e00010b507a00022110f000044fa1d80008ce83a00012b507200027db0e000050ee1b8000a60436000151606a0002ccc0d00005b321d0000be183900018d007000033430dc0006b541b0000e11c350001cc48680003e4a0cc0007fa81900010e0031000232907000050090dc000a7ee1b00015a20350002d7b8680005de50cc000c6001d8001b5783a0003b778860007eba108001166220800244d8360004e19858000ae6308c0016ea00d80033f781400077ad81c0010bb90240023f740280051ea002000ca0c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p16 := Packet inclusive d20305541 20305541

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_0 : p16 0 46 2146458 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_1 : p16 46 128 491278 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_2 : p16 174 128 174776 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_3 : p16 302 128 83583 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_4 : p16 430 128 32634 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_5 : p16 558 47 2476 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_20305541 : prime 1288737 = 20305541 :=
  ranked d20305541 605 20305541 1288737 2931205 (certify 20305541 (by decide +kernel)) (by decide +kernel)
    (combine (combine h16_0 (combine h16_1 h16_2)) (combine h16_3 (combine h16_4 h16_5))) (by decide +kernel)

private def d25860797 (j : ℕ) : ℕ :=
  (0x92000213612000044a22380008a4046000118e88a00023e4110000486c21800094344200012fd88200026f7100000514c1f8000a4743e000152a87a0002b380f000057901d8000b30c4100017c808000032b80fc00067161f0000d3ac3d0001ae7878000393f0ec00074801d0000f300390001fbe070000418d0dc00089401f00011fe03d00024ca8780004fbf0ec000a3501d0001591c390002cf40820006659100000d6a41f8001ba3c480003a1e08e00077f0118000fcc02280022e58440004bd609c000a19713400162c2208002e3dc360006375858000de0908c001d2cc0d8004229c14000986201c00154f1024002dcde02800685200200101558000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p17 := Packet inclusive d25860797 25860797

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_0 : p17 0 42 2690540 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_1 : p17 42 128 649066 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_2 : p17 170 128 229105 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_3 : p17 298 128 116963 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_4 : p17 426 128 56796 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_5 : p17 554 120 15524 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_25860797 : prime 1616355 = 25860797 :=
  ranked d25860797 674 25860797 1616355 3757994 (certify 25860797 (by decide +kernel)) (by decide +kernel)
    (combine (combine h17_0 (combine h17_1 h17_2)) (combine h17_3 (combine h17_4 h17_5))) (by decide +kernel)

private def d26347247 (j : ℕ) : ℕ :=
  (0x9200021c712000045e02380008cc84600011dc88a000248711000049b221800096e042000135808200027aa10000052ca1f8000a7843e000158c07a0002c000f00005932210000b66841000183988000033ab0fc00069001f0000d7d03d0001b720780003a4b0ec00076c01d0000f7c439000205687000042cd0fc0008bce1f000125703d000258307800051420ec000a6661d00015fc0390002dd20820006852100000daba1f8001c2b8480003b3b88e0007a32118001019222800238cc440004d4909c000a49d1340016970208002f1c0360006559058000e23208c001db960d80043690140009b4101c0015b5a024002eaa8028006a48c02001062c0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p18 := Packet inclusive d26347247 26347247

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_0 : p18 0 42 2741297 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_1 : p18 42 128 660401 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_2 : p18 170 128 233461 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_3 : p18 298 128 119703 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_4 : p18 426 128 58727 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_5 : p18 554 126 17051 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_26347247 : prime 1644797 = 26347247 :=
  ranked d26347247 680 26347247 1644797 3830640 (certify 26347247 (by decide +kernel)) (by decide +kernel)
    (combine (combine h18_0 (combine h18_1 h18_2)) (combine h18_3 (combine h18_4 h18_5))) (by decide +kernel)

private def d27785969 (j : ℕ) : ℕ :=
  (0x4a00010fe0920002381120000496023800093f04600012c588a000266d1100004d7e2180009ecc42000145608200029bf100000571c1f8000b06c4500016b60880002e6910c0005e18210000c06841000198b880000368a0fc0006ed81f0000e3ac3d0001cee0780003d910ec0007d741d0001056041000221c08000046760fc00093a81f000135e03d000279d07800055cb0ec000afb41d0001736042000305c0820006e15128000e6d2248001dbc0480003e8088e00080ed1180010fc6228002580c4f000518809c000adaa1340017d242080031ae8360006adc058000ee9008c001f5820d8004716814000a3b801c0016e4b024003135c028007015c0200114800000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p19 := Packet inclusive d27785969 27785969

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_0 : p19 0 41 2878290 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_1 : p19 41 128 704197 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_2 : p19 169 128 247551 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_3 : p19 297 128 128321 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_4 : p19 425 128 64912 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_5 : p19 553 128 21970 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_6 : p19 681 12 184 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_27785969 : prime 1728980 = 27785969 :=
  ranked d27785969 693 27785969 1728980 4045425 (certify 27785969 (by decide +kernel)) (by decide +kernel)
    (combine (combine h19_0 (combine h19_1 h19_2)) (combine (combine h19_3 h19_4) (combine h19_5 h19_6))) (by decide +kernel)

private def d28361147 (j : ℕ) : ℕ :=
  (0x4a000114f09200024331200004ad223800096c446000132788a00027231100004f0a218000a1d04200014bf0820002a9211c00058f0230000b4044500017318880002f6510c0006004210000c444410001a1308000037ab0fc00071221f0000e86c3d0001d8c0780003ede0ec00080001d00010af44100022d008000047f50fc00096c81f00013c883d000287087800057910ec000b3622180017b244200031648960007064128000ebb8248001e5a0480003fca08e00083a6118001157422800264a44f000533989c000b14313400185002080032b7c360006d16058000f37808c001ffdc0d800488dc14000a71b81c00175db02400323b00280072698020011a390000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p20 := Packet inclusive d28361147 28361147

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_0 : p20 0 41 2938005 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_1 : p20 41 128 717773 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_2 : p20 169 128 252669 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_3 : p20 297 128 131504 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_4 : p20 425 128 67221 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_5 : p20 553 128 23848 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_6 : p20 681 19 397 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_28361147 : prime 1762512 = 28361147 :=
  ranked d28361147 700 28361147 1762512 4131417 (certify 28361147 (by decide +kernel)) (by decide +kernel)
    (combine (combine h20_0 (combine h20_1 h20_2)) (combine (combine h20_3 h20_4) (combine h20_5 h20_6))) (by decide +kernel)

private def d30515897 (j : ℕ) : ℕ :=
  (0x13000048be258000925c4a000128809200026b8120000500c238000a18846000148388a00029fc11000054c6218000adb44900016450900002dc611c0005fb4230000c1a04500018ed88800032f510c0006744210000d360410001c130800003bf50fc00079f01f0000fa5c3d0001fd608800043a010c00089ce2100011f784100025890800004d970fc000a2821f0001550c3d0002b8d88a0005e5c110000c14c21800198944200035318960007911128000fdd82480020b144800044b208e0008db51180012ab2280002938c4f00059968b4000bebd134001a29c208003690836000755e85800105ee08c00226ba0d8004e0e414000b3c701c001924502400360c2028007b194020012fa78000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p21 := Packet inclusive d30515897 30515897

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_0 : p21 0 40 3146449 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_1 : p21 40 128 780882 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_2 : p21 168 128 273255 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_3 : p21 296 128 143930 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_4 : p21 424 128 76376 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_5 : p21 552 128 30933 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_6 : p21 680 45 2029 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30515897 : prime 1887840 = 30515897 :=
  ranked d30515897 725 30515897 1887840 4453854 (certify 30515897 (by decide +kernel)) (by decide +kernel)
    (combine (combine h21_0 (combine h21_1 h21_2)) (combine (combine h21_3 h21_4) (combine h21_5 h21_6))) (by decide +kernel)

private def d30617891 (j : ℕ) : ℕ :=
  (0x13000048f225800092c84a000129689200026d41200005050238000a21046000149208a0002a191100005508218000ae3c4900016598900002dec11c0005ff8230000c23c450001903088000331d10c0006792210000d418410001c2a8800003c280fc0007a581f0000fb483d0001fef08800043d910c0008a48210001207c4100025a78800004dd90fc000a3081f0001562c3d0002bb608a0005ead110000c20021800199ec42000355d896000797d128000febc2480020ccc4800044ee08e0008e321180012bb628000295bc5b00059e48b4000bf5c134001a4042080036bf43600075bf85800106d308c002288c0d8004e52814000b46181c00193a002400363a4028007b8280200130ab0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p22 := Packet inclusive d30617891 30617891

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_0 : p22 0 40 3156997 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_1 : p22 40 128 783266 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_2 : p22 168 128 274137 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_3 : p22 296 128 144488 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_4 : p22 424 128 76784 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_5 : p22 552 128 31260 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_6 : p22 680 47 2133 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30617891 : prime 1893825 = 30617891 :=
  ranked d30617891 727 30617891 1893825 4469065 (certify 30617891 (by decide +kernel)) (by decide +kernel)
    (combine (combine h22_0 (combine h22_1 h22_2)) (combine (combine h22_3 h22_4) (combine h22_5 h22_6))) (by decide +kernel)

private def d30824681 (j : ℕ) : ℕ :=
  (0x130000496825800093c44a00012b2892000271312000050d8238000a3284600014b588a0002a5f1100005586250000af6049000167e0900002e3a11c000609e230000c39c45000192e088000337510c0006858210000d59c410001c5c0800003c9a0fc0007b241f0000fcf43d0002029888000445910c0008b38210001225c4100025eb0800004e5e0fc000a4281f000158603d0002c0008a0005f56110000c34c2180019cb84200035bf0960007a59128001007e248002104048000456508e0008f2e1180012dc82800029a405b0005a7b8b4000c0a9134001a6d420800371e0360007688858001089d08c0022c440d8004eda814000b59a01c00196570240036982028007c5740200132ba0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p23 := Packet inclusive d30824681 30824681

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_0 : p23 0 40 3178344 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_1 : p23 40 128 788200 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_2 : p23 168 128 275980 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_3 : p23 296 128 145623 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_4 : p23 424 128 77618 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_5 : p23 552 128 31904 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_6 : p23 680 47 2351 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_30824681 : prime 1905840 = 30824681 :=
  ranked d30824681 727 30824681 1905840 4500020 (certify 30824681 (by decide +kernel)) (by decide +kernel)
    (combine (combine h23_0 (combine h23_1 h23_2)) (combine (combine h23_3 h23_4) (combine h23_5 h23_6))) (by decide +kernel)

private def d31998557 (j : ℕ) : ℕ :=
  (0x9a00025851300004c0625800098f84a0001359092000287812000053c0238000a8ec4600015708980002bf012c00058b4250000b60849000175a8900002ff211c000644a230000caf4450001a25888000357110c0006c5e210000ddac410001d780800003ee20fc0007fd2230001069c450002163088000470610c000909c2100012db8410002768880000516a0fc000aa801f00016608460002dba08a0006313110000cae6218001ac884c00037d48960007f0b1280010a4e24800224a048000481308e00094b51440013966280002b3e05b0005df28b4000c803134001b7002080039374360007b0985800112a808c002416c0d80051d8c14000bc8201c001a5cf0240038abc0280081138020013e6b0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p24 := Packet inclusive d31998557 31998557

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_0 : p24 0 39 3283351 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_1 : p24 39 128 829509 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_2 : p24 167 128 287882 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_3 : p24 295 128 152740 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_4 : p24 423 128 82791 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_5 : p24 551 128 35968 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_6 : p24 679 60 3833 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_31998557 : prime 1973720 = 31998557 :=
  ranked d31998557 739 31998557 1973720 4676074 (certify 31998557 (by decide +kernel)) (by decide +kernel)
    (combine (combine h24_0 (combine h24_1 h24_2)) (combine (combine h24_3 h24_4) (combine h24_5 h24_6))) (by decide +kernel)

private def d32609327 (j : ℕ) : ℕ :=
  (0x9a00026341300004d4a2580009b9c4a00013b00920002930120000553a238000ac0c4d00015d78980002cbb12c0005a5e250000b9784900017cb09000030e311c000661e230000cee0450001aa3088000367c10c0006e6e210000e1d8410001e0a880000401c0fc00082462300010b78450002206088000486710c000937021000133b441000282b08000053040fc000adda2380016cdc460002e9a88a00064fa110000cec0218001b51c4c00038eb89600081761280010f722480022f4448000497a0a400097961440013f5c280002c12c5b0005fbf8b4000cbda134001bf5a208003a4d0360007d6485800117e408c0024c6e0d8005368814000c01a01c001add90240039c1002800838b002001447d8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p25 := Packet inclusive d32609327 32609327

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_0 : p25 0 39 3346147 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_1 : p25 39 128 844372 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_2 : p25 167 128 293225 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_3 : p25 295 128 156101 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_4 : p25 423 128 85240 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_5 : p25 551 128 37863 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_6 : p25 679 67 4672 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_32609327 : prime 2009095 = 32609327 :=
  ranked d32609327 746 32609327 2009095 4767620 (certify 32609327 (by decide +kernel)) (by decide +kernel)
    (combine (combine h25_0 (combine h25_1 h25_2)) (combine (combine h25_3 h25_4) (combine h25_5 h25_6))) (by decide +kernel)

private def d35409089 (j : ℕ) : ℕ :=
  (0x4e00013c989a0002927130000535c258000a7d84a00015420a00002c8113c0005c48270000ba444d00017aa898000308712c00061fc250000c8f44900019d0090000350711c0006ed2230000e07c450001cee8880003b3010c0007806210000f58849000209d89000045a411c0008da423000123044500025010880004ec010c000a06c2100014e74410002bb60920005a41120000bd102380018cbc4600032ae09e0006dcc138000e0e8268001db144c0003de08960008cc115400127322a00026014530004fd88a4000a4b31440015b082e0002fdec6800067fb8b4000dd61134001e5c6208003f4e43600088268580012fe008c0027eea0d8005a8e014000d09901c001d2c2024003eb4c028008ed740200160588000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p26 := Packet inclusive d35409089 35409089

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_0 : p26 0 37 3596599 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_1 : p26 37 128 942843 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_2 : p26 165 128 321429 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_3 : p26 293 128 172981 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_4 : p26 421 128 97327 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_5 : p26 549 128 47164 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_6 : p26 677 98 9849 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_35409089 : prime 2170320 = 35409089 :=
  ranked d35409089 775 35409089 2170320 5188192 (certify 35409089 (by decide +kernel)) (by decide +kernel)
    (combine (combine h26_0 (combine h26_1 h26_2)) (combine (combine h26_3 h26_4) (combine h26_5 h26_6))) (by decide +kernel)

private def d41601071 (j : ℕ) : ℕ :=
  (0x15c00057b02b0000b4605500016f28a80002fd914c0006106290000c3885100018cb0a0000340b13c0006be0270000d9dc4d0001bb489800038d512c00072e2250000ebb0490001e450900003e3713c000822c27000107c84d00021fd898000458712c0008d0c25000120f4490002669090000520c11c000a6ee278001570c4e0002b9d89a0005cd4130000bd1c2580018a304a000337f0a60006a60148000dec0288001d380500003bbc09e000815013800108d22680022f805700048df0c4000a5c11840015b5a300002cb545f0005df08bc000c1bc1a8001980e3480038440680007a3a0b400104251340023aae208004a5e0360009fea85800164f208c002ee6a0d8006a60414000f508820002245302c0049ac202800a7d10020019df70000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p27 := Packet inclusive d41601071 41601071

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_0 : p27 0 35 4178893 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_1 : p27 35 26 440484 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_2 : p27 61 128 797576 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_3 : p27 189 128 330860 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_4 : p27 317 128 187148 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_5 : p27 445 128 109714 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_6 : p27 573 128 57687 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_7 : p27 701 128 17877 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_8 : p27 829 3 14 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_41601071 : prime 2524962 = 41601071 :=
  ranked d41601071 832 41601071 2524962 6120253 (certify 41601071 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h27_0 h27_1) (combine h27_2 h27_3)) (combine (combine h27_4 h27_5) (combine h27_6 (combine h27_7 h27_8)))) (by decide +kernel)

private def d45761069 (j : ℕ) : ℕ :=
  (0x2d0000b96c5900017928b00002fa315c0005fd62b0000c54055000191c8a8000346214c0006a48290000d650510001b2f0a0000391913c0007672270000ef404d0001e698a80003e5514c0007e1429000103005100021450a0000447413c0008f5e270001227c4d00025710980004c9c12c0009b5e2500013e14520002a508a20005a70140000b7e627800179e04e000300c0ae0006644158000d0582a8001b2705400038bc0a60007539148000f59828800202f85000041cd0b40008e8a16400123e42c0002687c5700050468c4000b6761840017e7a36800313906c000676d0d6000d5421a8001c10c348003deb86800086720b40011e2013400273a02080051c8436000afe1058001888d08c00339640d80075000160010d860200025b1e02c00510aa02800b899402001c75c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p28 := Packet inclusive d45761069 45761069

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_0 : p28 0 33 4540680 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_1 : p28 33 25 500616 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_2 : p28 58 128 899608 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_3 : p28 186 128 368681 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_4 : p28 314 128 210393 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_5 : p28 442 128 126475 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_6 : p28 570 128 71240 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_7 : p28 698 128 28696 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_8 : p28 826 40 1733 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_45761069 : prime 2761542 = 45761069 :=
  ranked d45761069 866 45761069 2761542 6748122 (certify 45761069 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h28_0 h28_1) (combine h28_2 h28_3)) (combine (combine h28_4 h28_5) (combine h28_6 (combine h28_7 h28_8)))) (by decide +kernel)

private def d50816627 (j : ℕ) : ℕ :=
  (0xb8000314516c000641a2d0000cc705900019f78b0000348615c00069c02b0000d9cc550001bc38a800039f414c0007598290000ed4c510001e198b00003f2b15c00083382b000109405500021bf0a8000454d14c0008c1e2900011fec5100024fa8a00004c1413c0009f682b800142f856000299e8aa000552c150000acce29800161e4520002f0f0b60006495168000cc942c8001a4745800035780ae00071c5158000e7cc2a8001e378540003f1d0a6000826417400111282e00023d245b00049398b40009e8a194001448e320002ad6863000593d0de000cae31b8001a91c3680036b746c00072ee8d6000eced1e0001f2ee3b80044c946800095580b40013db5134002b8ec208005ad0436000c346058001b3de08c00394560d80081eb0180012b488240029dc602c0059fe402800ccfd802001f9af8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p29 := Packet inclusive d50816627 50816627

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_0 : p29 0 32 5009665 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_1 : p29 32 24 558262 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_2 : p29 56 128 1013692 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_3 : p29 184 128 412119 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_4 : p29 312 128 237544 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_5 : p29 440 128 146323 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_6 : p29 568 128 86678 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_7 : p29 696 128 41527 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_8 : p29 824 84 7229 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_50816627 : prime 3047172 = 50816627 :=
  ranked d50816627 908 50816627 3047172 7513039 (certify 50816627 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h29_0 h29_1) (combine h29_2 h29_3)) (combine (combine h29_4 h29_5) (combine h29_6 (combine h29_7 h29_8)))) (by decide +kernel)

private def d65449247 (j : ℕ) : ℕ :=
  (0x610001d0d8c00003aa719c0007780330000f2b4650001ead0c80003e4d18c0007ec031000103686100021040c000042f017c00086cc2f000116145d00023710b80004a2616c00096aa2d000130606200026a50c20005143180000a8fa2f800155ac5e0002b790ba0005942170000b4a42d80017354640002fb78c6000623b188000cde0308001a1646000035d20be0006e35178000df7e2e8001c9c85c0003ce68cc000823119400108e0320002207863000453e0c400093501840012c1036000271b46b00051ac8d4000a8bb1a400161483a8002e538740005eb10e6000ccdd1c8001a372388003759c70000733f8fa00105f21f000224c63d80046988890009436910001317b21c00283043b800589b068000c04f0b4001991e13400381502080074eb438000fb65860002312909c0049c0411800a74c01a001816b02a0035e9502c0073e860280108074020028b4b8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p30 := Packet inclusive d65449247 65449247

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_0 : p30 0 29 6312716 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_1 : p30 29 20 702915 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_2 : p30 49 21 409976 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_3 : p30 70 128 1106839 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_4 : p30 198 128 491072 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_5 : p30 326 128 294583 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_6 : p30 454 128 190567 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_7 : p30 582 128 122008 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_8 : p30 710 128 71590 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_9 : p30 838 128 30812 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_10 : p30 966 46 2269 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_65449247 : prime 3865512 = 65449247 :=
  ranked d65449247 1012 65449247 3865512 9735347 (certify 65449247 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h30_0 h30_1) (combine h30_2 (combine h30_3 h30_4))) (combine (combine h30_5 (combine h30_6 h30_7)) (combine h30_8 (combine h30_9 h30_10)))) (by decide +kernel)

private def d66613289 (j : ℕ) : ℕ :=
  (0x310000e7f0690001d810d00003b9719c0007978330000f6c0650001f298c80003f6118c00080ea31000107dc6100021970c0000440c17c00089202f00011ac45d000240e0b80004b83190000995031800135ac6200027520c200052ae180000abea2f80015b7c5e0002c3d0ba0005adf170000b7e632800179ec6400030960c600063fa188000d19e308001a9046000036d10be000702b178000e3882e8001d2185c0003e000cc00084901940010d9e3200022a606300046838c400095fa1b400131703600027d006b000532c0d4000abc21d800167b43a8002f2a87400060610e6000d0a21c8001aaf0388003859c7e000755a8fa0010aa91f00022e9a4500047dc88900096d811000136eb21c0028e783b8005a2b068000c3b58b4001a05d134003913a2080076fc838000ffd78600023b200a4004b0f411800aa43c1a001884702a0036de702c0075f88028010cb900200296e10000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p31 := Packet inclusive d66613289 66613289

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_0 : p31 0 29 6425024 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_1 : p31 29 20 715633 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_2 : p31 49 21 417126 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_3 : p31 70 128 1124885 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_4 : p31 198 128 499424 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_5 : p31 326 128 300000 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_6 : p31 454 128 194579 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_7 : p31 582 128 125280 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_8 : p31 710 128 74180 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_9 : p31 838 128 33219 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_10 : p31 966 53 3055 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_66613289 : prime 3930340 = 66613289 :=
  ranked d66613289 1019 66613289 3930340 9912405 (certify 66613289 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h31_0 h31_1) (combine h31_2 (combine h31_3 h31_4))) (combine (combine h31_5 (combine h31_6 h31_7)) (combine h31_8 (combine h31_9 h31_10)))) (by decide +kernel)

private def d68536547 (j : ℕ) : ℕ :=
  (0x350000edf0690001e498d00003d2d19c0007cb8330000fd8465000200d0c8000412818c000849e3100010f4c61000228b0c000045f417c0008cf82f000122b05d00025118ca0004da21900009dae3180013e7c6200028740c20005513180000b0da2f8001659c5e0002d898ce0005d85198000bd3a32800184f06400031fe8c600066fb188000d7b8308001b57c6000038610be0007366178000ea322e8001dfd4670003fd80cc000887b19400115a83200023ae86300048940dc0009a561b40013a663600028fd06b000559a0d4000b0ce1d8001725c3a800308b07400063320e6000d6b41c8001b7823f80039fec7e00078c78fa001126422c0023ec04500049ef0890009b3f9100013fe521c002a1663b8005cca068000c95f0b4001ac61134003ab7e208007a6ac3800107418640024b9e0a4004d38e11800af2d01a001939982a003873e02c007960802801147b802002aa058000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p32 := Packet inclusive d68536547 68536547

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_0 : p32 0 29 6610652 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_1 : p32 29 19 710287 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_2 : p32 48 20 422343 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_3 : p32 68 128 1176906 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_4 : p32 196 128 518094 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_5 : p32 324 128 311176 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_6 : p32 452 128 202417 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_7 : p32 580 128 131629 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_8 : p32 708 128 79207 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_9 : p32 836 128 37660 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_10 : p32 964 69 5005 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_68536547 : prime 4037022 = 68536547 :=
  ranked d68536547 1033 68536547 4037022 10205376 (certify 68536547 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h32_0 h32_1) (combine h32_2 (combine h32_3 h32_4))) (combine (combine h32_5 (combine h32_6 h32_7)) (combine h32_8 (combine h32_9 h32_10)))) (by decide +kernel)

private def d72430157 (j : ℕ) : ℕ :=
  (0x1ac0007a60350000fa4c690001fe78d0000406a19c00083903300010b3c6500021c98c800044bf18c0008bce3100011e006100024678c000049cc17c00094c633800133106600027278ca0005201190000a6bc31800150a0620002ac00c200059e51a8000baf63480017a046800030228ce00062de198000c8343280019b686400034e60c60006cde188000e3fc308001ce70600003ba78be0007a1f1a4000f7d4340001fb9c67000438f8cc000905f19400125ac3800025b946f0004cbf0dc000a34f1b40014c96360002b5b4780005a8f0ee000bb111d800187a03a800335987400068e9902000e311200001d0c23f8003d5407e0007fab918001221722c0025fa6450004e27889000a412910001523021c002c7ac3b800620d068000d4cc0b4001c4b213c003e0bc21800815e03a00116288640026cfb0ac00519b811800b91fc20001aa8602a003ba8f02c0080460028012430c02002d0c50000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p33 := Packet inclusive d72430157 72430157

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_0 : p33 0 28 6928244 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_1 : p33 28 18 750662 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_2 : p33 46 20 468820 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_3 : p33 66 128 1262956 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_4 : p33 194 128 551350 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_5 : p33 322 128 331594 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_6 : p33 450 128 217242 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_7 : p33 578 128 143385 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_8 : p33 706 128 88857 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_9 : p33 834 128 45925 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_10 : p33 962 93 9864 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_72430157 : prime 4252584 = 72430157 :=
  ranked d72430157 1055 72430157 4252584 10798899 (certify 72430157 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h33_0 h33_1) (combine h33_2 (combine h33_3 h33_4))) (combine (combine h33_5 (combine h33_6 h33_7)) (combine h33_8 (combine h33_9 h33_10)))) (by decide +kernel)

private def d86192441 (j : ℕ) : ℕ :=
  (0xe0000442c1bc000898c37000116c06d00023008d8000478f1ac0008fea350001270472000259d0e20004bfb1c00009b3e3780013b9c6e00027ec0da00051551b0000a57a35800152c86a0002b2a0d200057901a0000b09e3880016cb4700002e880de00061891b8000c63236800190806c00032e20d60006b071a8000dea8348001c27c6800039618ce00075ea1c4000eecc380001eb0c6f0003f248dc00082021b4001106a360002286877000473b0ec00091d41d400127f23a00025e447300050a80fe000ac601f80015eaa3e8002d0ac7c0005ba60f6000c2f81e80018d1e3c80033c2c780006c1390a000df35210001d352418003d3d4820007d259200010ecd23c0022a1847000491848d000982611800159a226c002d3dc4d0005d16c99000c361130001927f21c0034f043c80074ad86a000fd278bc0021a7414c0049d282380099e503e0014aef06c002e2d30c0006118814800dc49020001fb8b82a0046ff202c0098a5c028015bb680200359bb0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p34 := Packet inclusive d86192441 86192441

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_0 : p34 0 27 8174180 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_1 : p34 27 16 855229 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_2 : p34 43 18 555827 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_3 : p34 61 18 368573 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_4 : p34 79 128 1314121 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_5 : p34 207 128 613055 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_6 : p34 335 128 378853 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_7 : p34 463 128 255076 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_8 : p34 591 128 173935 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_9 : p34 719 128 114977 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_10 : p34 847 128 67770 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_11 : p34 975 128 28830 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_12 : p34 1103 42 1838 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_86192441 : prime 5009004 = 86192441 :=
  ranked d86192441 1145 86192441 5009004 12902264 (certify 86192441 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h34_0 (combine h34_1 h34_2)) (combine h34_3 (combine h34_4 h34_5))) (combine (combine h34_6 (combine h34_7 h34_8)) (combine (combine h34_9 h34_10) (combine h34_11 h34_12)))) (by decide +kernel)

private def d101667029 (j : ℕ) : ℕ :=
  (0x3d00011a447900023860f0000481d1dc00091663b000127647e00025c30fa0004c201f000098ee3d8001347c7a00027380f20004f7f1e0000a08e3b800145587600028e10ea00053aa1d0000a85439800159187c0002c098f600059201e8000b6123c80017280780002eec0ee0005f961d8000c2b03a80018f147400032d50e600067261c8000d014388001ada87000036e28f400073161e4000ea043c0001d8dc770003c210ec0007e971d4001076e3a000214dc7300043e88fc0008b731f40011a4e3e000244887b0004aad0f400099ba218001423e4280028d94840005458906000aca22080015e4a408002cd74800005f780fe000cbf91f80019ebe45800354bc8a0006c6f912000e69c220001d5a2438003d374860007fcf12800107ee24c002285a490004866c9100093eb1200013ff123c0028ea04f0005657c9d000b3b5938001981d26c003565c4d0006dd78ac000e680134001dad0224003e7083e800899706e0012a858c40027b0315c00570a825800b579843001864a87c00367490d800728401600103d182000256a682a0053bdc02c00b40f6028019a25802003f3b98000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p35 := Packet inclusive d101667029 101667029

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_0 : p35 0 27 9641895 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_1 : p35 27 14 916507 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_2 : p35 41 16 631663 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_3 : p35 57 17 446465 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_4 : p35 74 19 373511 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_5 : p35 93 128 1362586 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_6 : p35 221 128 675369 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_7 : p35 349 128 427881 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_8 : p35 477 128 294687 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_9 : p35 605 128 206271 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_10 : p35 733 128 142914 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_11 : p35 861 128 91961 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_12 : p35 989 128 49287 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_13 : p35 1117 115 13967 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_101667029 : prime 5851889 = 101667029 :=
  ranked d101667029 1232 101667029 5851889 15274964 (certify 101667029 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h35_0 (combine h35_1 h35_2)) (combine (combine h35_3 h35_4) (combine h35_5 h35_6))) (combine (combine h35_7 (combine h35_8 h35_9)) (combine (combine h35_10 h35_11) (combine h35_12 h35_13)))) (by decide +kernel)

private def d127987787 (j : ℕ) : ℕ :=
  (0x8d000235911800047ef22c000905045000122848900024a992200049f624000094684780012b788e00025c611a0004ccb2300009b0c45800137248a00027449120004f60220000a14a43800145cc860002a0510a0005455238000ac5c4680015c788c0002be49160005918228000b3944480016cec880002ec210e0005e60218000bdb04280017ecc8400030c110600062d1208000c7c040800195408000032fa0fe000687c1f8000d2663e8001af9087000372a10c0006fb2214000e482420001d160830003af2104000780e204000f4ce400001f6207f00040018fc00081ef224001063e4400021dec87000453b90c000912a214001273642000254b8830004be491e0009fe82380014cc6468002a14c8c00055c7916000b050228001650e448002de0c880005e7910e000c28325000197b04980033aa4920006aa0922000da3a240001bae44780038b388e00078b793800101d126c0020c4c4d000435a8990008902930001236425c002516c4b0004d56095000a1729480014d4228c002b974510005b5fca1000baa1140001939a27c00339ac588006cde4b0000e28598a002022335c0043436618008a57cb2001222e94000255be23c004e94e40800ad2607a00177a98dc0031f0b198006d8a22d000e460450001eb2f88800448a50e4009025a16001470d424002f1a582a00696ca02c00e2ad2028020455802004f9a70000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p36 := Packet inclusive d127987787 127987787

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_0 : p36 0 25 11910608 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_1 : p36 25 12 1112584 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_2 : p36 37 14 809481 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_3 : p36 51 15 583107 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_4 : p36 66 15 424456 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_5 : p36 81 15 342426 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_6 : p36 96 98 1373779 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_7 : p36 194 128 942535 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_8 : p36 322 128 584944 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_9 : p36 450 128 404705 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_10 : p36 578 128 292167 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_11 : p36 706 128 212337 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_12 : p36 834 128 150913 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_13 : p36 962 128 100984 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_14 : p36 1090 128 58926 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_15 : p36 1218 128 21638 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_16 : p36 1346 16 274 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_127987787 : prime 7270366 = 127987787 :=
  ranked d127987787 1362 127987787 7270366 19325864 (certify 127987787 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h36_0 h36_1) (combine h36_2 h36_3)) (combine (combine h36_4 h36_5) (combine h36_6 h36_7))) (combine (combine (combine h36_8 h36_9) (combine h36_10 h36_11)) (combine (combine h36_12 h36_13) (combine h36_14 (combine h36_15 h36_16))))) (by decide +kernel)

private def d128315177 (j : ℕ) : ℕ :=
  (0x47000117748d000236e118000481b22c00090ae450001232c8900024c09220004a2524000094c24780012c248e00025dc91a0004cfb2300009b6e45800137e88a000275d1120004f93220000a1b04380014694860002a1d10a0005488238000acc44680015d4c8c0002bfb916000594b228000b3fc4480016e10880002edd90e0005e9b218000be224280017fd08400030e01060006317208000c83240800196408000033180fe00068c31f8000d2ec3e8001b0c087000374e90c0006ffa214000e51e420001d280830003b1a1040007861204000f566400001f7507f000402a8fc000824722400106ca4400021f4887000456790c0009184214001280c4200025654830004c1591e000a0532380014d8e468002a30c8c00055ff116000b0c32280016604448002dffc880005eb310e000c30025000198c24980033ce8920006ae8122000dad6240001bc104780038da08e0007907938001028026c0020da84d0004389099000895f130001242625c00252fc4b0004d88095000a1d91480014e1928c002bb3c510005b9bca1000bb1d94000194a427c0033bda588006d258b0000e31a9b0002037a35c00436f6618008ab48b200122e9940002573c23c004ec8040800ad9847a001789c8dc0032120198006dd142d000e4f6050001ec7188e0044b6e0e4009083e1800147e3024002f39082a0069b1e02c00e341e0280205a9802004fce90000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p37 := Packet inclusive d128315177 128315177

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_0 : p37 0 25 11941074 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_1 : p37 25 12 1115443 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_2 : p37 37 14 811611 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_3 : p37 51 15 584588 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_4 : p37 66 15 425531 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_5 : p37 81 15 343251 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_6 : p37 96 14 269275 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_7 : p37 110 128 1494384 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_8 : p37 238 128 786966 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_9 : p37 366 128 512368 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_10 : p37 494 128 362463 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_11 : p37 622 128 262604 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_12 : p37 750 128 190210 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_13 : p37 878 128 133576 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_14 : p37 1006 128 85955 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_15 : p37 1134 128 46402 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_16 : p37 1262 102 10689 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_128315177 : prime 7287872 = 128315177 :=
  ranked d128315177 1364 128315177 7287872 19376390 (certify 128315177 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h37_0 h37_1) (combine h37_2 h37_3)) (combine (combine h37_4 h37_5) (combine h37_6 h37_7))) (combine (combine (combine h37_8 h37_9) (combine h37_10 h37_11)) (combine (combine h37_12 h37_13) (combine h37_14 (combine h37_15 h37_16))))) (by decide +kernel)

private def d134361629 (j : ℕ) : ℕ :=
  (0x24c0008d984900011bfc9100023cc920000483c23c000914e47000123889600024f892a0004b3825000096ea4980012fa492000264f9220004d582400009b2647800139288e000278511a0005051230000a22645800145388a000290991200052e2220000a8a043800154cc900002bef91e000582a238000b41e4680016c408c0002de99160005d3c228000bbf24480017dec8800030f110e00062ca218000c6a442800190d0840003304906000678a208000d156408001a8e880000356f1140006da1224000dcc8440001c5388700039e490c0007541214000efca420001e860830003de29040007e0c20400100f24600020ec08b00043341140008867224001135c44000239688700048b3126000988624800136184880027304900004fc411e000a7eb2380015d96468002c3808c0005a24916000b952228001773444800303a896000634312a000cc64250001ac3c498003647492000700e122000e560240001d168478003b95c9d0007ed99380010ef826c00226f64d00046c28990008ff2130001322825c0026f5853000513a0a5000a9921480015e1228c002dc8c510005ff88a1000c409966001a7d92c800363145880072528c2000edd79b00021be236400469d26280091394b200130a7940002736924400527ce42000b5c4c7c0018a508e200346ca1980072fb22e800efbfc5000203a108e0047f290e40097516180015757024003172e82a006eacd02c00edf72028021e0d80200539150000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p38 := Packet inclusive d134361629 134361629

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_0 : p38 0 25 12503645 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_1 : p38 25 12 1168521 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_2 : p38 37 13 801216 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_3 : p38 50 14 592638 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_4 : p38 64 15 461371 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_5 : p38 79 14 345660 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_6 : p38 93 14 289232 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_7 : p38 107 128 1591831 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_8 : p38 235 128 831647 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_9 : p38 363 128 540878 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_10 : p38 491 128 383716 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_11 : p38 619 128 279267 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_12 : p38 747 128 204256 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_13 : p38 875 128 145158 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_14 : p38 1003 128 96517 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_15 : p38 1131 128 55439 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_16 : p38 1259 128 18396 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_17 : p38 1387 2 8 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_134361629 : prime 7611296 = 134361629 :=
  ranked d134361629 1389 134361629 7611296 20309396 (certify 134361629 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h38_0 h38_1) (combine h38_2 h38_3)) (combine (combine h38_4 h38_5) (combine h38_6 (combine h38_7 h38_8)))) (combine (combine (combine h38_9 h38_10) (combine h38_11 h38_12)) (combine (combine h38_13 h38_14) (combine h38_15 (combine h38_16 h38_17))))) (by decide +kernel)

private def d138074411 (j : ℕ) : ℕ :=
  (0x4b000119dc950002380928000476424c000913a49000123549100024be9320004a1826000095084b80012ae09600025e292a0004d272500009ac8498001376c9200027469220004f512400009f3247800141308e000288511a0005245230000a62a4580014d788a0002a161120005507248000acf44880015d70900002d0691e0005a60238000b8d046800175ac8c0002f151160005f9d228000c0d244800187c888000323290e0006555218000cbb64280019b6c8400034699060006a4e208000d6ea460001b4808b00036ed91400070aa224000e2ce440001d18c870003b7910c000786d214000f67c420001f5d0830003f8d11c000817c23400108004600021d888b00045111140008c452240011b1244000248e4870004aba9260009ce32480013f0648800284c89000051f991e000aca9238001675e468002d77c8c0005cb9916000be8622800181cc4b8003197096000660f92a000d21d250001b8644980037d18920007333122000ebda240001de944f0003d44c9d0008264938001168526c00236524d00048c1c9900094021300013aba29c00280f25300053838a5000ae5514800167df28c002f1065100062a6ca1000c983166001b39e2c80037b2461800757ccc4000f4699b00022aca364004891e62800953d0b2001391394000284c52440054c2c44800bac487c00195348e20035def1ac00762a62e800f65a85000211d888e0049ef30e4009b7e61800160d5c240032d0582a0071bc002c00f48b2028022d078020055e060000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p39 := Packet inclusive d138074411 138074411

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_0 : p39 0 25 12849086 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_1 : p39 25 12 1201124 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_2 : p39 37 13 823763 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_3 : p39 50 14 609332 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_4 : p39 64 14 446143 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_5 : p39 78 14 359451 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_6 : p39 92 14 299771 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_7 : p39 106 126 1626264 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_8 : p39 232 128 863394 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_9 : p39 360 128 560623 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_10 : p39 488 128 397884 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_11 : p39 616 128 290258 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_12 : p39 744 128 213561 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_13 : p39 872 128 152902 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_14 : p39 1000 128 103327 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_15 : p39 1128 128 61348 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_16 : p39 1256 128 24039 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_17 : p39 1384 20 466 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_138074411 : prime 7809460 = 138074411 :=
  ranked d138074411 1404 138074411 7809460 20882736 (certify 138074411 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h39_0 h39_1) (combine h39_2 h39_3)) (combine (combine h39_4 h39_5) (combine h39_6 (combine h39_7 h39_8)))) (combine (combine (combine h39_9 h39_10) (combine h39_11 h39_12)) (combine (combine h39_13 h39_14) (combine h39_15 (combine h39_16 h39_17))))) (by decide +kernel)

private def d145499897 (j : ℕ) : ℕ :=
  (0x26c0008b984d00011a089900023b2130000482b25c00092604f800127bc9e000254793a0004aee27000098624d800131989a00026859320004db52600009c544b800139849600027cc12a00050f7250000a25e4980014698920002930122000532a240000a6d647800150c48e0002a7f92e000565f258000ae584a80015df8940002c29126000592c248000b5524880016e90900002f4291e0005ede238000c1fa46800188248c000316c116000645a228000ca644480019ba88800034c590e0006a96218000d656428001b1148f000372711c0007000234000e258460001cba08b00039d59140007693224000eed6440001ea68870003e9f90c0007edd244001036c48000210908f00042f311c000886e23400116584600023ab08b00048d191400093cb2240012a5e4a800268e8940004ed9126000a558248001503c488002a7a890000567691e000b6302380017b44468002ff909a00061cf132000c8fe26000196ee4b800344d0960006b9e92a000dda6250001d0a6498003ae38a1000798a140000f8c527c001f8ba4f000409d89d000898a13800125cf26c002556a4d0004cbb0990009c1b1500014bf029c002a3e85300058100a5000b7d29480017b7228c0031a105980068008b4000d46c966001cb41310003ab5e628007bd54d900101aa1dc00248a8364004c78e628009d430b400149ea944002a763250005952245800c4cb881001aaf28e60038c311ac007c8122e80103990560022e5188e004de8e0f400a3db01a00173cac2400358c102a0077da502c0101b10028024afbc02005a7ec8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p40 := Packet inclusive d145499897 145499897

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_0 : p40 0 24 13390291 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_1 : p40 24 11 1244539 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_2 : p40 35 13 928555 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_3 : p40 48 13 636461 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_4 : p40 61 14 497477 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_5 : p40 75 14 393234 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_6 : p40 89 14 325957 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_7 : p40 103 13 265275 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_8 : p40 116 128 1611411 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_9 : p40 244 128 865908 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_10 : p40 372 128 570222 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_11 : p40 500 128 408160 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_12 : p40 628 128 299627 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_13 : p40 756 128 222391 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_14 : p40 884 128 160525 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_15 : p40 1012 128 110348 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_16 : p40 1140 128 67885 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_17 : p40 1268 128 29902 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_18 : p40 1396 43 1899 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_145499897 : prime 8205120 = 145499897 :=
  ranked d145499897 1439 145499897 8205120 22030067 (certify 145499897 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h40_0 h40_1) (combine h40_2 h40_3)) (combine (combine h40_4 h40_5) (combine h40_6 (combine h40_7 h40_8)))) (combine (combine (combine h40_9 h40_10) (combine h40_11 (combine h40_12 h40_13))) (combine (combine h40_14 h40_15) (combine h40_16 (combine h40_17 h40_18))))) (by decide +kernel)

private def d149862551 (j : ℕ) : ℕ :=
  (0x4f000119089d000234f938000472426c0008f5a4d000121c49900024b81420004a28280000963e4f80012fb89e000264993a0004cfe2700009c924d800139fc9a00027979320004fe9260000a0a24b800142289600028d512a0005327250000a6ce4980014f9c920002a56122000557a268000ab824c80015a1c980002bad12e00058b9258000b3124a80016748940002d5e9260005bac248000ba6248800178b090000309091e0006176238000c73246800192e48c00032c21160006737228000d040448001a7649300036561240006db9244000dcbe480001bde48f00038c811c0007347234000e8f6460001d9208b0003b859140007a24224000f5e8440001f8d093000407a12400082952440010b44480002205c8f00044fd11c0008c912340011e924600024bf0980004b0692e000984025800133724a80027c0494000513e926000aa612480015aa6488002bcb090000591591e000bbc127000186e04d800317349a00064c8932000cf15260001a3524b80035e4c960006eed12a000e47628c001ded8510003cae4a10007d33940001005527c002082e4f000429849d0008dba1380012ebc26c002679e550004f11ca9000a0dd950001561229c002b87e530005abcca5000bd6514800186f72d000332005a8006b244b4000dacf18e001d90d318003c7aa6d0007f91cd900109711dc0025a3c364004ec4a63800a1fe4b400153c314a002bbc0264005bfc847000cab1081001b7ba0f0003a76f1ac00803b6300010b5c4560023f0a89600503ea0f400a8c541a0017eef424003727502a007b72302c01096a8028025c95c02005d3580000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p41 := Packet inclusive d149862551 149862551

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_0 : p41 0 24 13791699 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_1 : p41 24 10 1189175 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_2 : p41 34 12 926329 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_3 : p41 46 13 691372 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_4 : p41 59 14 535126 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_5 : p41 73 14 417019 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_6 : p41 87 14 343454 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_7 : p41 101 13 276954 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_8 : p41 114 22 402109 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_9 : p41 136 128 1464499 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_10 : p41 264 128 825926 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_11 : p41 392 128 555692 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_12 : p41 520 128 400851 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_13 : p41 648 128 296117 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_14 : p41 776 128 220436 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_15 : p41 904 128 159225 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_16 : p41 1032 128 109702 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_17 : p41 1160 128 67586 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_18 : p41 1288 128 29456 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_19 : p41 1416 42 1893 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_149862551 : prime 8437113 = 149862551 :=
  ranked d149862551 1458 149862551 8437113 22704620 (certify 149862551 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h41_0 h41_1) (combine h41_2 (combine h41_3 h41_4))) (combine (combine h41_5 h41_6) (combine h41_7 (combine h41_8 h41_9)))) (combine (combine (combine h41_10 h41_11) (combine h41_12 (combine h41_13 h41_14))) (combine (combine h41_15 h41_16) (combine h41_17 (combine h41_18 h41_19))))) (by decide +kernel)

private def d153324671 (j : ℕ) : ℕ :=
  (0xa10002315940000468727c0008e144f00011f049d000240d13800048a926c000928651800127f8a200025761420004bb328000099784f800136449e000271993a0004ea22700009ffc4d800140c89a000286c932000517f260000a3ee4b800148c49600029b492a00054ea250000aa624e800156e89c0002b3e1360005745268000af1c4c80016160980002c9392e0005a8f258000b6f44a80016f3c940002e5a1260005d97248000be4c488001808c90000319311e0006381238000cb644680019bb08c00033e69160006971228000d4cc4a0001b11493000378f9240007033244000e1ac480001c7d08f0003a0c91c00075d8234000ee3a460001e40c8b0003ce69140007cdb224000fb744a000204149300041f41240008597244001117c4800022d2c8f000469091c0008fcf23400125484c800259bc980004ccc92e0009be42580013aae4a80028a84940005317126000ae6924800162ba488002cd14900005b3a13a000c03227000190044d800329709a0006726932000d3f5260001ad264b800372d496000718a92a000e9df28c001ea14510003e190a1000802a940001066427c00214864f000442a09d000911315800135e22ac00276065500050f1ca9000a4a39500015e1229c002c8c4530005cda8a5000c1d314800190152d800345225a8006da58b4000dff018e001e41a318003de2c6d000828b8d90010f981dc002683036c005096a63800a5b70b70015b9f94a002cbe6264005e1c247000cf5a481001c1d80f4003bd011b8008330830001118ac560024c4f89600521860f400acab61a00187c8c2400386d782a007e4be02c010f8d4028026a8f402005f5ca0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p42 := Packet inclusive d153324671 153324671

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_0 : p42 0 24 14110220 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_1 : p42 24 10 1216896 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_2 : p42 34 12 948123 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_3 : p42 46 13 707637 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_4 : p42 59 13 513397 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_5 : p42 72 14 432915 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_6 : p42 86 14 355339 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_7 : p42 100 13 285250 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_8 : p42 113 12 236212 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_9 : p42 125 128 1596900 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_10 : p42 253 128 878859 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_11 : p42 381 128 585942 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_12 : p42 509 128 421863 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_13 : p42 637 128 311616 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_14 : p42 765 128 233178 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_15 : p42 893 128 169817 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_16 : p42 1021 128 118773 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_17 : p42 1149 128 75913 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_18 : p42 1277 128 36613 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_19 : p42 1405 68 4983 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_153324671 : prime 8620703 = 153324671 :=
  ranked d153324671 1473 153324671 8620703 23240446 (certify 153324671 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h42_0 h42_1) (combine h42_2 (combine h42_3 h42_4))) (combine (combine h42_5 h42_6) (combine h42_7 (combine h42_8 h42_9)))) (combine (combine (combine h42_10 h42_11) (combine h42_12 (combine h42_13 h42_14))) (combine (combine h42_15 h42_16) (combine h42_17 (combine h42_18 h42_19))))) (by decide +kernel)

private def d221057231 (j : ℕ) : ℕ :=
  (0x34c0008b5a69000117f8d100023211a0000465c33c0008d386700011ebccd000240a998000483932c00091d26500012420d200024d29a20004a0b340000945c6780012b44ce000257b19a0004b5d33000097526580013214ca000267a1920004d843200009bf263800139b8c6000275c18a0004fd5310000a08a61800142ecc20002884182000519d300000a4ea5f80014ca4be00029bf17a0005545318000ab3a6280015714c40002b159860005776308000af9a6080015fecc00002c3017e00059b12f8000b5645e80016ba8bc0002dac9760005b972e8000b94a5c80017360b80002f0f16e0005f322d8000c19a5a800184fcb4000311596600062a52c8000c6b6588001913cb0000326495e000658e2b8000ccb45680019dc8ac000345d15600069d62d4000d6aa5a0001b200b300036b19640006e062c4000dfb2580001c0a4af000389295c00072122b4000e570560001cc38ab0003a5e15400076d32a4000ee5e540001df84a70003c7a94c0007a1f2c4000f4fe580001ee70af0003e6c15c0007eec2b4001008656000202fcab000411915400083a42a40010c025400021e28b4000461a9660008cf72c800120d65880024934b000049d815e00096492b80012f7456800269c0ac0004f58956000a06c2a800142fa5480028ce4a8000533f14e000a930298001563a528002b7c4a40005797962000b3dd2c00016a86578002e8e0ae0005f3d95a000c0fe2b00018b1e55800325a8aa000661b952000d03a2a0001a8f05b00036840b50006f51968000e2082cc001c864590003afbcb100078a0160000fd242bc002030e570004113cad000846f95800117102ec00244d85d000497a4b900095d917000133ea2dc0026f745b0005023cb5000a4e596800153922cc002c79c590005a2e4b1000ba179820017cd730800304ca6080062e1cc0000d26f1a6001c156348003917273000754b0e5000ee899c8001fb1839400408247c000866dcf7001187a21600242c4430004ba80870009e8110d00143a3222002bb4e44800595d495000bc68d1300187cea0c00378853c400742ca6f800eed94cf001f4e4184004077c2c4008796a540012ac08a1002882e12200562ea20c00bd0ce390018a36c620034ffd8b8007658b12800f8ecc1c80234dec2400515b702a00b618802c0187850028037bd0c0200897cf8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p43 := Packet inclusive d221057231 221057231

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_0 : p43 0 23 20103859 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_1 : p43 23 7 1386664 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_2 : p43 30 8 1130736 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_3 : p43 38 10 1036178 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_4 : p43 48 11 844245 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_5 : p43 59 11 641968 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_6 : p43 70 12 559541 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_7 : p43 82 11 429989 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_8 : p43 93 11 365175 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_9 : p43 104 11 329433 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_10 : p43 115 11 298442 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_11 : p43 126 11 270570 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_12 : p43 137 10 226868 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_13 : p43 147 10 210808 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_14 : p43 157 10 196329 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_15 : p43 167 9 167528 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_16 : p43 176 128 1701512 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_17 : p43 304 128 1045116 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_18 : p43 432 128 733863 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_19 : p43 560 128 549053 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_20 : p43 688 128 422309 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_21 : p43 816 128 329314 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_22 : p43 944 128 255353 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_23 : p43 1072 128 195915 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_24 : p43 1200 128 144711 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_25 : p43 1328 128 98854 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_26 : p43 1456 128 59651 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_27 : p43 1584 128 23627 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_28 : p43 1712 24 575 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_221057231 : prime 12177525 = 221057231 :=
  ranked d221057231 1736 221057231 12177525 33758186 (certify 221057231 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h43_0 (combine h43_1 h43_2)) (combine (combine h43_3 h43_4) (combine h43_5 h43_6))) (combine (combine h43_7 (combine h43_8 h43_9)) (combine (combine h43_10 h43_11) (combine h43_12 h43_13)))) (combine (combine (combine h43_14 (combine h43_15 h43_16)) (combine (combine h43_17 h43_18) (combine h43_19 h43_20))) (combine (combine (combine h43_21 h43_22) (combine h43_23 h43_24)) (combine (combine h43_25 h43_26) (combine h43_27 h43_28))))) (by decide +kernel)

private def d224620271 (j : ℕ) : ℕ :=
  (0x6b00011624d500022ed1a8000465334c0008d586900011c14d100023a31a0000476233c0008f52670001233ccd000249b198000495735000093e26980012854d2000255c9a20004b2034000096806780012fe0ce000260c99a0004c863300009996658001369cca000270b9920004ea93200009e566380013e78c600027f518a00050f4310000a2d0618001477cc2000291918200052dd300000a7685f80015188be0002a5f18e000567d318000adbe6280015c2cc40002bb918600058b6308000b22660800164fcc00002cd317e0005b182f8000b8385e80017140bc0002e5d9760005ceb2e8000bc005c800178ccb80002fc116e000609f2d8000c4625a80018ab0b400031cb96600064102c8000c9885880019718b0000332695e000671d2b8000cfbe568001a3b4ac000352816c0006b822d4000d9e65a0001b880b300037859640006fa62c4000e2fa580001c730af000396315c00073c42b4000e8d6560001d300ab0003b4395400078892a4000f1d6540001e6acb30003d5d1640007bd72c4000f884580001f5e0af0003f5895c00080d42b4001048c5600020b3cab000421b15400085a02a4001102454000226b8b400047309660008f252c8001255e5880025298b00004b0115e00098a32b8001341e56800273bcac00050a4156000a2f42a800147fe5480029760a8000549c14e000abe92980015bd0598002c328b20005907162000b6d22c0001704c578002f4e0ae00060c915a000c41b2b000191b055800332d4aa00067c5952000d3ae2a0001aff85b000376a4b50007122168000e5a62cc001cfb8590003bf48b10007a9716000101512bc0020b925700042260ad00086a29580011ba92ec0024e845d0004ab24b9000984f97000138ff2dc00279ce5b0005171cb5000a799168001591f2cc002d346590005bab8c2000bd23986001830d308003113e608006482cd2000d5d59aa001c8b039c003a0507300077388e5000f2751cc00203473e400418fe7c000889cd0c0011d08a160024c35430004ce0887000a11490d00148e1226002c68f4a0005acf095000bf745150018e21a0c00386c73c400760b46f800f2b10d4001fcf998400418092c40089c52540012f8cca1002929d122005792120c00c0198390019091c660035da80b8007840e12800fcef41c8023df7c240052ab282a00b908302c018dd52028038a30c02008bb488000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p44 := Packet inclusive d224620271 224620271

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_0 : p44 0 23 20427849 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_1 : p44 23 7 1409022 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_2 : p44 30 8 1149119 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_3 : p44 38 10 1053108 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_4 : p44 48 11 858158 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_5 : p44 59 11 652478 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_6 : p44 70 11 525331 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_7 : p44 81 11 443459 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_8 : p44 92 11 375598 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_9 : p44 103 11 336942 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_10 : p44 114 11 305864 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_11 : p44 125 11 276911 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_12 : p44 136 10 231754 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_13 : p44 146 10 215441 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_14 : p44 156 10 200568 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_15 : p44 166 9 171123 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_16 : p44 175 128 1734974 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_17 : p44 303 128 1064299 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_18 : p44 431 128 747225 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_19 : p44 559 128 559250 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_20 : p44 687 128 430650 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_21 : p44 815 128 336362 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_22 : p44 943 128 261369 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_23 : p44 1071 128 201208 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_24 : p44 1199 128 149543 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_25 : p44 1327 128 103063 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_26 : p44 1455 128 63608 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_27 : p44 1583 128 27284 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_28 : p44 1711 38 1387 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_224620271 : prime 12363148 = 224620271 :=
  ranked d224620271 1749 224620271 12363148 34312947 (certify 224620271 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h44_0 (combine h44_1 h44_2)) (combine (combine h44_3 h44_4) (combine h44_5 h44_6))) (combine (combine h44_7 (combine h44_8 h44_9)) (combine (combine h44_10 h44_11) (combine h44_12 h44_13)))) (combine (combine (combine h44_14 (combine h44_15 h44_16)) (combine (combine h44_17 h44_18) (combine h44_19 h44_20))) (combine (combine (combine h44_21 h44_22) (combine h44_23 h44_24)) (combine (combine h44_25 h44_26) (combine h44_27 h44_28))))) (by decide +kernel)

private def d227803907 (j : ℕ) : ℕ :=
  (0x35c0008c206b000119a8d500023601a8000473634c0008f386900011fe4d1000241d1a0000485c33c000913c6b800126f0d600025109aa0004a4435000095bc6980012c00d200025d71a20004c1b340000988867800133c8ce000268d99a0004d803300009b9e6580013a9cca00027939920004fc0320000a0546380014270c6000287598a00051f9310000a4e46180014bdcc200029a398200053f5300000a99e648001562cc80002aec18e00057a2318000aff462800160b8c40002c4718600059d9308000b47660800169b4c00002d6a97e0005c482f8000ba865e800175f4bc0002ef69760005e212e8000be5e5c80017da8b8000306216e00061d72d8000c6da5a80018f94b4000326a16600065572c8000cc2a5880019ca8b000033d295e000686e2b8000d270568001a944b700035e096c0006ce52d4000dcbe5a0001be4cb3000383996400071212c4000e5ec580001cd1caf0003a2415c00075482b4000ebf2560001d954ab0003bfd9540007a262d4000f5025a0001ecacb30003e2a9640007d7d2c4000fbd6580001fc88af000403095c00082a32b400108085600021248ab00042f895400087652a400113e25a80022e38b4000483c16600091312c8001296a5880025aa0b00004c0515e0009aad2b8001386c5680027c94ac00051bf956000a54a2a80014cb4548002a0e0a800055cc14e000ae572d000160cc598002cd38b20005a4c162000b9602c00017592578002ffa8ae000622595a000c6f02b0001977a5580033e80aa0006949952000d6bf2dc001b62c5b00038328b500072bb168000e8fe2cc001d676590003cd40b10007c60960001050c2bc002133457000431ccad00088969780011fb32ec00257105d0004bc7cb90009a811700013d842dc00282de5b00052a18b5000aa079680015e202cc002ddc8618005cfa8c4000bfdb98600188953080031c966080065fa0d4000d8ea9d0001cf3639c003ada07300078f30e5000f5f89f40020aaf3e400428187c0008a8f90c0012118a1a0025494430004dfb487000a36250d0014d94252002d0b64a0005c19e95000c22a11500193c220c003939c3cc0077b6871000f61f0d4002042918400426d82cc008bb745580133dc4a10029be91220058cf320c00c2d1e39001963c06b00369d80b80079f5913c01008501c802461a8240053d7402a00bba6b02c0193786028039708402008daf80000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p45 := Packet inclusive d227803907 227803907

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_0 : p45 0 23 20717274 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_1 : p45 23 7 1429033 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_2 : p45 30 7 1039649 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_3 : p45 37 9 1005079 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_4 : p45 46 11 921042 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_5 : p45 57 11 691686 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_6 : p45 68 11 551907 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_7 : p45 79 11 462786 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_8 : p45 90 11 391956 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_9 : p45 101 11 346971 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_10 : p45 112 11 315978 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_11 : p45 123 11 285346 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_12 : p45 134 10 237868 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_13 : p45 144 10 221599 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_14 : p45 154 10 205936 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_15 : p45 164 9 175036 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_16 : p45 173 9 166556 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_17 : p45 182 128 1700155 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_18 : p45 310 128 1055560 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_19 : p45 438 128 744757 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_20 : p45 566 128 558906 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_21 : p45 694 128 431557 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_22 : p45 822 128 337396 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_23 : p45 950 128 262637 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_24 : p45 1078 128 202609 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_25 : p45 1206 128 150815 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_26 : p45 1334 128 104166 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_27 : p45 1462 128 64871 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_28 : p45 1590 128 28287 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_29 : p45 1718 40 1786 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_227803907 : prime 12528435 = 227803907 :=
  ranked d227803907 1758 227803907 12528435 34809204 (certify 227803907 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h45_0 (combine h45_1 h45_2)) (combine (combine h45_3 h45_4) (combine h45_5 h45_6))) (combine (combine (combine h45_7 h45_8) (combine h45_9 h45_10)) (combine (combine h45_11 h45_12) (combine h45_13 h45_14)))) (combine (combine (combine h45_15 (combine h45_16 h45_17)) (combine (combine h45_18 h45_19) (combine h45_20 h45_21))) (combine (combine (combine h45_22 h45_23) (combine h45_24 h45_25)) (combine (combine h45_26 h45_27) (combine h45_28 h45_29))))) (by decide +kernel)

private def d258678281 (j : ℕ) : ℕ :=
  (0x1d8000458f3ac0008b4a75000117bce900023151d0000464139c0008e567300011ec4e5000242e1c800048bb38c00091b871000124c8ea00024bf9d200049b93a000094c87380012b50e600025969ca0004b8b390000985671800132a0e200026a21c20004d643800009d8e6f80013cecde00027cf9ba000501c370000a0fc6d80014398da00028929b2000514b360000a3146b80014b74d600029a21aa000536b350000a8526980015140d20002a8e1b6000558b368000ab606c800159c8d80002b519ae000571e358000aee66a80016190d40002c701a60005982348000b40a6880016a3cd00002d7619e0005c30338000b97c6680017500cc0002ed21960005e5b328000be9e6480018050c8000304198e0006275318000c5b86280018c28c400031bb98600064e7308000cab0608001964cc000032ff97e000679d2f8000d1725e8001a3f0bc00034be17600069b6314000d5ec620001acecc3000365b1840006e06304000dfae600001c184bf00038bb17c00072052f4000e5be5e0001d008bb0003a4d974000757e2e4000ecd65c0001de78b70003c8d1840007a64304000f7e4600001f528bf0003f2797c0007f032f400102425e00020618bb000415097400083c32e400108e85c00021350b7000436196c000893a2d4001136e6080022a54c000045f997e0008d542f80011bc05e80023db0bc000487017600093652e800129fe5c80025680b80004ba716e00098ff2d800137ec5a80027780b400051b5966000a4552c800150c6588002aaacbe000562d97a000af852f000162985d8002d240ba0005ccc972000bb992e000179c25b8002fbb8b6000616e16a000c6062d000190da5980032ee0b2000669b180000d2c02fc001a8ca5f000368dcbd0006fa3178000e23c2ec001cf865d0003b0e8b900077ce970000f44e2dc001f2865b0003ff48b500082a0168001094f2cc002178459000453e4c10008d9898000129392fc0025cca5f0004c678bd0009b8197800147a82ec002aa085d00056434b9000afe51920016965320002dbb0648005e0b4c8000c18618e0018e8536800342ea6c80069cdcd8000da579b2001bed13ac0038a7c7500074010e9000f6d41fc0020ef83f40042f207e000898911000117aa2220025240440004b990890009d84116001489ca2a002a6094b000589ea97000b9a192d0017aed26000332b54c800689ee99800dc8251c001ca8a2200040f8e3f40087e767800117690dd00249f99a0004b6a8310009e9d25a8015d7d4a8002f64c12a0064d4f24000dd3003f801cd3e474003e0370c2008a7b413c01234841c8029500c24005f34682a00d517702c01ca27602804139700200a0e2e8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private abbrev p46 := Packet inclusive d258678281 258678281

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_0 : p46 0 22 23238328 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_1 : p46 22 7 1714998 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_2 : p46 29 7 1223535 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_3 : p46 36 8 1069354 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_4 : p46 44 9 924967 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_5 : p46 53 10 804332 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_6 : p46 63 11 691408 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_7 : p46 74 11 566017 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_8 : p46 85 11 479225 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_9 : p46 96 10 374212 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_10 : p46 106 11 374175 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_11 : p46 117 10 309037 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_12 : p46 127 10 282933 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_13 : p46 137 10 261920 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_14 : p46 147 10 243556 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_15 : p46 157 9 204666 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_16 : p46 166 9 194766 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_17 : p46 175 9 185115 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_18 : p46 184 8 155499 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_19 : p46 192 8 148793 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_20 : p46 200 128 1764729 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_21 : p46 328 128 1127007 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_22 : p46 456 128 808534 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_23 : p46 584 128 613057 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_24 : p46 712 128 479457 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_25 : p46 840 128 379308 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_26 : p46 968 128 299395 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_27 : p46 1096 128 235936 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_28 : p46 1224 128 181329 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_29 : p46 1352 128 131914 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_30 : p46 1480 128 89762 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_31 : p46 1608 128 51530 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_32 : p46 1736 128 16669 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_33 : p46 1864 2 10 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_258678281 : prime 14127728 = 258678281 :=
  ranked d258678281 1866 258678281 14127728 39625473 (certify 258678281 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine (combine h46_0 h46_1) (combine h46_2 h46_3)) (combine (combine h46_4 h46_5) (combine h46_6 h46_7))) (combine (combine (combine h46_8 h46_9) (combine h46_10 h46_11)) (combine (combine h46_12 h46_13) (combine h46_14 (combine h46_15 h46_16))))) (combine (combine (combine (combine h46_17 h46_18) (combine h46_19 h46_20)) (combine (combine h46_21 h46_22) (combine h46_23 h46_24))) (combine (combine (combine h46_25 h46_26) (combine h46_27 h46_28)) (combine (combine h46_29 h46_30) (combine h46_31 (combine h46_32 h46_33)))))) (by decide +kernel)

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
