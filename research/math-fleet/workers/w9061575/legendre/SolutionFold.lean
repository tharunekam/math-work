import FoldRank
import CommonPrimeTest

namespace A257926Finite.Legendre

open OMA.S_oeis_a257926 ShortPi FoldRank CommonPrimeTest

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

private abbrev p0 := Packet 219187

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h0_0 : p0 0 86 26092 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_219187 : prime 19544 = 219187 :=
  ranked 86 219187 19544 26092 (certify 219187 (by decide +kernel)) (by decide +kernel)
    h0_0 (by decide +kernel)

private abbrev p1 := Packet 304009

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1_0 : p1 0 96 36949 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_304009 : prime 26322 = 304009 :=
  ranked 96 304009 26322 36949 (certify 304009 (by decide +kernel)) (by decide +kernel)
    h1_0 (by decide +kernel)

private abbrev p2 := Packet 412589

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h2_0 : p2 0 111 51032 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_412589 : prime 34816 = 412589 :=
  ranked 111 412589 34816 51032 (certify 412589 (by decide +kernel)) (by decide +kernel)
    h2_0 (by decide +kernel)

private abbrev p3 := Packet 645083

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3_0 : p3 0 128 81669 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3_1 : p3 128 6 56 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_645083 : prime 52456 = 645083 :=
  ranked 134 645083 52456 81725 (certify 645083 (by decide +kernel)) (by decide +kernel)
    (combine h3_0 h3_1) (by decide +kernel)

private abbrev p4 := Packet 666529

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4_0 : p4 0 128 84488 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4_1 : p4 128 8 92 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_666529 : prime 54060 = 666529 :=
  ranked 136 666529 54060 84580 (certify 666529 (by decide +kernel)) (by decide +kernel)
    (combine h4_0 h4_1) (by decide +kernel)

private abbrev p5 := Packet 817757

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h5_0 : p5 0 128 104303 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h5_1 : p5 128 21 523 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_817757 : prime 65250 = 817757 :=
  ranked 149 817757 65250 104826 (certify 817757 (by decide +kernel)) (by decide +kernel)
    (combine h5_0 h5_1) (by decide +kernel)

private abbrev p6 := Packet 2675039

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_0 : p6 0 128 342016 := tested (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_1 : p6 128 125 19156 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ranked_2675039 : prime 194938 = 2675039 :=
  ranked 253 2675039 194938 361172 (certify 2675039 (by decide +kernel)) (by decide +kernel)
    (combine h6_0 h6_1) (by decide +kernel)

private abbrev p7 := Packet 3379289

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
  ranked 277 3379289 242164 460307 (certify 3379289 (by decide +kernel)) (by decide +kernel)
    (combine h7_0 (combine h7_1 h7_2)) (by decide +kernel)

private abbrev p8 := Packet 3810269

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
  ranked 292 3810269 270664 521377 (certify 3810269 (by decide +kernel)) (by decide +kernel)
    (combine h8_0 (combine h8_1 h8_2)) (by decide +kernel)

private abbrev p9 := Packet 3973691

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
  ranked 296 3973691 281448 544554 (certify 3973691 (by decide +kernel)) (by decide +kernel)
    (combine h9_0 (combine h9_1 h9_2)) (by decide +kernel)

private abbrev p10 := Packet 6015017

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
  ranked 358 6015017 413832 836405 (certify 6015017 (by decide +kernel)) (by decide +kernel)
    (combine h10_0 (combine h10_1 h10_2)) (by decide +kernel)

private abbrev p11 := Packet 6428957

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
  ranked 365 6428957 440249 896007 (certify 6428957 (by decide +kernel)) (by decide +kernel)
    (combine h11_0 (combine h11_1 h11_2)) (by decide +kernel)

private abbrev p12 := Packet 10416347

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
  ranked 451 10416347 690410 1474480 (certify 10416347 (by decide +kernel)) (by decide +kernel)
    (combine (combine h12_0 h12_1) (combine h12_2 h12_3)) (by decide +kernel)

private abbrev p13 := Packet 13806887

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
  ranked 513 13806887 898363 1971117 (certify 13806887 (by decide +kernel)) (by decide +kernel)
    (combine (combine h13_0 h13_1) (combine h13_2 (combine h13_3 h13_4))) (by decide +kernel)

private abbrev p14 := Packet 14310557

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
  ranked 521 14310557 928935 2045214 (certify 14310557 (by decide +kernel)) (by decide +kernel)
    (combine (combine h14_0 h14_1) (combine h14_2 (combine h14_3 h14_4))) (by decide +kernel)

private abbrev p15 := Packet 17534729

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
  ranked 569 17534729 1123470 2520684 (certify 17534729 (by decide +kernel)) (by decide +kernel)
    (combine (combine h15_0 (combine h15_1 h15_2)) (combine h15_3 (combine h15_4 h15_5))) (by decide +kernel)

private abbrev p16 := Packet 20305541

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
  ranked 605 20305541 1288737 2931205 (certify 20305541 (by decide +kernel)) (by decide +kernel)
    (combine (combine h16_0 (combine h16_1 h16_2)) (combine h16_3 (combine h16_4 h16_5))) (by decide +kernel)

private abbrev p17 := Packet 25860797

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
  ranked 674 25860797 1616355 3757994 (certify 25860797 (by decide +kernel)) (by decide +kernel)
    (combine (combine h17_0 (combine h17_1 h17_2)) (combine h17_3 (combine h17_4 h17_5))) (by decide +kernel)

private abbrev p18 := Packet 26347247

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
  ranked 680 26347247 1644797 3830640 (certify 26347247 (by decide +kernel)) (by decide +kernel)
    (combine (combine h18_0 (combine h18_1 h18_2)) (combine h18_3 (combine h18_4 h18_5))) (by decide +kernel)

private abbrev p19 := Packet 27785969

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
  ranked 693 27785969 1728980 4045425 (certify 27785969 (by decide +kernel)) (by decide +kernel)
    (combine (combine h19_0 (combine h19_1 h19_2)) (combine (combine h19_3 h19_4) (combine h19_5 h19_6))) (by decide +kernel)

private abbrev p20 := Packet 28361147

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
  ranked 700 28361147 1762512 4131417 (certify 28361147 (by decide +kernel)) (by decide +kernel)
    (combine (combine h20_0 (combine h20_1 h20_2)) (combine (combine h20_3 h20_4) (combine h20_5 h20_6))) (by decide +kernel)

private abbrev p21 := Packet 30515897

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
  ranked 725 30515897 1887840 4453854 (certify 30515897 (by decide +kernel)) (by decide +kernel)
    (combine (combine h21_0 (combine h21_1 h21_2)) (combine (combine h21_3 h21_4) (combine h21_5 h21_6))) (by decide +kernel)

private abbrev p22 := Packet 30617891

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
  ranked 727 30617891 1893825 4469065 (certify 30617891 (by decide +kernel)) (by decide +kernel)
    (combine (combine h22_0 (combine h22_1 h22_2)) (combine (combine h22_3 h22_4) (combine h22_5 h22_6))) (by decide +kernel)

private abbrev p23 := Packet 30824681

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
  ranked 727 30824681 1905840 4500020 (certify 30824681 (by decide +kernel)) (by decide +kernel)
    (combine (combine h23_0 (combine h23_1 h23_2)) (combine (combine h23_3 h23_4) (combine h23_5 h23_6))) (by decide +kernel)

private abbrev p24 := Packet 31998557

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
  ranked 739 31998557 1973720 4676074 (certify 31998557 (by decide +kernel)) (by decide +kernel)
    (combine (combine h24_0 (combine h24_1 h24_2)) (combine (combine h24_3 h24_4) (combine h24_5 h24_6))) (by decide +kernel)

private abbrev p25 := Packet 32609327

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
  ranked 746 32609327 2009095 4767620 (certify 32609327 (by decide +kernel)) (by decide +kernel)
    (combine (combine h25_0 (combine h25_1 h25_2)) (combine (combine h25_3 h25_4) (combine h25_5 h25_6))) (by decide +kernel)

private abbrev p26 := Packet 35409089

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
  ranked 775 35409089 2170320 5188192 (certify 35409089 (by decide +kernel)) (by decide +kernel)
    (combine (combine h26_0 (combine h26_1 h26_2)) (combine (combine h26_3 h26_4) (combine h26_5 h26_6))) (by decide +kernel)

private abbrev p27 := Packet 41601071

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
  ranked 832 41601071 2524962 6120253 (certify 41601071 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h27_0 h27_1) (combine h27_2 h27_3)) (combine (combine h27_4 h27_5) (combine h27_6 (combine h27_7 h27_8)))) (by decide +kernel)

private abbrev p28 := Packet 45761069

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
  ranked 866 45761069 2761542 6748122 (certify 45761069 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h28_0 h28_1) (combine h28_2 h28_3)) (combine (combine h28_4 h28_5) (combine h28_6 (combine h28_7 h28_8)))) (by decide +kernel)

private abbrev p29 := Packet 50816627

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
  ranked 908 50816627 3047172 7513039 (certify 50816627 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h29_0 h29_1) (combine h29_2 h29_3)) (combine (combine h29_4 h29_5) (combine h29_6 (combine h29_7 h29_8)))) (by decide +kernel)

private abbrev p30 := Packet 65449247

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
  ranked 1012 65449247 3865512 9735347 (certify 65449247 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h30_0 h30_1) (combine h30_2 (combine h30_3 h30_4))) (combine (combine h30_5 (combine h30_6 h30_7)) (combine h30_8 (combine h30_9 h30_10)))) (by decide +kernel)

private abbrev p31 := Packet 66613289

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
  ranked 1019 66613289 3930340 9912405 (certify 66613289 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h31_0 h31_1) (combine h31_2 (combine h31_3 h31_4))) (combine (combine h31_5 (combine h31_6 h31_7)) (combine h31_8 (combine h31_9 h31_10)))) (by decide +kernel)

private abbrev p32 := Packet 68536547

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
  ranked 1033 68536547 4037022 10205376 (certify 68536547 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h32_0 h32_1) (combine h32_2 (combine h32_3 h32_4))) (combine (combine h32_5 (combine h32_6 h32_7)) (combine h32_8 (combine h32_9 h32_10)))) (by decide +kernel)

private abbrev p33 := Packet 72430157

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
  ranked 1055 72430157 4252584 10798899 (certify 72430157 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h33_0 h33_1) (combine h33_2 (combine h33_3 h33_4))) (combine (combine h33_5 (combine h33_6 h33_7)) (combine h33_8 (combine h33_9 h33_10)))) (by decide +kernel)

private abbrev p34 := Packet 86192441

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
  ranked 1145 86192441 5009004 12902264 (certify 86192441 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h34_0 (combine h34_1 h34_2)) (combine h34_3 (combine h34_4 h34_5))) (combine (combine h34_6 (combine h34_7 h34_8)) (combine (combine h34_9 h34_10) (combine h34_11 h34_12)))) (by decide +kernel)

private abbrev p35 := Packet 101667029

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
  ranked 1232 101667029 5851889 15274964 (certify 101667029 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine h35_0 (combine h35_1 h35_2)) (combine (combine h35_3 h35_4) (combine h35_5 h35_6))) (combine (combine h35_7 (combine h35_8 h35_9)) (combine (combine h35_10 h35_11) (combine h35_12 h35_13)))) (by decide +kernel)

private abbrev p36 := Packet 127987787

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
  ranked 1362 127987787 7270366 19325864 (certify 127987787 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h36_0 h36_1) (combine h36_2 h36_3)) (combine (combine h36_4 h36_5) (combine h36_6 h36_7))) (combine (combine (combine h36_8 h36_9) (combine h36_10 h36_11)) (combine (combine h36_12 h36_13) (combine h36_14 (combine h36_15 h36_16))))) (by decide +kernel)

private abbrev p37 := Packet 128315177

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
  ranked 1364 128315177 7287872 19376390 (certify 128315177 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h37_0 h37_1) (combine h37_2 h37_3)) (combine (combine h37_4 h37_5) (combine h37_6 h37_7))) (combine (combine (combine h37_8 h37_9) (combine h37_10 h37_11)) (combine (combine h37_12 h37_13) (combine h37_14 (combine h37_15 h37_16))))) (by decide +kernel)

private abbrev p38 := Packet 134361629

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
  ranked 1389 134361629 7611296 20309396 (certify 134361629 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h38_0 h38_1) (combine h38_2 h38_3)) (combine (combine h38_4 h38_5) (combine h38_6 (combine h38_7 h38_8)))) (combine (combine (combine h38_9 h38_10) (combine h38_11 h38_12)) (combine (combine h38_13 h38_14) (combine h38_15 (combine h38_16 h38_17))))) (by decide +kernel)

private abbrev p39 := Packet 138074411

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
  ranked 1404 138074411 7809460 20882736 (certify 138074411 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h39_0 h39_1) (combine h39_2 h39_3)) (combine (combine h39_4 h39_5) (combine h39_6 (combine h39_7 h39_8)))) (combine (combine (combine h39_9 h39_10) (combine h39_11 h39_12)) (combine (combine h39_13 h39_14) (combine h39_15 (combine h39_16 h39_17))))) (by decide +kernel)

private abbrev p40 := Packet 145499897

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
  ranked 1439 145499897 8205120 22030067 (certify 145499897 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h40_0 h40_1) (combine h40_2 h40_3)) (combine (combine h40_4 h40_5) (combine h40_6 (combine h40_7 h40_8)))) (combine (combine (combine h40_9 h40_10) (combine h40_11 (combine h40_12 h40_13))) (combine (combine h40_14 h40_15) (combine h40_16 (combine h40_17 h40_18))))) (by decide +kernel)

private abbrev p41 := Packet 149862551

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
  ranked 1458 149862551 8437113 22704620 (certify 149862551 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h41_0 h41_1) (combine h41_2 (combine h41_3 h41_4))) (combine (combine h41_5 h41_6) (combine h41_7 (combine h41_8 h41_9)))) (combine (combine (combine h41_10 h41_11) (combine h41_12 (combine h41_13 h41_14))) (combine (combine h41_15 h41_16) (combine h41_17 (combine h41_18 h41_19))))) (by decide +kernel)

private abbrev p42 := Packet 153324671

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
  ranked 1473 153324671 8620703 23240446 (certify 153324671 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h42_0 h42_1) (combine h42_2 (combine h42_3 h42_4))) (combine (combine h42_5 h42_6) (combine h42_7 (combine h42_8 h42_9)))) (combine (combine (combine h42_10 h42_11) (combine h42_12 (combine h42_13 h42_14))) (combine (combine h42_15 h42_16) (combine h42_17 (combine h42_18 h42_19))))) (by decide +kernel)

private abbrev p43 := Packet 221057231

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
  ranked 1736 221057231 12177525 33758186 (certify 221057231 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h43_0 (combine h43_1 h43_2)) (combine (combine h43_3 h43_4) (combine h43_5 h43_6))) (combine (combine h43_7 (combine h43_8 h43_9)) (combine (combine h43_10 h43_11) (combine h43_12 h43_13)))) (combine (combine (combine h43_14 (combine h43_15 h43_16)) (combine (combine h43_17 h43_18) (combine h43_19 h43_20))) (combine (combine (combine h43_21 h43_22) (combine h43_23 h43_24)) (combine (combine h43_25 h43_26) (combine h43_27 h43_28))))) (by decide +kernel)

private abbrev p44 := Packet 224620271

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
  ranked 1749 224620271 12363148 34312947 (certify 224620271 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h44_0 (combine h44_1 h44_2)) (combine (combine h44_3 h44_4) (combine h44_5 h44_6))) (combine (combine h44_7 (combine h44_8 h44_9)) (combine (combine h44_10 h44_11) (combine h44_12 h44_13)))) (combine (combine (combine h44_14 (combine h44_15 h44_16)) (combine (combine h44_17 h44_18) (combine h44_19 h44_20))) (combine (combine (combine h44_21 h44_22) (combine h44_23 h44_24)) (combine (combine h44_25 h44_26) (combine h44_27 h44_28))))) (by decide +kernel)

private abbrev p45 := Packet 227803907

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
  ranked 1758 227803907 12528435 34809204 (certify 227803907 (by decide +kernel)) (by decide +kernel)
    (combine (combine (combine (combine h45_0 (combine h45_1 h45_2)) (combine (combine h45_3 h45_4) (combine h45_5 h45_6))) (combine (combine (combine h45_7 h45_8) (combine h45_9 h45_10)) (combine (combine h45_11 h45_12) (combine h45_13 h45_14)))) (combine (combine (combine h45_15 (combine h45_16 h45_17)) (combine (combine h45_18 h45_19) (combine h45_20 h45_21))) (combine (combine (combine h45_22 h45_23) (combine h45_24 h45_25)) (combine (combine h45_26 h45_27) (combine h45_28 h45_29))))) (by decide +kernel)

private abbrev p46 := Packet 258678281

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
  ranked 1866 258678281 14127728 39625473 (certify 258678281 (by decide +kernel)) (by decide +kernel)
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
