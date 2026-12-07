import ShortRank

namespace A257926Finite.Legendre

open OMA.S_oeis_a257926

private theorem at_small (rank p : ℕ) (h : p < 200000 ∧ 0 < rank ∧
    primePrefix p = rank-1 ∧ primePrefix (p+1) = rank) : prime rank = p := by
  obtain ⟨hb, hr, h0, h1⟩ := h
  have c0 := (primePrefix_correct (n:=p) (by omega)).trans h0
  have c1 := (primePrefix_correct (n:=p+1) (by omega)).trans h1
  have hp : p.Prime := (Nat.count_succ_eq_succ_count_iff (p:=Nat.Prime) (n:=p)).mp (by omega)
  exact prime_at_of_count hp c0

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem ranked_3 : prime 2 = 3 := at_small 2 3 (by decide +kernel)

private theorem ranked_5 : prime 3 = 5 := at_small 3 5 (by decide +kernel)

private theorem ranked_7 : prime 4 = 7 := at_small 4 7 (by decide +kernel)

private theorem ranked_13 : prime 6 = 13 := at_small 6 13 (by decide +kernel)

private theorem ranked_19 : prime 8 = 19 := at_small 8 19 (by decide +kernel)

private theorem ranked_23 : prime 9 = 23 := at_small 9 23 (by decide +kernel)

private theorem ranked_31 : prime 11 = 31 := at_small 11 31 (by decide +kernel)

private theorem ranked_37 : prime 12 = 37 := at_small 12 37 (by decide +kernel)

private theorem ranked_47 : prime 15 = 47 := at_small 15 47 (by decide +kernel)

private theorem ranked_71 : prime 20 = 71 := at_small 20 71 (by decide +kernel)

private theorem ranked_73 : prime 21 = 73 := at_small 21 73 (by decide +kernel)

private theorem ranked_79 : prime 22 = 79 := at_small 22 79 (by decide +kernel)

private theorem ranked_89 : prime 24 = 89 := at_small 24 89 (by decide +kernel)

private theorem ranked_107 : prime 28 = 107 := at_small 28 107 (by decide +kernel)

private theorem ranked_113 : prime 30 = 113 := at_small 30 113 (by decide +kernel)

private theorem ranked_131 : prime 32 = 131 := at_small 32 131 (by decide +kernel)

private theorem ranked_149 : prime 35 = 149 := at_small 35 149 (by decide +kernel)

private theorem ranked_151 : prime 36 = 151 := at_small 36 151 (by decide +kernel)

private theorem ranked_157 : prime 37 = 157 := at_small 37 157 (by decide +kernel)

private theorem ranked_173 : prime 40 = 173 := at_small 40 173 (by decide +kernel)

private theorem ranked_179 : prime 41 = 179 := at_small 41 179 (by decide +kernel)

private theorem ranked_191 : prime 43 = 191 := at_small 43 191 (by decide +kernel)

private theorem ranked_211 : prime 47 = 211 := at_small 47 211 (by decide +kernel)

private theorem ranked_223 : prime 48 = 223 := at_small 48 223 (by decide +kernel)

private theorem ranked_227 : prime 49 = 227 := at_small 49 227 (by decide +kernel)

private theorem ranked_229 : prime 50 = 229 := at_small 50 229 (by decide +kernel)

private theorem ranked_233 : prime 51 = 233 := at_small 51 233 (by decide +kernel)

private theorem ranked_239 : prime 52 = 239 := at_small 52 239 (by decide +kernel)

private theorem ranked_271 : prime 58 = 271 := at_small 58 271 (by decide +kernel)

private theorem ranked_281 : prime 60 = 281 := at_small 60 281 (by decide +kernel)

private theorem ranked_311 : prime 64 = 311 := at_small 64 311 (by decide +kernel)

private theorem ranked_331 : prime 67 = 331 := at_small 67 331 (by decide +kernel)

private theorem ranked_337 : prime 68 = 337 := at_small 68 337 (by decide +kernel)

private theorem ranked_353 : prime 71 = 353 := at_small 71 353 (by decide +kernel)

private theorem ranked_389 : prime 77 = 389 := at_small 77 389 (by decide +kernel)

private theorem ranked_401 : prime 79 = 401 := at_small 79 401 (by decide +kernel)

private theorem ranked_409 : prime 80 = 409 := at_small 80 409 (by decide +kernel)

private theorem ranked_419 : prime 81 = 419 := at_small 81 419 (by decide +kernel)

private theorem ranked_421 : prime 82 = 421 := at_small 82 421 (by decide +kernel)

private theorem ranked_433 : prime 84 = 433 := at_small 84 433 (by decide +kernel)

private theorem ranked_487 : prime 93 = 487 := at_small 93 487 (by decide +kernel)

private theorem ranked_569 : prime 104 = 569 := at_small 104 569 (by decide +kernel)

private theorem ranked_593 : prime 108 = 593 := at_small 108 593 (by decide +kernel)

private theorem ranked_613 : prime 112 = 613 := at_small 112 613 (by decide +kernel)

private theorem ranked_619 : prime 114 = 619 := at_small 114 619 (by decide +kernel)

private theorem ranked_631 : prime 115 = 631 := at_small 115 631 (by decide +kernel)

private theorem ranked_643 : prime 117 = 643 := at_small 117 643 (by decide +kernel)

private theorem ranked_659 : prime 120 = 659 := at_small 120 659 (by decide +kernel)

private theorem ranked_701 : prime 126 = 701 := at_small 126 701 (by decide +kernel)

private theorem ranked_743 : prime 132 = 743 := at_small 132 743 (by decide +kernel)

private theorem ranked_827 : prime 144 = 827 := at_small 144 827 (by decide +kernel)

private theorem ranked_881 : prime 152 = 881 := at_small 152 881 (by decide +kernel)

private theorem ranked_911 : prime 156 = 911 := at_small 156 911 (by decide +kernel)

private theorem ranked_977 : prime 165 = 977 := at_small 165 977 (by decide +kernel)

private theorem ranked_1019 : prime 171 = 1019 := at_small 171 1019 (by decide +kernel)

private theorem ranked_1091 : prime 182 = 1091 := at_small 182 1091 (by decide +kernel)

private theorem ranked_1151 : prime 190 = 1151 := at_small 190 1151 (by decide +kernel)

private theorem ranked_1283 : prime 208 = 1283 := at_small 208 1283 (by decide +kernel)

private theorem ranked_1289 : prime 209 = 1289 := at_small 209 1289 (by decide +kernel)

private theorem ranked_1367 : prime 219 = 1367 := at_small 219 1367 (by decide +kernel)

private theorem ranked_1453 : prime 231 = 1453 := at_small 231 1453 (by decide +kernel)

private theorem ranked_1493 : prime 238 = 1493 := at_small 238 1493 (by decide +kernel)

private theorem ranked_1579 : prime 249 = 1579 := at_small 249 1579 (by decide +kernel)

private theorem ranked_1613 : prime 255 = 1613 := at_small 255 1613 (by decide +kernel)

private theorem ranked_1627 : prime 258 = 1627 := at_small 258 1627 (by decide +kernel)

private theorem ranked_1657 : prime 260 = 1657 := at_small 260 1657 (by decide +kernel)

private theorem ranked_1753 : prime 273 = 1753 := at_small 273 1753 (by decide +kernel)

private theorem ranked_1783 : prime 276 = 1783 := at_small 276 1783 (by decide +kernel)

private theorem ranked_1811 : prime 280 = 1811 := at_small 280 1811 (by decide +kernel)

private theorem ranked_2011 : prime 305 = 2011 := at_small 305 2011 (by decide +kernel)

private theorem ranked_2087 : prime 315 = 2087 := at_small 315 2087 (by decide +kernel)

private theorem ranked_2137 : prime 322 = 2137 := at_small 322 2137 (by decide +kernel)

private theorem ranked_2347 : prime 348 = 2347 := at_small 348 2347 (by decide +kernel)

private theorem ranked_2383 : prime 354 = 2383 := at_small 354 2383 (by decide +kernel)

private theorem ranked_2447 : prime 363 = 2447 := at_small 363 2447 (by decide +kernel)

private theorem ranked_2767 : prime 403 = 2767 := at_small 403 2767 (by decide +kernel)

private theorem ranked_2887 : prime 418 = 2887 := at_small 418 2887 (by decide +kernel)

private theorem ranked_3181 : prime 450 = 3181 := at_small 450 3181 (by decide +kernel)

private theorem ranked_3571 : prime 500 = 3571 := at_small 500 3571 (by decide +kernel)

private theorem ranked_3697 : prime 516 = 3697 := at_small 516 3697 (by decide +kernel)

private theorem ranked_4003 : prime 552 = 4003 := at_small 552 4003 (by decide +kernel)

private theorem ranked_4073 : prime 561 = 4073 := at_small 561 4073 (by decide +kernel)

private theorem ranked_4201 : prime 575 = 4201 := at_small 575 4201 (by decide +kernel)

private theorem ranked_4337 : prime 592 = 4337 := at_small 592 4337 (by decide +kernel)

private theorem ranked_4657 : prime 630 = 4657 := at_small 630 4657 (by decide +kernel)

private theorem ranked_5101 : prime 682 = 5101 := at_small 682 5101 (by decide +kernel)

private theorem ranked_5171 : prime 689 = 5171 := at_small 689 5171 (by decide +kernel)

private theorem ranked_5693 : prime 750 = 5693 := at_small 750 5693 (by decide +kernel)

private theorem ranked_5939 : prime 780 = 5939 := at_small 780 5939 (by decide +kernel)

private theorem ranked_5981 : prime 782 = 5981 := at_small 782 5981 (by decide +kernel)

private theorem ranked_5987 : prime 783 = 5987 := at_small 783 5987 (by decide +kernel)

private theorem ranked_6359 : prime 828 = 6359 := at_small 828 6359 (by decide +kernel)

private theorem ranked_6427 : prime 836 = 6427 := at_small 836 6427 (by decide +kernel)

private theorem ranked_6473 : prime 840 = 6473 := at_small 840 6473 (by decide +kernel)

private theorem ranked_6619 : prime 855 = 6619 := at_small 855 6619 (by decide +kernel)

private theorem ranked_6701 : prime 864 = 6701 := at_small 864 6701 (by decide +kernel)

private theorem ranked_6857 : prime 882 = 6857 := at_small 882 6857 (by decide +kernel)

private theorem ranked_7019 : prime 903 = 7019 := at_small 903 7019 (by decide +kernel)

private theorem ranked_7229 : prime 924 = 7229 := at_small 924 7229 (by decide +kernel)

private theorem ranked_7829 : prime 990 = 7829 := at_small 990 7829 (by decide +kernel)

private theorem ranked_7937 : prime 1003 = 7937 := at_small 1003 7937 (by decide +kernel)

private theorem ranked_8521 : prime 1062 = 8521 := at_small 1062 8521 (by decide +kernel)

private theorem ranked_8971 : prime 1116 = 8971 := at_small 1116 8971 (by decide +kernel)

private theorem ranked_9871 : prime 1218 = 9871 := at_small 1218 9871 (by decide +kernel)

private theorem ranked_10627 : prime 1296 = 10627 := at_small 1296 10627 (by decide +kernel)

private theorem ranked_11149 : prime 1350 = 11149 := at_small 1350 11149 (by decide +kernel)

private theorem ranked_11657 : prime 1400 = 11657 := at_small 1400 11657 (by decide +kernel)

private theorem ranked_11717 : prime 1406 = 11717 := at_small 1406 11717 (by decide +kernel)

private theorem ranked_13499 : prime 1600 = 13499 := at_small 1600 13499 (by decide +kernel)

private theorem ranked_15607 : prime 1820 = 15607 := at_small 1820 15607 (by decide +kernel)

private theorem ranked_17669 : prime 2030 = 17669 := at_small 2030 17669 (by decide +kernel)

private theorem ranked_17783 : prime 2040 = 17783 := at_small 2040 17783 (by decide +kernel)

private theorem ranked_18133 : prime 2079 = 18133 := at_small 2079 18133 (by decide +kernel)

private theorem ranked_19661 : prime 2226 = 19661 := at_small 2226 19661 (by decide +kernel)

private theorem ranked_19949 : prime 2255 = 19949 := at_small 2255 19949 (by decide +kernel)

private theorem ranked_20747 : prime 2336 = 20747 := at_small 2336 20747 (by decide +kernel)

private theorem ranked_22901 : prime 2556 = 22901 := at_small 2556 22901 (by decide +kernel)

private theorem ranked_23567 : prime 2622 = 23567 := at_small 2622 23567 (by decide +kernel)

private theorem ranked_29173 : prime 3171 = 29173 := at_small 3171 29173 (by decide +kernel)

private theorem ranked_30047 : prime 3249 = 30047 := at_small 3249 30047 (by decide +kernel)

private theorem ranked_30469 : prime 3290 = 30469 := at_small 3290 30469 (by decide +kernel)

private theorem ranked_33377 : prime 3575 = 33377 := at_small 3575 33377 (by decide +kernel)

private theorem ranked_37397 : prime 3960 = 37397 := at_small 3960 37397 (by decide +kernel)

private theorem ranked_39113 : prime 4118 = 39113 := at_small 4118 39113 (by decide +kernel)

private theorem ranked_41621 : prime 4354 = 41621 := at_small 4354 41621 (by decide +kernel)

private theorem ranked_41849 : prime 4374 = 41849 := at_small 4374 41849 (by decide +kernel)

private theorem ranked_45887 : prime 4753 = 45887 := at_small 4753 45887 (by decide +kernel)

private theorem ranked_48611 : prime 5000 = 48611 := at_small 5000 48611 (by decide +kernel)

private theorem ranked_49927 : prime 5126 = 49927 := at_small 5126 49927 (by decide +kernel)

private theorem ranked_52391 : prime 5355 = 52391 := at_small 5355 52391 (by decide +kernel)

private theorem ranked_59183 : prime 5984 = 59183 := at_small 5984 59183 (by decide +kernel)

private theorem ranked_69493 : prime 6900 = 69493 := at_small 6900 69493 (by decide +kernel)

private theorem ranked_74611 : prime 7360 = 74611 := at_small 7360 74611 (by decide +kernel)

private theorem ranked_75611 : prime 7448 = 75611 := at_small 7448 75611 (by decide +kernel)

private theorem ranked_76243 : prime 7503 = 76243 := at_small 7503 76243 (by decide +kernel)

private theorem ranked_85601 : prime 8330 = 85601 := at_small 8330 85601 (by decide +kernel)

private theorem ranked_86837 : prime 8436 = 86837 := at_small 8436 86837 (by decide +kernel)

private theorem ranked_92243 : prime 8910 = 92243 := at_small 8910 92243 (by decide +kernel)

private theorem ranked_94613 : prime 9126 = 94613 := at_small 9126 94613 (by decide +kernel)

private theorem ranked_118927 : prime 11211 = 118927 := at_small 11211 118927 (by decide +kernel)

private theorem ranked_125683 : prime 11792 = 125683 := at_small 11792 125683 (by decide +kernel)

private theorem ranked_126011 : prime 11820 = 126011 := at_small 11820 126011 (by decide +kernel)

private theorem ranked_137699 : prime 12816 = 137699 := at_small 12816 137699 (by decide +kernel)

private theorem ranked_144271 : prime 13363 = 144271 := at_small 13363 144271 (by decide +kernel)

private theorem ranked_151153 : prime 13944 = 151153 := at_small 13944 151153 (by decide +kernel)

private theorem ranked_168071 : prime 15344 = 168071 := at_small 15344 168071 (by decide +kernel)

private theorem ranked_175937 : prime 15984 = 175937 := at_small 15984 175937 (by decide +kernel)

private def d219187 (j : ℕ) : ℕ :=
  (0x1200001e702000003f203800008d806000014400a00002d501000006140180000df802000022b0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c219187 := Machine.checkedFixedChild ShortPi.inclusive d219187 219187

private theorem h219187_0 : allOK c219187 86 0 = true := by decide +kernel

private theorem ranked_219187 : prime 19544 = 219187 :=
  rank_from_short_cells d219187 86 219187 19544 (CommonPrimeTest.certify 219187 (by decide +kernel)) (by decide +kernel)
    h219187_0 (by decide +kernel)

private def d260747 (j : ℕ) : ℕ :=
  (0xa0000105012000023d02000004a20380000a6c06000018080a000035e010000074801800010ac0200002938000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c260747 := Machine.checkedFixedChild ShortPi.inclusive d260747 260747

private theorem h260747_0 : allOK c260747 92 0 = true := by decide +kernel

private theorem ranked_260747 : prime 22893 = 260747 :=
  rank_from_short_cells d260747 92 260747 22893 (CommonPrimeTest.certify 260747 (by decide +kernel)) (by decide +kernel)
    h260747_0 (by decide +kernel)

private def d266177 (j : ℕ) : ℕ :=
  (0xa000010a012000024702000004bc0380000aac06000018880a000036f010000076c01800011000200002a10000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c266177 := Machine.checkedFixedChild ShortPi.inclusive d266177 266177

private theorem h266177_0 : allOK c266177 92 0 = true := by decide +kernel

private theorem ranked_266177 : prime 23329 = 266177 :=
  rank_from_short_cells d266177 92 266177 23329 (CommonPrimeTest.certify 266177 (by decide +kernel)) (by decide +kernel)
    h266177_0 (by decide +kernel)

private def d267569 (j : ℕ) : ℕ :=
  (0xa000010a812000024802000004c40380000ab806000018a80a0000375010000077401800011140200002a58000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c267569 := Machine.checkedFixedChild ShortPi.inclusive d267569 267569

private theorem h267569_0 : allOK c267569 92 0 = true := by decide +kernel

private theorem ranked_267569 : prime 23445 = 267569 :=
  rank_from_short_cells d267569 92 267569 23445 (CommonPrimeTest.certify 267569 (by decide +kernel)) (by decide +kernel)
    h267569_0 (by decide +kernel)

private def d304009 (j : ℕ) : ℕ :=
  (0xa000012b812000029202000005600380000c240600001c080a00003f1010000087601800013640200003040000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c304009 := Machine.checkedFixedChild ShortPi.inclusive d304009 304009

private theorem h304009_0 : allOK c304009 96 0 = true := by decide +kernel

private theorem ranked_304009 : prime 26322 = 304009 :=
  rank_from_short_cells d304009 96 304009 26322 (CommonPrimeTest.certify 304009 (by decide +kernel)) (by decide +kernel)
    h304009_0 (by decide +kernel)

private def d412589 (j : ℕ) : ℕ :=
  (0x3000005aa0580000bb40a000018f0120000375020000074a038000107c06000026000a000055b0100000b8e0180001a7802000041a0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c412589 := Machine.checkedFixedChild ShortPi.inclusive d412589 412589

private theorem h412589_0 : allOK c412589 111 0 = true := by decide +kernel

private theorem ranked_412589 : prime 34816 = 412589 :=
  rank_from_short_cells d412589 111 412589 34816 (CommonPrimeTest.certify 412589 (by decide +kernel)) (by decide +kernel)
    h412589_0 (by decide +kernel)

private def d620777 (j : ℕ) : ℕ :=
  (0x780000da80e00001cf81a00003d2030000084e05800011500a000025181200005310200000aea03800018cc06000039980a0000815010000117601800027f802000062e8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c620777 := Machine.checkedFixedChild ShortPi.inclusive d620777 620777

private theorem h620777_0 : allOK c620777 133 0 = true := by decide +kernel

private theorem ranked_620777 : prime 50674 = 620777 :=
  rank_from_short_cells d620777 133 620777 50674 (CommonPrimeTest.certify 620777 (by decide +kernel)) (by decide +kernel)
    h620777_0 (by decide +kernel)

private def d645083 (j : ℕ) : ℕ :=
  (0x780000e240e00001e301a00003f603000008a405800011f80a000026981200005630200000b5803800019d80600003be00a000086a010000122c018000298802000066c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c645083 := Machine.checkedFixedChild ShortPi.inclusive d645083 645083

private theorem h645083_0 : allOK c645083 134 0 = true := by decide +kernel

private theorem ranked_645083 : prime 52456 = 645083 :=
  rank_from_short_cells d645083 134 645083 52456 (CommonPrimeTest.certify 645083 (by decide +kernel)) (by decide +kernel)
    h645083_0 (by decide +kernel)

private def d666529 (j : ℕ) : ℕ :=
  (0x780000e7c0e00001f001a000041603000008ea058000128c0a000027e81200005910200000bb80380001ab40600003de00a00008b401000012c80180002aec0200006a38000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c666529 := Machine.checkedFixedChild ShortPi.inclusive d666529 666529

private theorem h666529_0 : allOK c666529 136 0 = true := by decide +kernel

private theorem ranked_666529 : prime 54060 = 666529 :=
  rank_from_short_cells d666529 136 666529 54060 (CommonPrimeTest.certify 666529 (by decide +kernel)) (by decide +kernel)
    h666529_0 (by decide +kernel)

private def d731447 (j : ℕ) : ℕ :=
  (0x780000fc00e000021d81a000047b03000009c6058000145c0a00002bb812000061b0200000cde0380001d5406000044080a000098e010000149e0180002f140200007498000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c731447 := Machine.checkedFixedChild ShortPi.inclusive d731447 731447

private theorem h731447_0 : allOK c731447 142 0 = true := by decide +kernel

private theorem ranked_731447 : prime 58890 = 731447 :=
  rank_from_short_cells d731447 142 731447 58890 (CommonPrimeTest.certify 731447 (by decide +kernel)) (by decide +kernel)
    h731447_0 (by decide +kernel)

private def d773501 (j : ℕ) : ℕ :=
  (0x4000007ae07800010980e000023b81a00004bc0300000a5005800015840a00002e281200006760200000da00380001f0806000047f80a0000a1c01000015ce01800031e00200007b40000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c773501 := Machine.checkedFixedChild ShortPi.inclusive d773501 773501

private theorem h773501_0 : allOK c773501 146 0 = true := by decide +kernel

private theorem ranked_773501 : prime 61992 = 773501 :=
  rank_from_short_cells d773501 146 773501 61992 (CommonPrimeTest.certify 773501 (by decide +kernel)) (by decide +kernel)
    h773501_0 (by decide +kernel)

private def d817757 (j : ℕ) : ℕ :=
  (0x40000080e07800011840e000025d01a00005000300000ae605800016b00a000030c81200006d40200000e6803800020e80600004c180a0000aae010000171201800034b80200008258000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c817757 := Machine.checkedFixedChild ShortPi.inclusive d817757 817757

private theorem h817757_0 : allOK c817757 149 0 = true := by decide +kernel

private theorem ranked_817757 : prime 65250 = 817757 :=
  rank_from_short_cells d817757 149 817757 65250 (CommonPrimeTest.certify 817757 (by decide +kernel)) (by decide +kernel)
    h817757_0 (by decide +kernel)

private def d892667 (j : ℕ) : ℕ :=
  (0x4000008ba07800013080e000029101a000056d0300000bda05800018c40a000035601200007740200000fb803800023f006000053080a0000bb1010000193801800039a80200008e50000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c892667 := Machine.checkedFixedChild ShortPi.inclusive d892667 892667

private theorem h892667_0 : allOK c892667 155 0 = true := by decide +kernel

private theorem ranked_892667 : prime 70752 = 892667 :=
  rank_from_short_cells d892667 155 892667 70752 (CommonPrimeTest.certify 892667 (by decide +kernel)) (by decide +kernel)
    h892667_0 (by decide +kernel)

private def d1127177 (j : ℕ) : ℕ :=
  (0x12000028c82200005350400000ada07800017cc0e000033581a00006cd0300000f000580001f4c0a0000436812000097602000013ec0380002d6c06000069680e0000ecc0180001fe802800048c4020000b3c0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c1127177 := Machine.checkedFixedChild ShortPi.inclusive d1127177 1127177

private theorem h1127177_0 : allOK c1127177 173 0 = true := by decide +kernel

private theorem ranked_1127177 : prime 87672 = 1127177 :=
  rank_from_short_cells d1127177 173 1127177 87672 (CommonPrimeTest.certify 1127177 (by decide +kernel)) (by decide +kernel)
    h1127177_0 (by decide +kernel)

private def d1340627 (j : ℕ) : ℕ :=
  (0x500000b48098000170c12000030002200006230400000cd00780001c180e00003d181a000081903000011d405800025340a00005060120000b4302000017cc038000362c0800007d680e000119d01800025f402800056ac020000d5b0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c1340627 := Machine.checkedFixedChild ShortPi.inclusive d1340627 1340627

private theorem h1340627_0 : allOK c1340627 186 0 = true := by decide +kernel

private theorem ranked_1340627 : prime 102899 = 1340627 :=
  rank_from_short_cells d1340627 186 1340627 102899 (CommonPrimeTest.certify 1340627 (by decide +kernel)) (by decide +kernel)
    h1340627_0 (by decide +kernel)

private def d1347527 (j : ℕ) : ℕ :=
  (0x2a00005780500000b54098000172c120000303022000062b0400000ce40780001c400e00003d701a000082603000011f2058000255c0a000050c8120000b5202000017e8038000367c0800007e380e00011b80180002626028000571c020000d6c0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c1347527 := Machine.checkedFixedChild ShortPi.inclusive d1347527 1347527

private theorem h1347527_0 : allOK c1347527 186 0 = true := by decide +kernel

private theorem ranked_1347527 : prime 103385 = 1347527 :=
  rank_from_short_cells d1347527 186 1347527 103385 (CommonPrimeTest.certify 1347527 (by decide +kernel)) (by decide +kernel)
    h1347527_0 (by decide +kernel)

private def d1483637 (j : ℕ) : ℕ :=
  (0x2a00005ff0500000c60098000194c12000034882200006bc0400000e260780001f100e000043681a00008f803000013b6058000293c0a00005908120000c7f0200001a540480003c1c0800008b000e00013850240002a120280005fe0020000ec78000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c1483637 := Machine.checkedFixedChild ShortPi.inclusive d1483637 1483637

private theorem h1483637_0 : allOK c1483637 194 0 = true := by decide +kernel

private theorem ranked_1483637 : prime 113012 = 1483637 :=
  rank_from_short_cells d1483637 194 1483637 113012 (CommonPrimeTest.certify 1483637 (by decide +kernel)) (by decide +kernel)
    h1483637_0 (by decide +kernel)

private def d1683497 (j : ℕ) : ℕ :=
  (0x16000030502a00006b90500000df40980001c881200003b782200007a00400000ff807800023280e00004c601a0000a2a03000016760580002eec0a00006530160000e2e0280001df004800044380b00009e001400016290240002fbc0280006ce80200010c58000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c1683497 := Machine.checkedFixedChild ShortPi.inclusive d1683497 1683497

private theorem h1683497_0 : allOK c1683497 206 0 = true := by decide +kernel

private theorem ranked_1683497 : prime 126990 = 1683497 :=
  rank_from_short_cells d1683497 206 1683497 126990 (CommonPrimeTest.certify 1683497 (by decide +kernel)) (by decide +kernel)
    h1683497_0 (by decide +kernel)

private def d1849319 (j : ℕ) : ℕ :=
  (0x16000034702a00007540500000f320980001f14120000411022000085f040000117e07800026ac0e000054081a0000b3603000018a605800033880c00006f38160000f9b02800020f40480004b240b0000add0140001865024000347a028000778c02000126d8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c1849319 := Machine.checkedFixedChild ShortPi.inclusive d1849319 1849319

private theorem h1849319_0 : allOK c1849319 212 0 = true := by decide +kernel

private theorem ranked_1849319 : prime 138499 = 1849319 :=
  rank_from_short_cells d1849319 212 1849319 138499 (CommonPrimeTest.certify 1849319 (by decide +kernel)) (by decide +kernel)
    h1849319_0 (by decide +kernel)

private def d2129627 (j : ℕ) : ℕ :=
  (0xb80001d0c1600003bb82a0000858050000116009800023981200004a80220000997040000142c0780002c900e000060d81e0000ceb0380001c700680003b740c00008060160001206034000260406000056a40b0000c850140001c140240003c7202800089b40200015370000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c2129627 := Machine.checkedFixedChild ShortPi.inclusive d2129627 2129627

private theorem h2129627_0 : allOK c2129627 227 0 = true := by decide +kernel

private theorem ranked_2129627 : prime 157857 = 2129627 :=
  rank_from_short_cells d2129627 227 2129627 157857 (CommonPrimeTest.certify 2129627 (by decide +kernel)) (by decide +kernel)
    h2129627_0 (by decide +kernel)

private def d2369819 (j : ℕ) : ℕ :=
  (0x600000f4a0b80001ff416000041e02a000093b050000134809800027a012000052f0220000aaa040000167a088000318c1000006bc01e0000e600380001fae06800042500c00008f401c00014120340002a5e060000608c0b0000df30140001f43024000434a02800099400200017998000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c2369819 := Machine.checkedFixedChild ShortPi.inclusive d2369819 2369819

private theorem h2369819_0 : allOK c2369819 237 0 = true := by decide +kernel

private theorem ranked_2369819 : prime 174240 = 2369819 :=
  rank_from_short_cells d2369819 237 2369819 174240 (CommonPrimeTest.certify 2369819 (by decide +kernel)) (by decide +kernel)
    h2369819_0 (by decide +kernel)

private def d2650829 (j : ℕ) : ℕ :=
  (0x32000085506000010e60b8000236816000049082a0000a4e050000158a0980002c241200005c90260000bed0480001922088000378010000078981e000101c044000237e0800004a540f0000a0701c00016810340002f820600006c080f0000f9b81c00022ff0240004b3c028000ab58020001a640000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c2650829 := Machine.checkedFixedChild ShortPi.inclusive d2650829 2650829

private theorem h2650829_0 : allOK c2650829 253 0 = true := by decide +kernel

private theorem ranked_2650829 : prime 193315 = 2650829 :=
  rank_from_short_cells d2650829 253 2650829 193315 (CommonPrimeTest.certify 2650829 (by decide +kernel)) (by decide +kernel)
    h2650829_0 (by decide +kernel)

private def d2675039 (j : ℕ) : ℕ :=
  (0x32000086606000011140b800023b816000049c82a0000a6605000015b80980002c901200005d78260000c0a048000195808800037f010000079b81e000104504400023d60800004b100f0000a1e01c00016b50340002fec0600006d1c0f0000fc081c000234e0240004bee028000ace8020001aa28000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c2675039 := Machine.checkedFixedChild ShortPi.inclusive d2675039 2675039

private theorem h2675039_0 : allOK c2675039 253 0 = true := by decide +kernel

private theorem ranked_2675039 : prime 194938 = 2675039 :=
  rank_from_short_cells d2675039 253 2675039 194938 (CommonPrimeTest.certify 2675039 (by decide +kernel)) (by decide +kernel)
    h2675039_0 (by decide +kernel)

private def d3379289 (j : ℕ) : ℕ :=
  (0xd800026981a00004e30320000a7906000015460b80002c941800005c682e0000d0d0580001b480a800038341400007600260000f3604800020160a000046f01300009a582400014a60440002d660800005f080f0000cd581c0001cc10440003cae0800008a200f00013eb01c0002ca40240005ff2028000da600200021a40000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c3379289 := Machine.checkedFixedChild ShortPi.inclusive d3379289 3379289

private theorem h3379289_0 : allOK c3379289 277 0 = true := by decide +kernel

private theorem ranked_3379289 : prime 242164 = 3379289 :=
  rank_from_short_cells d3379289 277 3379289 242164 (CommonPrimeTest.certify 3379289 (by decide +kernel)) (by decide +kernel)
    h3379289_0 (by decide +kernel)

private def d3810269 (j : ℕ) : ℕ :=
  (0x7000014d00d80002b081a00005738360000bb506800017dc0c8000321418000067d82e0000eb90580001ed20c00003f6c17000085302c000112f05400024380a0000503c130000ae7024000174604400033540800006b6c130000e7d8240002078044000447a0800009bc414000167c01c000324f0240006c2c028000f63c0200025ee8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c3810269 := Machine.checkedFixedChild ShortPi.inclusive d3810269 3810269

private theorem h3810269_0 : allOK c3810269 292 0 = true := by decide +kernel

private theorem ranked_3810269 : prime 270664 = 3810269 :=
  rank_from_short_cells d3810269 292 3810269 270664 (CommonPrimeTest.certify 3810269 (by decide +kernel)) (by decide +kernel)
    h3810269_0 (by decide +kernel)

private def d3944231 (j : ℕ) : ℕ :=
  (0x7000015660e80002c701c00005a40360000c1406800018ac0c800033c01800006b482e0000f3d0640001fe00c000041a017000089e02c00011c6054000257a0a00005304130000b49824000181d044000352a0800006f24130000f02824000219e04400046ee0a8000a14814000174401c00034180240006ffc028000fee80200027448000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c3944231 := Machine.checkedFixedChild ShortPi.inclusive d3944231 3944231

private theorem h3944231_0 : allOK c3944231 294 0 = true := by decide +kernel

private theorem ranked_3944231 : prime 279532 = 3944231 :=
  rank_from_short_cells d3944231 294 3944231 279532 (CommonPrimeTest.certify 3944231 (by decide +kernel)) (by decide +kernel)
    h3944231_0 (by decide +kernel)

private def d3973691 (j : ℕ) : ℕ :=
  (0x70000158c0e80002cc41c00005ac8360000c2d06800018d60c800034281800006c402e0000f5906400020140c000042201700008ad82c00011ee05400025c20a000053a8130000b608240001850044000358a0800007010130000f2102400021e104400047760a8000a28814000177181c000347c02400070d602800100b802000278e0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c3973691 := Machine.checkedFixedChild ShortPi.inclusive d3973691 3973691

private theorem h3973691_0 : allOK c3973691 296 0 = true := by decide +kernel

private theorem ranked_3973691 : prime 281448 = 3973691 :=
  rank_from_short_cells d3973691 296 3973691 281448 (CommonPrimeTest.certify 3973691 (by decide +kernel)) (by decide +kernel)
    h3973691_0 (by decide +kernel)

private def d4537571 (j : ℕ) : ℕ :=
  (0x2000005bd83e0000bbe07800018640e800032a81c00006700360000dd80680001c420c80003b841b00007b7834000118306400024ac0c00004b9c1700009ed82c00014800540002b380a00005fa4130000d0602c0001bd70540003d480a0000804813000114c02e00026c005800051ae0a8000b9b4140001ac981c0003beb02400080c80280012518020002d2a0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c4537571 := Machine.checkedFixedChild ShortPi.inclusive d4537571 4537571

private theorem h4537571_0 : allOK c4537571 315 0 = true := by decide +kernel

private theorem ranked_4537571 : prime 318360 = 4537571 :=
  rank_from_short_cells d4537571 315 4537571 318360 (CommonPrimeTest.certify 4537571 (by decide +kernel)) (by decide +kernel)
    h4537571_0 (by decide +kernel)

private def d6015017 (j : ℕ) : ℕ :=
  (0x460000dc20880001bd610800039a42300007748440000f4e0840001fdc10000042781f000087703c000124807400025500e00004e981b0000a37034000173c06400030bc0e000064741b0000d370340001b49064000398e0c00007f781c000115a036000250a068000519a0c8000aa981e00016ff83a00033820700006c820d8000f67814000238201c0004f6a024000aa9e028001847c020003bdc8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c6015017 := Machine.checkedFixedChild ShortPi.inclusive d6015017 6015017

private theorem h6015017_0 : allOK c6015017 358 0 = true := by decide +kernel

private theorem ranked_6015017 : prime 413832 = 6015017 :=
  rank_from_short_cells d6015017 358 6015017 413832 (CommonPrimeTest.certify 6015017 (by decide +kernel)) (by decide +kernel)
    h6015017_0 (by decide +kernel)

private def d6428957 (j : ℕ) : ℕ :=
  (0x2400006f70460000e9f0940001d941200003d402300007ee844000105008400021ee10000047101f000090e83c000137d07400027d80e000053fc1b0000aed03c00018e1074000342c0e00006b8c1b0000e200340001d320640003d9a0c000088541c000128e83600027a208000057400f8000b6781e000189a83a000371107000074040d8001076c1400025f381c00054de024000b6640280019f38020003ffa8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c6428957 := Machine.checkedFixedChild ShortPi.inclusive d6428957 6428957

private theorem h6428957_0 : allOK c6428957 365 0 = true := by decide +kernel

private theorem ranked_6428957 : prime 440249 = 6428957 :=
  rank_from_short_cells d6428957 365 6428957 440249 (CommonPrimeTest.certify 6428957 (by decide +kernel)) (by decide +kernel)
    h6428957_0 (by decide +kernel)

private def d7648931 (j : ℕ) : ℕ :=
  (0xa40001fa0140000409027000082884c000113209400022e21200004844230000960044000134b084000283610000054281f0000ab883c000172e0740002f6c10000064301f0000d0c83c0001da40740003e1e0e000080402000010db03e00022d507800049780e8000a2a42200016240420002f4b080000680e0f8000d96c1e0001d4f048000419808c0008a200d8001399c140002d2301c00064f2024000d8f4028001ede0020004c1e8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c7648931 := Machine.checkedFixedChild ShortPi.inclusive d7648931 7648931

private theorem h7648931_0 : allOK c7648931 397 0 = true := by decide +kernel

private theorem ranked_7648931 : prime 517671 = 7648931 :=
  rank_from_short_cells d7648931 397 7648931 517671 (CommonPrimeTest.certify 7648931 (by decide +kernel)) (by decide +kernel)
    h7648931_0 (by decide +kernel)

private def d7752971 (j : ℕ) : ℕ :=
  (0x540000fdc0a4000200a140000416027000084084c000116f094000234e120000493423000097e044000138a08400028c610000055401f0000ae283c000177d084000301610000065881f0000d3803c0001e0a0740003efe10800081fc20000111803e000234d0780004a80118000a4d82200016740420002fee08000069760f8000dc7c1e0001db5048000427d08c0008bf20d80013dc4140002dbf01c0006654024000dbe0028001f49c020004d280000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c7752971 := Machine.checkedFixedChild ShortPi.inclusive d7752971 7752971

private theorem h7752971_0 : allOK c7752971 399 0 = true := by decide +kernel

private theorem ranked_7752971 : prime 524224 = 7752971 :=
  rank_from_short_cells d7752971 399 7752971 524224 (CommonPrimeTest.certify 7752971 (by decide +kernel)) (by decide +kernel)
    h7752971_0 (by decide +kernel)

private def d7806257 (j : ℕ) : ℕ :=
  (0x540000ff60a4000203e14000041b027000084d84c000118b094000238412000049a823000098f84400013ac084000290c10000055e81f0000af403c00017a9084000307210000066401f0000d4c83c0001e3e0740003f7a10800082f420000113803e000238b0780004b08118000a60022000169f04200030450800006a340f8000de101e0001ded04800042f108c0008cee0d80013fec140002e1001c0006708024000dd64028001f818020004dae8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c7806257 := Machine.checkedFixedChild ShortPi.inclusive d7806257 7806257

private theorem h7806257_0 : allOK c7806257 401 0 = true := by decide +kernel

private theorem ranked_7806257 : prime 527555 = 7806257 :=
  rank_from_short_cells d7806257 401 7806257 527555 (CommonPrimeTest.certify 7806257 (by decide +kernel)) (by decide +kernel)
    h7806257_0 (by decide +kernel)

private def d8895839 (j : ℕ) : ℕ :=
  (0x2b000088485400011ff0a4000245c1400004a2c27000096384c00013d1094000283a1200005384230000add84400016620940002ec012000061e0230000c7e8440001afd0840003730100000749c1f0000f28846000228c088000488210800095882000013a984a000289809000055b0118000bdb42200019d1042000371409c000793c130000fd5c2500022228480004c5208c000a0a60d80016ca014000347c81c0007562024000fc480280023e580200058850000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c8895839 := Machine.checkedFixedChild ShortPi.inclusive d8895839 8895839

private theorem h8895839_0 : allOK c8895839 424 0 = true := by decide +kernel

private theorem ranked_8895839 : prime 595960 = 8895839 :=
  rank_from_short_cells d8895839 424 8895839 595960 (CommonPrimeTest.certify 8895839 (by decide +kernel)) (by decide +kernel)
    h8895839_0 (by decide +kernel)

private def d8929631 (j : ℕ) : ℕ :=
  (0x2b000088d054000120e0a4000247c1400004a7027000096c84c00013e4094000286012000053e4230000ae884400016790940002ef01200006248230000c8a0440001b16084000376a10000075081f0000f3904600022ad08800048c810800096282000013bb84a00028bb0900005602118000be5c2200019e7042000374909c00079b2130000fe582500022430480004c9c08c000a1460d80016dfc1400034b101c00075d9024000fd3c02800240880200058dc0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c8929631 := Machine.checkedFixedChild ShortPi.inclusive d8929631 8929631

private theorem h8929631_0 : allOK c8929631 424 0 = true := by decide +kernel

private theorem ranked_8929631 : prime 598094 = 8929631 :=
  rank_from_short_cells d8929631 424 8929631 598094 (CommonPrimeTest.certify 8929631 (by decide +kernel)) (by decide +kernel)
    h8929631_0 (by decide +kernel)

private def d10416347 (j : ℕ) : ℕ :=
  (0x1600004ab42b00009d385400014d10a40002a181400005638270000aec05400017220a40002efc14000061a4270000cb284c0001a3109400036a41200007270230000e9984e0001fa209800040c612800088b42400011d2052000288e0a0000552c138000af9826000171604a0002fb2090000649c118000de94290001e4b05000040a409c0008e3613000128ec250002803058000596e08c000bc280d8001aae4140003d7181c00089700240012756028002a07c0200067a98000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c10416347 := Machine.checkedFixedChild ShortPi.inclusive d10416347 10416347

private theorem h10416347_0 : allOK c10416347 451 0 = true := by decide +kernel

private theorem ranked_10416347 : prime 690410 = 10416347 :=
  rank_from_short_cells d10416347 451 10416347 690410 (CommonPrimeTest.certify 10416347 (by decide +kernel)) (by decide +kernel)
    h10416347_0 (by decide +kernel)

private def d13806887 (j : ℕ) : ℕ :=
  (0xd40002d001a00005aac330000b9f06400017a40c40002fba180000612c2f0000cd585c0001b3a0b4000372e160000714c2b0000e5f85e0001e780b80003de616800080e02c00010d205600022b50c0000489217800098342e000136e85a0002a1b0b00005634158000b6282a00017b9060000360c0bc0007168170000e9cc2d0001ebe8580003f810ac00085fa150001285031000284786000055e60bc000bcdc1700018a702d0003516858000769808c000f96a0d800235a014000516a81c000b61902400187700280037b340200089640000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c13806887 := Machine.checkedFixedChild ShortPi.inclusive d13806887 13806887

private theorem h13806887_0 : allOK c13806887 512 0 = true := by decide +kernel
private theorem h13806887_1 : allOK c13806887 1 512 = true := by decide +kernel

private theorem ranked_13806887 : prime 898363 = 13806887 :=
  rank_from_short_cells d13806887 513 13806887 898363 (CommonPrimeTest.certify 13806887 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 1 0 h13806887_0 h13806887_1) (by decide +kernel)

private def d14310557 (j : ℕ) : ℕ :=
  (0xd40002e801a00005dc4330000bfe86400018680c4000314e18000064902f0000d4c05c0001c390c800039361880007540300000ee385e0001f8d0b8000403016800085b82c000116e06200023f80c00004b3c1780009dd02e000142a85a0002baa0b00005964158000bce82a000189c060000380f0bc00075a2170000f2702d0001fe585800041de0ac0008ae6150001332c3100029c4860000590d0bc000c3d417000198d83600037088580007aea08c00102880d80024a5414000546181c000bcc502400195aa0280039bac020008e660000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c14310557 := Machine.checkedFixedChild ShortPi.inclusive d14310557 14310557

private theorem h14310557_0 : allOK c14310557 512 0 = true := by decide +kernel
private theorem h14310557_1 : allOK c14310557 9 512 = true := by decide +kernel

private theorem ranked_14310557 : prime 928935 = 14310557 :=
  rank_from_short_cells d14310557 521 14310557 928935 (CommonPrimeTest.certify 14310557 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 9 0 h14310557_0 h14310557_1) (by decide +kernel)

private def d17534729 (j : ℕ) : ℕ :=
  (0x1c000066fc370000d2a86c0001ae50e8000380a1c80007118380000e8606e0001d9a0d80003bda1a80007a24340001030072000226d0e000045d01b80008f6036000123506a00026b30d00004eb8198000a3ec3200015630620002c210c00005c78178000c1e03500018c486800035ae0cc0006de4190000e840310001e4886000044fe0bc00090a41700012a3835000273086800050e60cc000aaa2190001792831000334c0720006d520e0000f02a1b8001f56436000436f058000969e08c0013ca40d8002ce3814000676081c000e738024001f1060280046bc402000ae7b8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c17534729 := Machine.checkedFixedChild ShortPi.inclusive d17534729 17534729

private theorem h17534729_0 : allOK c17534729 512 0 = true := by decide +kernel
private theorem h17534729_1 : allOK c17534729 57 512 = true := by decide +kernel

private theorem ranked_17534729 : prime 1123470 = 17534729 :=
  rank_from_short_cells d17534729 569 17534729 1123470 (CommonPrimeTest.certify 17534729 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 57 0 h17534729_0 h17534729_1) (by decide +kernel)

private def d18554747 (j : ℕ) : ℕ :=
  (0x1c00006c64370000dde0760001c630e80003b141c8000776c380000f5386e0001f440d80003f441a800081183a000111a072000246b0e000049f01b800097d836000134786a00028f20d0000534c198000ad883200016a50620002ebe0dc00061e21b0000cd7c350001a4006800038d80cc000746a190000f62831000200f060000490a0dc000992a1b00013bc035000298306800055b50cc000b4b01900018f703a000364e87200073be108000fe3620800212943600047600580009f5908c0014f140d8002f810140006d5e01c000f4ab0240020df0028004ad9402000b8a20000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c18554747 := Machine.checkedFixedChild ShortPi.inclusive d18554747 18554747

private theorem h18554747_0 : allOK c18554747 512 0 = true := by decide +kernel
private theorem h18554747_1 : allOK c18554747 73 512 = true := by decide +kernel

private theorem ranked_18554747 : prime 1184422 = 18554747 :=
  rank_from_short_cells d18554747 585 18554747 1184422 (CommonPrimeTest.certify 18554747 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 73 0 h18554747_0 h18554747_1) (by decide +kernel)

private def d18671537 (j : ℕ) : ℕ :=
  (0xe400035661c00006d0c3c0000df28760001c8f0e80003b6e1c8000781c380000f6986e0001f740d80003fac1a800081f43a000113007200024a40e00004a661b800098cc36000136606a00029320d000053ca198000ae9c3200016c98620002f080dc00062841b0000cec0350001a6b06800039300cc000752c190000f7b4310002044860000497e0dc0009a261b00013dc83500029c586800056400cc000b5d619000192083a00036a20720007476108000ffda20800215e83600047d4858000a05b08c001512c0d8002fcc0140006e0f01c000f6370240021136028004b52002000b9ca0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c18671537 := Machine.checkedFixedChild ShortPi.inclusive d18671537 18671537

private theorem h18671537_0 : allOK c18671537 512 0 = true := by decide +kernel
private theorem h18671537_1 : allOK c18671537 73 512 = true := by decide +kernel

private theorem ranked_18671537 : prime 1191474 = 18671537 :=
  rank_from_short_cells d18671537 585 18671537 1191474 (CommonPrimeTest.certify 18671537 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 73 0 h18671537_0 h18671537_1) (by decide +kernel)

private def d20305541 (j : ℕ) : ℕ :=
  (0x7e0001ca60f800039b21e800075ec3c0000f158760001ee90e800040641c800082103e00010b507a00022110f000044fa1d80008ce83a00012b507200027db0e000050ee1b8000a60436000151606a0002ccc0d00005b321d0000be183900018d007000033430dc0006b541b0000e11c350001cc48680003e4a0cc0007fa81900010e0031000232907000050090dc000a7ee1b00015a20350002d7b8680005de50cc000c6001d8001b5783a0003b778860007eba108001166220800244d8360004e19858000ae6308c0016ea00d80033f781400077ad81c0010bb90240023f740280051ea002000ca0c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c20305541 := Machine.checkedFixedChild ShortPi.inclusive d20305541 20305541

private theorem h20305541_0 : allOK c20305541 512 0 = true := by decide +kernel
private theorem h20305541_1 : allOK c20305541 93 512 = true := by decide +kernel

private theorem ranked_20305541 : prime 1288737 = 20305541 :=
  rank_from_short_cells d20305541 605 20305541 1288737 (CommonPrimeTest.certify 20305541 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 93 0 h20305541_0 h20305541_1) (by decide +kernel)

private def d25860797 (j : ℕ) : ℕ :=
  (0x92000213612000044a22380008a4046000118e88a00023e4110000486c21800094344200012fd88200026f7100000514c1f8000a4743e000152a87a0002b380f000057901d8000b30c4100017c808000032b80fc00067161f0000d3ac3d0001ae7878000393f0ec00074801d0000f300390001fbe070000418d0dc00089401f00011fe03d00024ca8780004fbf0ec000a3501d0001591c390002cf40820006659100000d6a41f8001ba3c480003a1e08e00077f0118000fcc02280022e58440004bd609c000a19713400162c2208002e3dc360006375858000de0908c001d2cc0d8004229c14000986201c00154f1024002dcde02800685200200101558000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c25860797 := Machine.checkedFixedChild ShortPi.inclusive d25860797 25860797

private theorem h25860797_0 : allOK c25860797 512 0 = true := by decide +kernel
private theorem h25860797_1 : allOK c25860797 162 512 = true := by decide +kernel

private theorem ranked_25860797 : prime 1616355 = 25860797 :=
  rank_from_short_cells d25860797 674 25860797 1616355 (CommonPrimeTest.certify 25860797 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 162 0 h25860797_0 h25860797_1) (by decide +kernel)

private def d26347247 (j : ℕ) : ℕ :=
  (0x9200021c712000045e02380008cc84600011dc88a000248711000049b221800096e042000135808200027aa10000052ca1f8000a7843e000158c07a0002c000f00005932210000b66841000183988000033ab0fc00069001f0000d7d03d0001b720780003a4b0ec00076c01d0000f7c439000205687000042cd0fc0008bce1f000125703d000258307800051420ec000a6661d00015fc0390002dd20820006852100000daba1f8001c2b8480003b3b88e0007a32118001019222800238cc440004d4909c000a49d1340016970208002f1c0360006559058000e23208c001db960d80043690140009b4101c0015b5a024002eaa8028006a48c02001062c0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c26347247 := Machine.checkedFixedChild ShortPi.inclusive d26347247 26347247

private theorem h26347247_0 : allOK c26347247 512 0 = true := by decide +kernel
private theorem h26347247_1 : allOK c26347247 168 512 = true := by decide +kernel

private theorem ranked_26347247 : prime 1644797 = 26347247 :=
  rank_from_short_cells d26347247 680 26347247 1644797 (CommonPrimeTest.certify 26347247 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 168 0 h26347247_0 h26347247_1) (by decide +kernel)

private def d27785969 (j : ℕ) : ℕ :=
  (0x4a00010fe0920002381120000496023800093f04600012c588a000266d1100004d7e2180009ecc42000145608200029bf100000571c1f8000b06c4500016b60880002e6910c0005e18210000c06841000198b880000368a0fc0006ed81f0000e3ac3d0001cee0780003d910ec0007d741d0001056041000221c08000046760fc00093a81f000135e03d000279d07800055cb0ec000afb41d0001736042000305c0820006e15128000e6d2248001dbc0480003e8088e00080ed1180010fc6228002580c4f000518809c000adaa1340017d242080031ae8360006adc058000ee9008c001f5820d8004716814000a3b801c0016e4b024003135c028007015c0200114800000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c27785969 := Machine.checkedFixedChild ShortPi.inclusive d27785969 27785969

private theorem h27785969_0 : allOK c27785969 512 0 = true := by decide +kernel
private theorem h27785969_1 : allOK c27785969 181 512 = true := by decide +kernel

private theorem ranked_27785969 : prime 1728980 = 27785969 :=
  rank_from_short_cells d27785969 693 27785969 1728980 (CommonPrimeTest.certify 27785969 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 181 0 h27785969_0 h27785969_1) (by decide +kernel)

private def d28361147 (j : ℕ) : ℕ :=
  (0x4a000114f09200024331200004ad223800096c446000132788a00027231100004f0a218000a1d04200014bf0820002a9211c00058f0230000b4044500017318880002f6510c0006004210000c444410001a1308000037ab0fc00071221f0000e86c3d0001d8c0780003ede0ec00080001d00010af44100022d008000047f50fc00096c81f00013c883d000287087800057910ec000b3622180017b244200031648960007064128000ebb8248001e5a0480003fca08e00083a6118001157422800264a44f000533989c000b14313400185002080032b7c360006d16058000f37808c001ffdc0d800488dc14000a71b81c00175db02400323b00280072698020011a390000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c28361147 := Machine.checkedFixedChild ShortPi.inclusive d28361147 28361147

private theorem h28361147_0 : allOK c28361147 512 0 = true := by decide +kernel
private theorem h28361147_1 : allOK c28361147 188 512 = true := by decide +kernel

private theorem ranked_28361147 : prime 1762512 = 28361147 :=
  rank_from_short_cells d28361147 700 28361147 1762512 (CommonPrimeTest.certify 28361147 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 188 0 h28361147_0 h28361147_1) (by decide +kernel)

private def d30515897 (j : ℕ) : ℕ :=
  (0x13000048be258000925c4a000128809200026b8120000500c238000a18846000148388a00029fc11000054c6218000adb44900016450900002dc611c0005fb4230000c1a04500018ed88800032f510c0006744210000d360410001c130800003bf50fc00079f01f0000fa5c3d0001fd608800043a010c00089ce2100011f784100025890800004d970fc000a2821f0001550c3d0002b8d88a0005e5c110000c14c21800198944200035318960007911128000fdd82480020b144800044b208e0008db51180012ab2280002938c4f00059968b4000bebd134001a29c208003690836000755e85800105ee08c00226ba0d8004e0e414000b3c701c001924502400360c2028007b194020012fa78000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c30515897 := Machine.checkedFixedChild ShortPi.inclusive d30515897 30515897

private theorem h30515897_0 : allOK c30515897 512 0 = true := by decide +kernel
private theorem h30515897_1 : allOK c30515897 213 512 = true := by decide +kernel

private theorem ranked_30515897 : prime 1887840 = 30515897 :=
  rank_from_short_cells d30515897 725 30515897 1887840 (CommonPrimeTest.certify 30515897 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 213 0 h30515897_0 h30515897_1) (by decide +kernel)

private def d30617891 (j : ℕ) : ℕ :=
  (0x13000048f225800092c84a000129689200026d41200005050238000a21046000149208a0002a191100005508218000ae3c4900016598900002dec11c0005ff8230000c23c450001903088000331d10c0006792210000d418410001c2a8800003c280fc0007a581f0000fb483d0001fef08800043d910c0008a48210001207c4100025a78800004dd90fc000a3081f0001562c3d0002bb608a0005ead110000c20021800199ec42000355d896000797d128000febc2480020ccc4800044ee08e0008e321180012bb628000295bc5b00059e48b4000bf5c134001a4042080036bf43600075bf85800106d308c002288c0d8004e52814000b46181c00193a002400363a4028007b8280200130ab0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c30617891 := Machine.checkedFixedChild ShortPi.inclusive d30617891 30617891

private theorem h30617891_0 : allOK c30617891 512 0 = true := by decide +kernel
private theorem h30617891_1 : allOK c30617891 215 512 = true := by decide +kernel

private theorem ranked_30617891 : prime 1893825 = 30617891 :=
  rank_from_short_cells d30617891 727 30617891 1893825 (CommonPrimeTest.certify 30617891 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 215 0 h30617891_0 h30617891_1) (by decide +kernel)

private def d30824681 (j : ℕ) : ℕ :=
  (0x130000496825800093c44a00012b2892000271312000050d8238000a3284600014b588a0002a5f1100005586250000af6049000167e0900002e3a11c000609e230000c39c45000192e088000337510c0006858210000d59c410001c5c0800003c9a0fc0007b241f0000fcf43d0002029888000445910c0008b38210001225c4100025eb0800004e5e0fc000a4281f000158603d0002c0008a0005f56110000c34c2180019cb84200035bf0960007a59128001007e248002104048000456508e0008f2e1180012dc82800029a405b0005a7b8b4000c0a9134001a6d420800371e0360007688858001089d08c0022c440d8004eda814000b59a01c00196570240036982028007c5740200132ba0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c30824681 := Machine.checkedFixedChild ShortPi.inclusive d30824681 30824681

private theorem h30824681_0 : allOK c30824681 512 0 = true := by decide +kernel
private theorem h30824681_1 : allOK c30824681 215 512 = true := by decide +kernel

private theorem ranked_30824681 : prime 1905840 = 30824681 :=
  rank_from_short_cells d30824681 727 30824681 1905840 (CommonPrimeTest.certify 30824681 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 215 0 h30824681_0 h30824681_1) (by decide +kernel)

private def d31998557 (j : ℕ) : ℕ :=
  (0x9a00025851300004c0625800098f84a0001359092000287812000053c0238000a8ec4600015708980002bf012c00058b4250000b60849000175a8900002ff211c000644a230000caf4450001a25888000357110c0006c5e210000ddac410001d780800003ee20fc0007fd2230001069c450002163088000470610c000909c2100012db8410002768880000516a0fc000aa801f00016608460002dba08a0006313110000cae6218001ac884c00037d48960007f0b1280010a4e24800224a048000481308e00094b51440013966280002b3e05b0005df28b4000c803134001b7002080039374360007b0985800112a808c002416c0d80051d8c14000bc8201c001a5cf0240038abc0280081138020013e6b0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c31998557 := Machine.checkedFixedChild ShortPi.inclusive d31998557 31998557

private theorem h31998557_0 : allOK c31998557 512 0 = true := by decide +kernel
private theorem h31998557_1 : allOK c31998557 227 512 = true := by decide +kernel

private theorem ranked_31998557 : prime 1973720 = 31998557 :=
  rank_from_short_cells d31998557 739 31998557 1973720 (CommonPrimeTest.certify 31998557 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 227 0 h31998557_0 h31998557_1) (by decide +kernel)

private def d32609327 (j : ℕ) : ℕ :=
  (0x9a00026341300004d4a2580009b9c4a00013b00920002930120000553a238000ac0c4d00015d78980002cbb12c0005a5e250000b9784900017cb09000030e311c000661e230000cee0450001aa3088000367c10c0006e6e210000e1d8410001e0a880000401c0fc00082462300010b78450002206088000486710c000937021000133b441000282b08000053040fc000adda2380016cdc460002e9a88a00064fa110000cec0218001b51c4c00038eb89600081761280010f722480022f4448000497a0a400097961440013f5c280002c12c5b0005fbf8b4000cbda134001bf5a208003a4d0360007d6485800117e408c0024c6e0d8005368814000c01a01c001add90240039c1002800838b002001447d8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c32609327 := Machine.checkedFixedChild ShortPi.inclusive d32609327 32609327

private theorem h32609327_0 : allOK c32609327 512 0 = true := by decide +kernel
private theorem h32609327_1 : allOK c32609327 234 512 = true := by decide +kernel

private theorem ranked_32609327 : prime 2009095 = 32609327 :=
  rank_from_short_cells d32609327 746 32609327 2009095 (CommonPrimeTest.certify 32609327 (by decide +kernel)) (by decide +kernel)
    (joinOK 512 234 0 h32609327_0 h32609327_1) (by decide +kernel)

private def d35409089 (j : ℕ) : ℕ :=
  (0x4e00013c989a0002927130000535c258000a7d84a00015420a00002c8113c0005c48270000ba444d00017aa898000308712c00061fc250000c8f44900019d0090000350711c0006ed2230000e07c450001cee8880003b3010c0007806210000f58849000209d89000045a411c0008da423000123044500025010880004ec010c000a06c2100014e74410002bb60920005a41120000bd102380018cbc4600032ae09e0006dcc138000e0e8268001db144c0003de08960008cc115400127322a00026014530004fd88a4000a4b31440015b082e0002fdec6800067fb8b4000dd61134001e5c6208003f4e43600088268580012fe008c0027eea0d8005a8e014000d09901c001d2c2024003eb4c028008ed740200160588000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c35409089 := Machine.checkedFixedChild ShortPi.inclusive d35409089 35409089

private theorem h35409089_0 : allOK c35409089 333 0 = true := by decide +kernel
private theorem h35409089_1 : allOK c35409089 442 333 = true := by decide +kernel

private theorem ranked_35409089 : prime 2170320 = 35409089 :=
  rank_from_short_cells d35409089 775 35409089 2170320 (CommonPrimeTest.certify 35409089 (by decide +kernel)) (by decide +kernel)
    (joinOK 333 442 0 h35409089_0 h35409089_1) (by decide +kernel)

private def d41601071 (j : ℕ) : ℕ :=
  (0x15c00057b02b0000b4605500016f28a80002fd914c0006106290000c3885100018cb0a0000340b13c0006be0270000d9dc4d0001bb489800038d512c00072e2250000ebb0490001e450900003e3713c000822c27000107c84d00021fd898000458712c0008d0c25000120f4490002669090000520c11c000a6ee278001570c4e0002b9d89a0005cd4130000bd1c2580018a304a000337f0a60006a60148000dec0288001d380500003bbc09e000815013800108d22680022f805700048df0c4000a5c11840015b5a300002cb545f0005df08bc000c1bc1a8001980e3480038440680007a3a0b400104251340023aae208004a5e0360009fea85800164f208c002ee6a0d8006a60414000f508820002245302c0049ac202800a7d10020019df70000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c41601071 := Machine.checkedFixedChild ShortPi.inclusive d41601071 41601071

private theorem h41601071_0 : allOK c41601071 61 0 = true := by decide +kernel
private theorem h41601071_1 : allOK c41601071 512 61 = true := by decide +kernel
private theorem h41601071_2 : allOK c41601071 259 573 = true := by decide +kernel

private theorem ranked_41601071 : prime 2524962 = 41601071 :=
  rank_from_short_cells d41601071 832 41601071 2524962 (CommonPrimeTest.certify 41601071 (by decide +kernel)) (by decide +kernel)
    (joinOK 61 771 0 h41601071_0 (joinOK 512 259 61 h41601071_1 h41601071_2)) (by decide +kernel)

private def d45761069 (j : ℕ) : ℕ :=
  (0x2d0000b96c5900017928b00002fa315c0005fd62b0000c54055000191c8a8000346214c0006a48290000d650510001b2f0a0000391913c0007672270000ef404d0001e698a80003e5514c0007e1429000103005100021450a0000447413c0008f5e270001227c4d00025710980004c9c12c0009b5e2500013e14520002a508a20005a70140000b7e627800179e04e000300c0ae0006644158000d0582a8001b2705400038bc0a60007539148000f59828800202f85000041cd0b40008e8a16400123e42c0002687c5700050468c4000b6761840017e7a36800313906c000676d0d6000d5421a8001c10c348003deb86800086720b40011e2013400273a02080051c8436000afe1058001888d08c00339640d80075000160010d860200025b1e02c00510aa02800b899402001c75c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c45761069 := Machine.checkedFixedChild ShortPi.inclusive d45761069 45761069

private theorem h45761069_0 : allOK c45761069 59 0 = true := by decide +kernel
private theorem h45761069_1 : allOK c45761069 512 59 = true := by decide +kernel
private theorem h45761069_2 : allOK c45761069 295 571 = true := by decide +kernel

private theorem ranked_45761069 : prime 2761542 = 45761069 :=
  rank_from_short_cells d45761069 866 45761069 2761542 (CommonPrimeTest.certify 45761069 (by decide +kernel)) (by decide +kernel)
    (joinOK 59 807 0 h45761069_0 (joinOK 512 295 59 h45761069_1 h45761069_2)) (by decide +kernel)

private def d47645681 (j : ℕ) : ℕ :=
  (0x16c0005e582d0000c0885900018710b0000317b15c00063922b0000ccf8550001a148a8000367b14c0006e96290000df04510001c4c0a00003b5815c0007b1a2b0000f89c550001fa50a800040e214c00083582900010db05100022a78a0000475313c00095462700012e8c4d00026fc8980004fd112c000a1f22980014b94520002c168a20005e2a140000bf8a27800189c45800032190ae0006a87158000d9042a8001c4bc540003b238a60007a26148000ffb828800218a05b00044948b40009481164001301e2c0002822463000539c0de000be0f1b80018e7a36800334886c0006bb08d6000de0f1a8001d3a63b800407c0680008c000b400129eb1340028d74208005525836000b72005800198b908c0035b580d80079d2416001189d02400273f402c005461402800c033802001da1e0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c47645681 := Machine.checkedFixedChild ShortPi.inclusive d47645681 47645681

private theorem h47645681_0 : allOK c47645681 58 0 = true := by decide +kernel
private theorem h47645681_1 : allOK c47645681 512 58 = true := by decide +kernel
private theorem h47645681_2 : allOK c47645681 312 570 = true := by decide +kernel

private theorem ranked_47645681 : prime 2868155 = 47645681 :=
  rank_from_short_cells d47645681 882 47645681 2868155 (CommonPrimeTest.certify 47645681 (by decide +kernel)) (by decide +kernel)
    (joinOK 58 824 0 h47645681_0 (joinOK 512 312 58 h47645681_1 h47645681_2)) (by decide +kernel)

private def d50816627 (j : ℕ) : ℕ :=
  (0xb8000314516c000641a2d0000cc705900019f78b0000348615c00069c02b0000d9cc550001bc38a800039f414c0007598290000ed4c510001e198b00003f2b15c00083382b000109405500021bf0a8000454d14c0008c1e2900011fec5100024fa8a00004c1413c0009f682b800142f856000299e8aa000552c150000acce29800161e4520002f0f0b60006495168000cc942c8001a4745800035780ae00071c5158000e7cc2a8001e378540003f1d0a6000826417400111282e00023d245b00049398b40009e8a194001448e320002ad6863000593d0de000cae31b8001a91c3680036b746c00072ee8d6000eced1e0001f2ee3b80044c946800095580b40013db5134002b8ec208005ad0436000c346058001b3de08c00394560d80081eb0180012b488240029dc602c0059fe402800ccfd802001f9af8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c50816627 := Machine.checkedFixedChild ShortPi.inclusive d50816627 50816627

private theorem h50816627_0 : allOK c50816627 56 0 = true := by decide +kernel
private theorem h50816627_1 : allOK c50816627 512 56 = true := by decide +kernel
private theorem h50816627_2 : allOK c50816627 340 568 = true := by decide +kernel

private theorem ranked_50816627 : prime 3047172 = 50816627 :=
  rank_from_short_cells d50816627 908 50816627 3047172 (CommonPrimeTest.certify 50816627 (by decide +kernel)) (by decide +kernel)
    (joinOK 56 852 0 h50816627_0 (joinOK 512 340 56 h50816627_1 h50816627_2)) (by decide +kernel)

private def d65449247 (j : ℕ) : ℕ :=
  (0x610001d0d8c00003aa719c0007780330000f2b4650001ead0c80003e4d18c0007ec031000103686100021040c000042f017c00086cc2f000116145d00023710b80004a2616c00096aa2d000130606200026a50c20005143180000a8fa2f800155ac5e0002b790ba0005942170000b4a42d80017354640002fb78c6000623b188000cde0308001a1646000035d20be0006e35178000df7e2e8001c9c85c0003ce68cc000823119400108e0320002207863000453e0c400093501840012c1036000271b46b00051ac8d4000a8bb1a400161483a8002e538740005eb10e6000ccdd1c8001a372388003759c70000733f8fa00105f21f000224c63d80046988890009436910001317b21c00283043b800589b068000c04f0b4001991e13400381502080074eb438000fb65860002312909c0049c0411800a74c01a001816b02a0035e9502c0073e860280108074020028b4b8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c65449247 := Machine.checkedFixedChild ShortPi.inclusive d65449247 65449247

private theorem h65449247_0 : allOK c65449247 50 0 = true := by decide +kernel
private theorem h65449247_1 : allOK c65449247 512 50 = true := by decide +kernel
private theorem h65449247_2 : allOK c65449247 450 562 = true := by decide +kernel

private theorem ranked_65449247 : prime 3865512 = 65449247 :=
  rank_from_short_cells d65449247 1012 65449247 3865512 (CommonPrimeTest.certify 65449247 (by decide +kernel)) (by decide +kernel)
    (joinOK 50 962 0 h65449247_0 (joinOK 512 450 50 h65449247_1 h65449247_2)) (by decide +kernel)

private def d66613289 (j : ℕ) : ℕ :=
  (0x310000e7f0690001d810d00003b9719c0007978330000f6c0650001f298c80003f6118c00080ea31000107dc6100021970c0000440c17c00089202f00011ac45d000240e0b80004b83190000995031800135ac6200027520c200052ae180000abea2f80015b7c5e0002c3d0ba0005adf170000b7e632800179ec6400030960c600063fa188000d19e308001a9046000036d10be000702b178000e3882e8001d2185c0003e000cc00084901940010d9e3200022a606300046838c400095fa1b400131703600027d006b000532c0d4000abc21d800167b43a8002f2a87400060610e6000d0a21c8001aaf0388003859c7e000755a8fa0010aa91f00022e9a4500047dc88900096d811000136eb21c0028e783b8005a2b068000c3b58b4001a05d134003913a2080076fc838000ffd78600023b200a4004b0f411800aa43c1a001884702a0036de702c0075f88028010cb900200296e10000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c66613289 := Machine.checkedFixedChild ShortPi.inclusive d66613289 66613289

private theorem h66613289_0 : allOK c66613289 49 0 = true := by decide +kernel
private theorem h66613289_1 : allOK c66613289 512 49 = true := by decide +kernel
private theorem h66613289_2 : allOK c66613289 458 561 = true := by decide +kernel

private theorem ranked_66613289 : prime 3930340 = 66613289 :=
  rank_from_short_cells d66613289 1019 66613289 3930340 (CommonPrimeTest.certify 66613289 (by decide +kernel)) (by decide +kernel)
    (joinOK 49 970 0 h66613289_0 (joinOK 512 458 49 h66613289_1 h66613289_2)) (by decide +kernel)

private def d68536547 (j : ℕ) : ℕ :=
  (0x350000edf0690001e498d00003d2d19c0007cb8330000fd8465000200d0c8000412818c000849e3100010f4c61000228b0c000045f417c0008cf82f000122b05d00025118ca0004da21900009dae3180013e7c6200028740c20005513180000b0da2f8001659c5e0002d898ce0005d85198000bd3a32800184f06400031fe8c600066fb188000d7b8308001b57c6000038610be0007366178000ea322e8001dfd4670003fd80cc000887b19400115a83200023ae86300048940dc0009a561b40013a663600028fd06b000559a0d4000b0ce1d8001725c3a800308b07400063320e6000d6b41c8001b7823f80039fec7e00078c78fa001126422c0023ec04500049ef0890009b3f9100013fe521c002a1663b8005cca068000c95f0b4001ac61134003ab7e208007a6ac3800107418640024b9e0a4004d38e11800af2d01a001939982a003873e02c007960802801147b802002aa058000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c68536547 := Machine.checkedFixedChild ShortPi.inclusive d68536547 68536547

private theorem h68536547_0 : allOK c68536547 49 0 = true := by decide +kernel
private theorem h68536547_1 : allOK c68536547 512 49 = true := by decide +kernel
private theorem h68536547_2 : allOK c68536547 472 561 = true := by decide +kernel

private theorem ranked_68536547 : prime 4037022 = 68536547 :=
  rank_from_short_cells d68536547 1033 68536547 4037022 (CommonPrimeTest.certify 68536547 (by decide +kernel)) (by decide +kernel)
    (joinOK 49 984 0 h68536547_0 (joinOK 512 472 49 h68536547_1 h68536547_2)) (by decide +kernel)

private def d72430157 (j : ℕ) : ℕ :=
  (0x1ac0007a60350000fa4c690001fe78d0000406a19c00083903300010b3c6500021c98c800044bf18c0008bce3100011e006100024678c000049cc17c00094c633800133106600027278ca0005201190000a6bc31800150a0620002ac00c200059e51a8000baf63480017a046800030228ce00062de198000c8343280019b686400034e60c60006cde188000e3fc308001ce70600003ba78be0007a1f1a4000f7d4340001fb9c67000438f8cc000905f19400125ac3800025b946f0004cbf0dc000a34f1b40014c96360002b5b4780005a8f0ee000bb111d800187a03a800335987400068e9902000e311200001d0c23f8003d5407e0007fab918001221722c0025fa6450004e27889000a412910001523021c002c7ac3b800620d068000d4cc0b4001c4b213c003e0bc21800815e03a00116288640026cfb0ac00519b811800b91fc20001aa8602a003ba8f02c0080460028012430c02002d0c50000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c72430157 := Machine.checkedFixedChild ShortPi.inclusive d72430157 72430157

private theorem h72430157_0 : allOK c72430157 47 0 = true := by decide +kernel
private theorem h72430157_1 : allOK c72430157 512 47 = true := by decide +kernel
private theorem h72430157_2 : allOK c72430157 496 559 = true := by decide +kernel

private theorem ranked_72430157 : prime 4252584 = 72430157 :=
  rank_from_short_cells d72430157 1055 72430157 4252584 (CommonPrimeTest.certify 72430157 (by decide +kernel)) (by decide +kernel)
    (joinOK 47 1008 0 h72430157_0 (joinOK 512 496 47 h72430157_1 h72430157_2)) (by decide +kernel)

private def d86192441 (j : ℕ) : ℕ :=
  (0xe0000442c1bc000898c37000116c06d00023008d8000478f1ac0008fea350001270472000259d0e20004bfb1c00009b3e3780013b9c6e00027ec0da00051551b0000a57a35800152c86a0002b2a0d200057901a0000b09e3880016cb4700002e880de00061891b8000c63236800190806c00032e20d60006b071a8000dea8348001c27c6800039618ce00075ea1c4000eecc380001eb0c6f0003f248dc00082021b4001106a360002286877000473b0ec00091d41d400127f23a00025e447300050a80fe000ac601f80015eaa3e8002d0ac7c0005ba60f6000c2f81e80018d1e3c80033c2c780006c1390a000df35210001d352418003d3d4820007d259200010ecd23c0022a1847000491848d000982611800159a226c002d3dc4d0005d16c99000c361130001927f21c0034f043c80074ad86a000fd278bc0021a7414c0049d282380099e503e0014aef06c002e2d30c0006118814800dc49020001fb8b82a0046ff202c0098a5c028015bb680200359bb0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c86192441 := Machine.checkedFixedChild ShortPi.inclusive d86192441 86192441

private theorem h86192441_0 : allOK c86192441 44 0 = true := by decide +kernel
private theorem h86192441_1 : allOK c86192441 83 44 = true := by decide +kernel
private theorem h86192441_2 : allOK c86192441 512 127 = true := by decide +kernel
private theorem h86192441_3 : allOK c86192441 506 639 = true := by decide +kernel

private theorem ranked_86192441 : prime 5009004 = 86192441 :=
  rank_from_short_cells d86192441 1145 86192441 5009004 (CommonPrimeTest.certify 86192441 (by decide +kernel)) (by decide +kernel)
    (joinOK 127 1018 0 (joinOK 44 83 0 h86192441_0 h86192441_1) (joinOK 512 506 127 h86192441_2 h86192441_3)) (by decide +kernel)

private def d101667029 (j : ℕ) : ℕ :=
  (0x3d00011a447900023860f0000481d1dc00091663b000127647e00025c30fa0004c201f000098ee3d8001347c7a00027380f20004f7f1e0000a08e3b800145587600028e10ea00053aa1d0000a85439800159187c0002c098f600059201e8000b6123c80017280780002eec0ee0005f961d8000c2b03a80018f147400032d50e600067261c8000d014388001ada87000036e28f400073161e4000ea043c0001d8dc770003c210ec0007e971d4001076e3a000214dc7300043e88fc0008b731f40011a4e3e000244887b0004aad0f400099ba218001423e4280028d94840005458906000aca22080015e4a408002cd74800005f780fe000cbf91f80019ebe45800354bc8a0006c6f912000e69c220001d5a2438003d374860007fcf12800107ee24c002285a490004866c9100093eb1200013ff123c0028ea04f0005657c9d000b3b5938001981d26c003565c4d0006dd78ac000e680134001dad0224003e7083e800899706e0012a858c40027b0315c00570a825800b579843001864a87c00367490d800728401600103d182000256a682a0053bdc02c00b40f6028019a25802003f3b98000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c101667029 := Machine.checkedFixedChild ShortPi.inclusive d101667029 101667029

private theorem h101667029_0 : allOK c101667029 41 0 = true := by decide +kernel
private theorem h101667029_1 : allOK c101667029 33 41 = true := by decide +kernel
private theorem h101667029_2 : allOK c101667029 512 74 = true := by decide +kernel
private theorem h101667029_3 : allOK c101667029 512 586 = true := by decide +kernel
private theorem h101667029_4 : allOK c101667029 134 1098 = true := by decide +kernel

private theorem ranked_101667029 : prime 5851889 = 101667029 :=
  rank_from_short_cells d101667029 1232 101667029 5851889 (CommonPrimeTest.certify 101667029 (by decide +kernel)) (by decide +kernel)
    (joinOK 74 1158 0 (joinOK 41 33 0 h101667029_0 h101667029_1) (joinOK 512 646 74 h101667029_2 (joinOK 512 134 586 h101667029_3 h101667029_4))) (by decide +kernel)

private def d127987787 (j : ℕ) : ℕ :=
  (0x8d000235911800047ef22c000905045000122848900024a992200049f624000094684780012b788e00025c611a0004ccb2300009b0c45800137248a00027449120004f60220000a14a43800145cc860002a0510a0005455238000ac5c4680015c788c0002be49160005918228000b3944480016cec880002ec210e0005e60218000bdb04280017ecc8400030c110600062d1208000c7c040800195408000032fa0fe000687c1f8000d2663e8001af9087000372a10c0006fb2214000e482420001d160830003af2104000780e204000f4ce400001f6207f00040018fc00081ef224001063e4400021dec87000453b90c000912a214001273642000254b8830004be491e0009fe82380014cc6468002a14c8c00055c7916000b050228001650e448002de0c880005e7910e000c28325000197b04980033aa4920006aa0922000da3a240001bae44780038b388e00078b793800101d126c0020c4c4d000435a8990008902930001236425c002516c4b0004d56095000a1729480014d4228c002b974510005b5fca1000baa1140001939a27c00339ac588006cde4b0000e28598a002022335c0043436618008a57cb2001222e94000255be23c004e94e40800ad2607a00177a98dc0031f0b198006d8a22d000e460450001eb2f88800448a50e4009025a16001470d424002f1a582a00696ca02c00e2ad2028020455802004f9a70000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c127987787 := Machine.checkedFixedChild ShortPi.inclusive d127987787 127987787

private theorem h127987787_0 : allOK c127987787 38 0 = true := by decide +kernel
private theorem h127987787_1 : allOK c127987787 29 38 = true := by decide +kernel
private theorem h127987787_2 : allOK c127987787 30 67 = true := by decide +kernel
private theorem h127987787_3 : allOK c127987787 512 97 = true := by decide +kernel
private theorem h127987787_4 : allOK c127987787 512 609 = true := by decide +kernel
private theorem h127987787_5 : allOK c127987787 241 1121 = true := by decide +kernel

private theorem ranked_127987787 : prime 7270366 = 127987787 :=
  rank_from_short_cells d127987787 1362 127987787 7270366 (CommonPrimeTest.certify 127987787 (by decide +kernel)) (by decide +kernel)
    (joinOK 97 1265 0 (joinOK 38 59 0 h127987787_0 (joinOK 29 30 38 h127987787_1 h127987787_2)) (joinOK 512 753 97 h127987787_3 (joinOK 512 241 609 h127987787_4 h127987787_5))) (by decide +kernel)

private def d128315177 (j : ℕ) : ℕ :=
  (0x47000117748d000236e118000481b22c00090ae450001232c8900024c09220004a2524000094c24780012c248e00025dc91a0004cfb2300009b6e45800137e88a000275d1120004f93220000a1b04380014694860002a1d10a0005488238000acc44680015d4c8c0002bfb916000594b228000b3fc4480016e10880002edd90e0005e9b218000be224280017fd08400030e01060006317208000c83240800196408000033180fe00068c31f8000d2ec3e8001b0c087000374e90c0006ffa214000e51e420001d280830003b1a1040007861204000f566400001f7507f000402a8fc000824722400106ca4400021f4887000456790c0009184214001280c4200025654830004c1591e000a0532380014d8e468002a30c8c00055ff116000b0c32280016604448002dffc880005eb310e000c30025000198c24980033ce8920006ae8122000dad6240001bc104780038da08e0007907938001028026c0020da84d0004389099000895f130001242625c00252fc4b0004d88095000a1d91480014e1928c002bb3c510005b9bca1000bb1d94000194a427c0033bda588006d258b0000e31a9b0002037a35c00436f6618008ab48b200122e9940002573c23c004ec8040800ad9847a001789c8dc0032120198006dd142d000e4f6050001ec7188e0044b6e0e4009083e1800147e3024002f39082a0069b1e02c00e341e0280205a9802004fce90000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c128315177 := Machine.checkedFixedChild ShortPi.inclusive d128315177 128315177

private theorem h128315177_0 : allOK c128315177 38 0 = true := by decide +kernel
private theorem h128315177_1 : allOK c128315177 29 38 = true := by decide +kernel
private theorem h128315177_2 : allOK c128315177 30 67 = true := by decide +kernel
private theorem h128315177_3 : allOK c128315177 512 97 = true := by decide +kernel
private theorem h128315177_4 : allOK c128315177 512 609 = true := by decide +kernel
private theorem h128315177_5 : allOK c128315177 243 1121 = true := by decide +kernel

private theorem ranked_128315177 : prime 7287872 = 128315177 :=
  rank_from_short_cells d128315177 1364 128315177 7287872 (CommonPrimeTest.certify 128315177 (by decide +kernel)) (by decide +kernel)
    (joinOK 97 1267 0 (joinOK 38 59 0 h128315177_0 (joinOK 29 30 38 h128315177_1 h128315177_2)) (joinOK 512 755 97 h128315177_3 (joinOK 512 243 609 h128315177_4 h128315177_5))) (by decide +kernel)

private def d134361629 (j : ℕ) : ℕ :=
  (0x24c0008d984900011bfc9100023cc920000483c23c000914e47000123889600024f892a0004b3825000096ea4980012fa492000264f9220004d582400009b2647800139288e000278511a0005051230000a22645800145388a000290991200052e2220000a8a043800154cc900002bef91e000582a238000b41e4680016c408c0002de99160005d3c228000bbf24480017dec8800030f110e00062ca218000c6a442800190d0840003304906000678a208000d156408001a8e880000356f1140006da1224000dcc8440001c5388700039e490c0007541214000efca420001e860830003de29040007e0c20400100f24600020ec08b00043341140008867224001135c44000239688700048b3126000988624800136184880027304900004fc411e000a7eb2380015d96468002c3808c0005a24916000b952228001773444800303a896000634312a000cc64250001ac3c498003647492000700e122000e560240001d168478003b95c9d0007ed99380010ef826c00226f64d00046c28990008ff2130001322825c0026f5853000513a0a5000a9921480015e1228c002dc8c510005ff88a1000c409966001a7d92c800363145880072528c2000edd79b00021be236400469d26280091394b200130a7940002736924400527ce42000b5c4c7c0018a508e200346ca1980072fb22e800efbfc5000203a108e0047f290e40097516180015757024003172e82a006eacd02c00edf72028021e0d80200539150000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c134361629 := Machine.checkedFixedChild ShortPi.inclusive d134361629 134361629

private theorem h134361629_0 : allOK c134361629 37 0 = true := by decide +kernel
private theorem h134361629_1 : allOK c134361629 28 37 = true := by decide +kernel
private theorem h134361629_2 : allOK c134361629 30 65 = true := by decide +kernel
private theorem h134361629_3 : allOK c134361629 512 95 = true := by decide +kernel
private theorem h134361629_4 : allOK c134361629 512 607 = true := by decide +kernel
private theorem h134361629_5 : allOK c134361629 270 1119 = true := by decide +kernel

private theorem ranked_134361629 : prime 7611296 = 134361629 :=
  rank_from_short_cells d134361629 1389 134361629 7611296 (CommonPrimeTest.certify 134361629 (by decide +kernel)) (by decide +kernel)
    (joinOK 95 1294 0 (joinOK 37 58 0 h134361629_0 (joinOK 28 30 37 h134361629_1 h134361629_2)) (joinOK 512 782 95 h134361629_3 (joinOK 512 270 607 h134361629_4 h134361629_5))) (by decide +kernel)

private def d138074411 (j : ℕ) : ℕ :=
  (0x4b000119dc950002380928000476424c000913a49000123549100024be9320004a1826000095084b80012ae09600025e292a0004d272500009ac8498001376c9200027469220004f512400009f3247800141308e000288511a0005245230000a62a4580014d788a0002a161120005507248000acf44880015d70900002d0691e0005a60238000b8d046800175ac8c0002f151160005f9d228000c0d244800187c888000323290e0006555218000cbb64280019b6c8400034699060006a4e208000d6ea460001b4808b00036ed91400070aa224000e2ce440001d18c870003b7910c000786d214000f67c420001f5d0830003f8d11c000817c23400108004600021d888b00045111140008c452240011b1244000248e4870004aba9260009ce32480013f0648800284c89000051f991e000aca9238001675e468002d77c8c0005cb9916000be8622800181cc4b8003197096000660f92a000d21d250001b8644980037d18920007333122000ebda240001de944f0003d44c9d0008264938001168526c00236524d00048c1c9900094021300013aba29c00280f25300053838a5000ae5514800167df28c002f1065100062a6ca1000c983166001b39e2c80037b2461800757ccc4000f4699b00022aca364004891e62800953d0b2001391394000284c52440054c2c44800bac487c00195348e20035def1ac00762a62e800f65a85000211d888e0049ef30e4009b7e61800160d5c240032d0582a0071bc002c00f48b2028022d078020055e060000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c138074411 := Machine.checkedFixedChild ShortPi.inclusive d138074411 138074411

private theorem h138074411_0 : allOK c138074411 37 0 = true := by decide +kernel
private theorem h138074411_1 : allOK c138074411 28 37 = true := by decide +kernel
private theorem h138074411_2 : allOK c138074411 29 65 = true := by decide +kernel
private theorem h138074411_3 : allOK c138074411 480 94 = true := by decide +kernel
private theorem h138074411_4 : allOK c138074411 512 574 = true := by decide +kernel
private theorem h138074411_5 : allOK c138074411 318 1086 = true := by decide +kernel

private theorem ranked_138074411 : prime 7809460 = 138074411 :=
  rank_from_short_cells d138074411 1404 138074411 7809460 (CommonPrimeTest.certify 138074411 (by decide +kernel)) (by decide +kernel)
    (joinOK 94 1310 0 (joinOK 37 57 0 h138074411_0 (joinOK 28 29 37 h138074411_1 h138074411_2)) (joinOK 480 830 94 h138074411_3 (joinOK 512 318 574 h138074411_4 h138074411_5))) (by decide +kernel)

private def d145499897 (j : ℕ) : ℕ :=
  (0x26c0008b984d00011a089900023b2130000482b25c00092604f800127bc9e000254793a0004aee27000098624d800131989a00026859320004db52600009c544b800139849600027cc12a00050f7250000a25e4980014698920002930122000532a240000a6d647800150c48e0002a7f92e000565f258000ae584a80015df8940002c29126000592c248000b5524880016e90900002f4291e0005ede238000c1fa46800188248c000316c116000645a228000ca644480019ba88800034c590e0006a96218000d656428001b1148f000372711c0007000234000e258460001cba08b00039d59140007693224000eed6440001ea68870003e9f90c0007edd244001036c48000210908f00042f311c000886e23400116584600023ab08b00048d191400093cb2240012a5e4a800268e8940004ed9126000a558248001503c488002a7a890000567691e000b6302380017b44468002ff909a00061cf132000c8fe26000196ee4b800344d0960006b9e92a000dda6250001d0a6498003ae38a1000798a140000f8c527c001f8ba4f000409d89d000898a13800125cf26c002556a4d0004cbb0990009c1b1500014bf029c002a3e85300058100a5000b7d29480017b7228c0031a105980068008b4000d46c966001cb41310003ab5e628007bd54d900101aa1dc00248a8364004c78e628009d430b400149ea944002a763250005952245800c4cb881001aaf28e60038c311ac007c8122e80103990560022e5188e004de8e0f400a3db01a00173cac2400358c102a0077da502c0101b10028024afbc02005a7ec8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c145499897 := Machine.checkedFixedChild ShortPi.inclusive d145499897 145499897

private theorem h145499897_0 : allOK c145499897 36 0 = true := by decide +kernel
private theorem h145499897_1 : allOK c145499897 27 36 = true := by decide +kernel
private theorem h145499897_2 : allOK c145499897 29 63 = true := by decide +kernel
private theorem h145499897_3 : allOK c145499897 27 92 = true := by decide +kernel
private theorem h145499897_4 : allOK c145499897 512 119 = true := by decide +kernel
private theorem h145499897_5 : allOK c145499897 512 631 = true := by decide +kernel
private theorem h145499897_6 : allOK c145499897 296 1143 = true := by decide +kernel

private theorem ranked_145499897 : prime 8205120 = 145499897 :=
  rank_from_short_cells d145499897 1439 145499897 8205120 (CommonPrimeTest.certify 145499897 (by decide +kernel)) (by decide +kernel)
    (joinOK 92 1347 0 (joinOK 36 56 0 h145499897_0 (joinOK 27 29 36 h145499897_1 h145499897_2)) (joinOK 539 808 92 (joinOK 27 512 92 h145499897_3 h145499897_4) (joinOK 512 296 631 h145499897_5 h145499897_6))) (by decide +kernel)

private def d149862551 (j : ℕ) : ℕ :=
  (0x4f000119089d000234f938000472426c0008f5a4d000121c49900024b81420004a28280000963e4f80012fb89e000264993a0004cfe2700009c924d800139fc9a00027979320004fe9260000a0a24b800142289600028d512a0005327250000a6ce4980014f9c920002a56122000557a268000ab824c80015a1c980002bad12e00058b9258000b3124a80016748940002d5e9260005bac248000ba6248800178b090000309091e0006176238000c73246800192e48c00032c21160006737228000d040448001a7649300036561240006db9244000dcbe480001bde48f00038c811c0007347234000e8f6460001d9208b0003b859140007a24224000f5e8440001f8d093000407a12400082952440010b44480002205c8f00044fd11c0008c912340011e924600024bf0980004b0692e000984025800133724a80027c0494000513e926000aa612480015aa6488002bcb090000591591e000bbc127000186e04d800317349a00064c8932000cf15260001a3524b80035e4c960006eed12a000e47628c001ded8510003cae4a10007d33940001005527c002082e4f000429849d0008dba1380012ebc26c002679e550004f11ca9000a0dd950001561229c002b87e530005abcca5000bd6514800186f72d000332005a8006b244b4000dacf18e001d90d318003c7aa6d0007f91cd900109711dc0025a3c364004ec4a63800a1fe4b400153c314a002bbc0264005bfc847000cab1081001b7ba0f0003a76f1ac00803b6300010b5c4560023f0a89600503ea0f400a8c541a0017eef424003727502a007b72302c01096a8028025c95c02005d3580000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c149862551 := Machine.checkedFixedChild ShortPi.inclusive d149862551 149862551

private theorem h149862551_0 : allOK c149862551 35 0 = true := by decide +kernel
private theorem h149862551_1 : allOK c149862551 26 35 = true := by decide +kernel
private theorem h149862551_2 : allOK c149862551 28 61 = true := by decide +kernel
private theorem h149862551_3 : allOK c149862551 27 89 = true := by decide +kernel
private theorem h149862551_4 : allOK c149862551 512 116 = true := by decide +kernel
private theorem h149862551_5 : allOK c149862551 512 628 = true := by decide +kernel
private theorem h149862551_6 : allOK c149862551 318 1140 = true := by decide +kernel

private theorem ranked_149862551 : prime 8437113 = 149862551 :=
  rank_from_short_cells d149862551 1458 149862551 8437113 (CommonPrimeTest.certify 149862551 (by decide +kernel)) (by decide +kernel)
    (joinOK 89 1369 0 (joinOK 35 54 0 h149862551_0 (joinOK 26 28 35 h149862551_1 h149862551_2)) (joinOK 539 830 89 (joinOK 27 512 89 h149862551_3 h149862551_4) (joinOK 512 318 628 h149862551_5 h149862551_6))) (by decide +kernel)

private def d153324671 (j : ℕ) : ℕ :=
  (0xa10002315940000468727c0008e144f00011f049d000240d13800048a926c000928651800127f8a200025761420004bb328000099784f800136449e000271993a0004ea22700009ffc4d800140c89a000286c932000517f260000a3ee4b800148c49600029b492a00054ea250000aa624e800156e89c0002b3e1360005745268000af1c4c80016160980002c9392e0005a8f258000b6f44a80016f3c940002e5a1260005d97248000be4c488001808c90000319311e0006381238000cb644680019bb08c00033e69160006971228000d4cc4a0001b11493000378f9240007033244000e1ac480001c7d08f0003a0c91c00075d8234000ee3a460001e40c8b0003ce69140007cdb224000fb744a000204149300041f41240008597244001117c4800022d2c8f000469091c0008fcf23400125484c800259bc980004ccc92e0009be42580013aae4a80028a84940005317126000ae6924800162ba488002cd14900005b3a13a000c03227000190044d800329709a0006726932000d3f5260001ad264b800372d496000718a92a000e9df28c001ea14510003e190a1000802a940001066427c00214864f000442a09d000911315800135e22ac00276065500050f1ca9000a4a39500015e1229c002c8c4530005cda8a5000c1d314800190152d800345225a8006da58b4000dff018e001e41a318003de2c6d000828b8d90010f981dc002683036c005096a63800a5b70b70015b9f94a002cbe6264005e1c247000cf5a481001c1d80f4003bd011b8008330830001118ac560024c4f89600521860f400acab61a00187c8c2400386d782a007e4be02c010f8d4028026a8f402005f5ca0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c153324671 := Machine.checkedFixedChild ShortPi.inclusive d153324671 153324671

private theorem h153324671_0 : allOK c153324671 35 0 = true := by decide +kernel
private theorem h153324671_1 : allOK c153324671 26 35 = true := by decide +kernel
private theorem h153324671_2 : allOK c153324671 28 61 = true := by decide +kernel
private theorem h153324671_3 : allOK c153324671 27 89 = true := by decide +kernel
private theorem h153324671_4 : allOK c153324671 512 116 = true := by decide +kernel
private theorem h153324671_5 : allOK c153324671 512 628 = true := by decide +kernel
private theorem h153324671_6 : allOK c153324671 333 1140 = true := by decide +kernel

private theorem ranked_153324671 : prime 8620703 = 153324671 :=
  rank_from_short_cells d153324671 1473 153324671 8620703 (CommonPrimeTest.certify 153324671 (by decide +kernel)) (by decide +kernel)
    (joinOK 89 1384 0 (joinOK 35 54 0 h153324671_0 (joinOK 26 28 35 h153324671_1 h153324671_2)) (joinOK 539 845 89 (joinOK 27 512 89 h153324671_3 h153324671_4) (joinOK 512 333 628 h153324671_5 h153324671_6))) (by decide +kernel)

private def d221057231 (j : ℕ) : ℕ :=
  (0x34c0008b5a69000117f8d100023211a0000465c33c0008d386700011ebccd000240a998000483932c00091d26500012420d200024d29a20004a0b340000945c6780012b44ce000257b19a0004b5d33000097526580013214ca000267a1920004d843200009bf263800139b8c6000275c18a0004fd5310000a08a61800142ecc20002884182000519d300000a4ea5f80014ca4be00029bf17a0005545318000ab3a6280015714c40002b159860005776308000af9a6080015fecc00002c3017e00059b12f8000b5645e80016ba8bc0002dac9760005b972e8000b94a5c80017360b80002f0f16e0005f322d8000c19a5a800184fcb4000311596600062a52c8000c6b6588001913cb0000326495e000658e2b8000ccb45680019dc8ac000345d15600069d62d4000d6aa5a0001b200b300036b19640006e062c4000dfb2580001c0a4af000389295c00072122b4000e570560001cc38ab0003a5e15400076d32a4000ee5e540001df84a70003c7a94c0007a1f2c4000f4fe580001ee70af0003e6c15c0007eec2b4001008656000202fcab000411915400083a42a40010c025400021e28b4000461a9660008cf72c800120d65880024934b000049d815e00096492b80012f7456800269c0ac0004f58956000a06c2a800142fa5480028ce4a8000533f14e000a930298001563a528002b7c4a40005797962000b3dd2c00016a86578002e8e0ae0005f3d95a000c0fe2b00018b1e55800325a8aa000661b952000d03a2a0001a8f05b00036840b50006f51968000e2082cc001c864590003afbcb100078a0160000fd242bc002030e570004113cad000846f95800117102ec00244d85d000497a4b900095d917000133ea2dc0026f745b0005023cb5000a4e596800153922cc002c79c590005a2e4b1000ba179820017cd730800304ca6080062e1cc0000d26f1a6001c156348003917273000754b0e5000ee899c8001fb1839400408247c000866dcf7001187a21600242c4430004ba80870009e8110d00143a3222002bb4e44800595d495000bc68d1300187cea0c00378853c400742ca6f800eed94cf001f4e4184004077c2c4008796a540012ac08a1002882e12200562ea20c00bd0ce390018a36c620034ffd8b8007658b12800f8ecc1c80234dec2400515b702a00b618802c0187850028037bd0c0200897cf8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c221057231 := Machine.checkedFixedChild ShortPi.inclusive d221057231 221057231

private theorem h221057231_0 : allOK c221057231 31 0 = true := by decide +kernel
private theorem h221057231_1 : allOK c221057231 19 31 = true := by decide +kernel
private theorem h221057231_2 : allOK c221057231 23 50 = true := by decide +kernel
private theorem h221057231_3 : allOK c221057231 23 73 = true := by decide +kernel
private theorem h221057231_4 : allOK c221057231 23 96 = true := by decide +kernel
private theorem h221057231_5 : allOK c221057231 22 119 = true := by decide +kernel
private theorem h221057231_6 : allOK c221057231 20 141 = true := by decide +kernel
private theorem h221057231_7 : allOK c221057231 196 161 = true := by decide +kernel
private theorem h221057231_8 : allOK c221057231 512 357 = true := by decide +kernel
private theorem h221057231_9 : allOK c221057231 512 869 = true := by decide +kernel
private theorem h221057231_10 : allOK c221057231 355 1381 = true := by decide +kernel

private theorem ranked_221057231 : prime 12177525 = 221057231 :=
  rank_from_short_cells d221057231 1736 221057231 12177525 (CommonPrimeTest.certify 221057231 (by decide +kernel)) (by decide +kernel)
    (joinOK 119 1617 0 (joinOK 50 69 0 (joinOK 31 19 0 h221057231_0 h221057231_1) (joinOK 23 46 50 h221057231_2 (joinOK 23 23 73 h221057231_3 h221057231_4))) (joinOK 238 1379 119 (joinOK 22 216 119 h221057231_5 (joinOK 20 196 141 h221057231_6 h221057231_7)) (joinOK 512 867 357 h221057231_8 (joinOK 512 355 869 h221057231_9 h221057231_10)))) (by decide +kernel)

private def d224620271 (j : ℕ) : ℕ :=
  (0x6b00011624d500022ed1a8000465334c0008d586900011c14d100023a31a0000476233c0008f52670001233ccd000249b198000495735000093e26980012854d2000255c9a20004b2034000096806780012fe0ce000260c99a0004c863300009996658001369cca000270b9920004ea93200009e566380013e78c600027f518a00050f4310000a2d0618001477cc2000291918200052dd300000a7685f80015188be0002a5f18e000567d318000adbe6280015c2cc40002bb918600058b6308000b22660800164fcc00002cd317e0005b182f8000b8385e80017140bc0002e5d9760005ceb2e8000bc005c800178ccb80002fc116e000609f2d8000c4625a80018ab0b400031cb96600064102c8000c9885880019718b0000332695e000671d2b8000cfbe568001a3b4ac000352816c0006b822d4000d9e65a0001b880b300037859640006fa62c4000e2fa580001c730af000396315c00073c42b4000e8d6560001d300ab0003b4395400078892a4000f1d6540001e6acb30003d5d1640007bd72c4000f884580001f5e0af0003f5895c00080d42b4001048c5600020b3cab000421b15400085a02a4001102454000226b8b400047309660008f252c8001255e5880025298b00004b0115e00098a32b8001341e56800273bcac00050a4156000a2f42a800147fe5480029760a8000549c14e000abe92980015bd0598002c328b20005907162000b6d22c0001704c578002f4e0ae00060c915a000c41b2b000191b055800332d4aa00067c5952000d3ae2a0001aff85b000376a4b50007122168000e5a62cc001cfb8590003bf48b10007a9716000101512bc0020b925700042260ad00086a29580011ba92ec0024e845d0004ab24b9000984f97000138ff2dc00279ce5b0005171cb5000a799168001591f2cc002d346590005bab8c2000bd23986001830d308003113e608006482cd2000d5d59aa001c8b039c003a0507300077388e5000f2751cc00203473e400418fe7c000889cd0c0011d08a160024c35430004ce0887000a11490d00148e1226002c68f4a0005acf095000bf745150018e21a0c00386c73c400760b46f800f2b10d4001fcf998400418092c40089c52540012f8cca1002929d122005792120c00c0198390019091c660035da80b8007840e12800fcef41c8023df7c240052ab282a00b908302c018dd52028038a30c02008bb488000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c224620271 := Machine.checkedFixedChild ShortPi.inclusive d224620271 224620271

private theorem h224620271_0 : allOK c224620271 30 0 = true := by decide +kernel
private theorem h224620271_1 : allOK c224620271 18 30 = true := by decide +kernel
private theorem h224620271_2 : allOK c224620271 23 48 = true := by decide +kernel
private theorem h224620271_3 : allOK c224620271 23 71 = true := by decide +kernel
private theorem h224620271_4 : allOK c224620271 23 94 = true := by decide +kernel
private theorem h224620271_5 : allOK c224620271 22 117 = true := by decide +kernel
private theorem h224620271_6 : allOK c224620271 21 139 = true := by decide +kernel
private theorem h224620271_7 : allOK c224620271 19 160 = true := by decide +kernel
private theorem h224620271_8 : allOK c224620271 512 179 = true := by decide +kernel
private theorem h224620271_9 : allOK c224620271 512 691 = true := by decide +kernel
private theorem h224620271_10 : allOK c224620271 512 1203 = true := by decide +kernel
private theorem h224620271_11 : allOK c224620271 34 1715 = true := by decide +kernel

private theorem ranked_224620271 : prime 12363148 = 224620271 :=
  rank_from_short_cells d224620271 1749 224620271 12363148 (CommonPrimeTest.certify 224620271 (by decide +kernel)) (by decide +kernel)
    (joinOK 139 1610 0 (joinOK 71 68 0 (joinOK 30 41 0 h224620271_0 (joinOK 18 23 30 h224620271_1 h224620271_2)) (joinOK 23 45 71 h224620271_3 (joinOK 23 22 94 h224620271_4 h224620271_5))) (joinOK 552 1058 139 (joinOK 21 531 139 h224620271_6 (joinOK 19 512 160 h224620271_7 h224620271_8)) (joinOK 512 546 691 h224620271_9 (joinOK 512 34 1203 h224620271_10 h224620271_11)))) (by decide +kernel)

private def d227803907 (j : ℕ) : ℕ :=
  (0x35c0008c206b000119a8d500023601a8000473634c0008f386900011fe4d1000241d1a0000485c33c000913c6b800126f0d600025109aa0004a4435000095bc6980012c00d200025d71a20004c1b340000988867800133c8ce000268d99a0004d803300009b9e6580013a9cca00027939920004fc0320000a0546380014270c6000287598a00051f9310000a4e46180014bdcc200029a398200053f5300000a99e648001562cc80002aec18e00057a2318000aff462800160b8c40002c4718600059d9308000b47660800169b4c00002d6a97e0005c482f8000ba865e800175f4bc0002ef69760005e212e8000be5e5c80017da8b8000306216e00061d72d8000c6da5a80018f94b4000326a16600065572c8000cc2a5880019ca8b000033d295e000686e2b8000d270568001a944b700035e096c0006ce52d4000dcbe5a0001be4cb3000383996400071212c4000e5ec580001cd1caf0003a2415c00075482b4000ebf2560001d954ab0003bfd9540007a262d4000f5025a0001ecacb30003e2a9640007d7d2c4000fbd6580001fc88af000403095c00082a32b400108085600021248ab00042f895400087652a400113e25a80022e38b4000483c16600091312c8001296a5880025aa0b00004c0515e0009aad2b8001386c5680027c94ac00051bf956000a54a2a80014cb4548002a0e0a800055cc14e000ae572d000160cc598002cd38b20005a4c162000b9602c00017592578002ffa8ae000622595a000c6f02b0001977a5580033e80aa0006949952000d6bf2dc001b62c5b00038328b500072bb168000e8fe2cc001d676590003cd40b10007c60960001050c2bc002133457000431ccad00088969780011fb32ec00257105d0004bc7cb90009a811700013d842dc00282de5b00052a18b5000aa079680015e202cc002ddc8618005cfa8c4000bfdb98600188953080031c966080065fa0d4000d8ea9d0001cf3639c003ada07300078f30e5000f5f89f40020aaf3e400428187c0008a8f90c0012118a1a0025494430004dfb487000a36250d0014d94252002d0b64a0005c19e95000c22a11500193c220c003939c3cc0077b6871000f61f0d4002042918400426d82cc008bb745580133dc4a10029be91220058cf320c00c2d1e39001963c06b00369d80b80079f5913c01008501c802461a8240053d7402a00bba6b02c0193786028039708402008daf80000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c227803907 := Machine.checkedFixedChild ShortPi.inclusive d227803907 227803907

private theorem h227803907_0 : allOK c227803907 30 0 = true := by decide +kernel
private theorem h227803907_1 : allOK c227803907 17 30 = true := by decide +kernel
private theorem h227803907_2 : allOK c227803907 22 47 = true := by decide +kernel
private theorem h227803907_3 : allOK c227803907 23 69 = true := by decide +kernel
private theorem h227803907_4 : allOK c227803907 23 92 = true := by decide +kernel
private theorem h227803907_5 : allOK c227803907 22 115 = true := by decide +kernel
private theorem h227803907_6 : allOK c227803907 21 137 = true := by decide +kernel
private theorem h227803907_7 : allOK c227803907 19 158 = true := by decide +kernel
private theorem h227803907_8 : allOK c227803907 512 177 = true := by decide +kernel
private theorem h227803907_9 : allOK c227803907 512 689 = true := by decide +kernel
private theorem h227803907_10 : allOK c227803907 512 1201 = true := by decide +kernel
private theorem h227803907_11 : allOK c227803907 45 1713 = true := by decide +kernel

private theorem ranked_227803907 : prime 12528435 = 227803907 :=
  rank_from_short_cells d227803907 1758 227803907 12528435 (CommonPrimeTest.certify 227803907 (by decide +kernel)) (by decide +kernel)
    (joinOK 137 1621 0 (joinOK 69 68 0 (joinOK 30 39 0 h227803907_0 (joinOK 17 22 30 h227803907_1 h227803907_2)) (joinOK 23 45 69 h227803907_3 (joinOK 23 22 92 h227803907_4 h227803907_5))) (joinOK 552 1069 137 (joinOK 21 531 137 h227803907_6 (joinOK 19 512 158 h227803907_7 h227803907_8)) (joinOK 512 557 689 h227803907_9 (joinOK 512 45 1201 h227803907_10 h227803907_11)))) (by decide +kernel)

private def d258678281 (j : ℕ) : ℕ :=
  (0x1d8000458f3ac0008b4a75000117bce900023151d0000464139c0008e567300011ec4e5000242e1c800048bb38c00091b871000124c8ea00024bf9d200049b93a000094c87380012b50e600025969ca0004b8b390000985671800132a0e200026a21c20004d643800009d8e6f80013cecde00027cf9ba000501c370000a0fc6d80014398da00028929b2000514b360000a3146b80014b74d600029a21aa000536b350000a8526980015140d20002a8e1b6000558b368000ab606c800159c8d80002b519ae000571e358000aee66a80016190d40002c701a60005982348000b40a6880016a3cd00002d7619e0005c30338000b97c6680017500cc0002ed21960005e5b328000be9e6480018050c8000304198e0006275318000c5b86280018c28c400031bb98600064e7308000cab0608001964cc000032ff97e000679d2f8000d1725e8001a3f0bc00034be17600069b6314000d5ec620001acecc3000365b1840006e06304000dfae600001c184bf00038bb17c00072052f4000e5be5e0001d008bb0003a4d974000757e2e4000ecd65c0001de78b70003c8d1840007a64304000f7e4600001f528bf0003f2797c0007f032f400102425e00020618bb000415097400083c32e400108e85c00021350b7000436196c000893a2d4001136e6080022a54c000045f997e0008d542f80011bc05e80023db0bc000487017600093652e800129fe5c80025680b80004ba716e00098ff2d800137ec5a80027780b400051b5966000a4552c800150c6588002aaacbe000562d97a000af852f000162985d8002d240ba0005ccc972000bb992e000179c25b8002fbb8b6000616e16a000c6062d000190da5980032ee0b2000669b180000d2c02fc001a8ca5f000368dcbd0006fa3178000e23c2ec001cf865d0003b0e8b900077ce970000f44e2dc001f2865b0003ff48b500082a0168001094f2cc002178459000453e4c10008d9898000129392fc0025cca5f0004c678bd0009b8197800147a82ec002aa085d00056434b9000afe51920016965320002dbb0648005e0b4c8000c18618e0018e8536800342ea6c80069cdcd8000da579b2001bed13ac0038a7c7500074010e9000f6d41fc0020ef83f40042f207e000898911000117aa2220025240440004b990890009d84116001489ca2a002a6094b000589ea97000b9a192d0017aed26000332b54c800689ee99800dc8251c001ca8a2200040f8e3f40087e767800117690dd00249f99a0004b6a8310009e9d25a8015d7d4a8002f64c12a0064d4f24000dd3003f801cd3e474003e0370c2008a7b413c01234841c8029500c24005f34682a00d517702c01ca27602804139700200a0e2e8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c258678281 := Machine.checkedFixedChild ShortPi.inclusive d258678281 258678281

private theorem h258678281_0 : allOK c258678281 30 0 = true := by decide +kernel
private theorem h258678281_1 : allOK c258678281 15 30 = true := by decide +kernel
private theorem h258678281_2 : allOK c258678281 21 45 = true := by decide +kernel
private theorem h258678281_3 : allOK c258678281 22 66 = true := by decide +kernel
private theorem h258678281_4 : allOK c258678281 22 88 = true := by decide +kernel
private theorem h258678281_5 : allOK c258678281 21 110 = true := by decide +kernel
private theorem h258678281_6 : allOK c258678281 21 131 = true := by decide +kernel
private theorem h258678281_7 : allOK c258678281 19 152 = true := by decide +kernel
private theorem h258678281_8 : allOK c258678281 18 171 = true := by decide +kernel
private theorem h258678281_9 : allOK c258678281 411 189 = true := by decide +kernel
private theorem h258678281_10 : allOK c258678281 512 600 = true := by decide +kernel
private theorem h258678281_11 : allOK c258678281 512 1112 = true := by decide +kernel
private theorem h258678281_12 : allOK c258678281 242 1624 = true := by decide +kernel

private theorem ranked_258678281 : prime 14127728 = 258678281 :=
  rank_from_short_cells d258678281 1866 258678281 14127728 (CommonPrimeTest.certify 258678281 (by decide +kernel)) (by decide +kernel)
    (joinOK 131 1735 0 (joinOK 66 65 0 (joinOK 30 36 0 h258678281_0 (joinOK 15 21 30 h258678281_1 h258678281_2)) (joinOK 22 43 66 h258678281_3 (joinOK 22 21 88 h258678281_4 h258678281_5))) (joinOK 58 1677 131 (joinOK 21 37 131 h258678281_6 (joinOK 19 18 152 h258678281_7 h258678281_8)) (joinOK 923 754 189 (joinOK 411 512 189 h258678281_9 h258678281_10) (joinOK 512 242 1112 h258678281_11 h258678281_12)))) (by decide +kernel)

/-- The 86 positive indices from the accepted finite reduction. -/
theorem solution86 : OMA.R_oeis_a257926_R1.H1 := by
  intro n hn hm
  interval_cases n
  · refine ⟨6, 2, 3, by decide, by decide, by decide, ?_⟩
    change prime 6 + 2 = prime 2 * prime 3
    rw [ranked_13, ranked_3, ranked_5]
  · refine ⟨4, 1, 2, by decide, by decide, by decide, ?_⟩
    change prime 8 + 2 = prime 2 * prime 4
    rw [ranked_19, ranked_3, ranked_7]
  · refine ⟨10, 1, 3, by decide, by decide, by decide, ?_⟩
    change prime 30 + 2 = prime 3 * prime 9
    rw [ranked_113, ranked_5, ranked_23]
  · refine ⟨8, 1, 2, by decide, by decide, by decide, ?_⟩
    change prime 32 + 2 = prime 4 * prime 8
    rw [ranked_131, ranked_7, ranked_19]
  · refine ⟨451, 4, 12, by decide, by decide, by decide, ?_⟩
    change prime 2255 + 2 = prime 20 * prime 60
    rw [ranked_19949, ranked_71, ranked_281]
  · refine ⟨426, 2, 19, by decide, by decide, by decide, ?_⟩
    change prime 2556 + 2 = prime 12 * prime 114
    rw [ranked_22901, ranked_37, ranked_619]
  · refine ⟨622, 4, 11, by decide, by decide, by decide, ?_⟩
    change prime 4354 + 2 = prime 28 * prime 77
    rw [ranked_41621, ranked_107, ranked_389]
  · refine ⟨175, 3, 4, by decide, by decide, by decide, ?_⟩
    change prime 1400 + 2 = prime 24 * prime 32
    rw [ranked_11657, ranked_89, ranked_131]
  · refine ⟨1424, 1, 87, by decide, by decide, by decide, ?_⟩
    change prime 12816 + 2 = prime 9 * prime 783
    rw [ranked_137699, ranked_23, ranked_5987]
  · refine ⟨500, 4, 6, by decide, by decide, by decide, ?_⟩
    change prime 5000 + 2 = prime 40 * prime 60
    rw [ranked_48611, ranked_173, ranked_281]
  · refine ⟨33, 1, 2, by decide, by decide, by decide, ?_⟩
    change prime 363 + 2 = prime 11 * prime 22
    rw [ranked_2447, ranked_31, ranked_79]
  · refine ⟨703, 1, 29, by decide, by decide, by decide, ?_⟩
    change prime 8436 + 2 = prime 12 * prime 348
    rw [ranked_86837, ranked_37, ranked_2347]
  · refine ⟨1761, 4, 14, by decide, by decide, by decide, ?_⟩
    change prime 22893 + 2 = prime 52 * prime 182
    rw [ranked_260747, ranked_239, ranked_1091]
  · refine ⟨4428, 2, 66, by decide, by decide, by decide, ?_⟩
    change prime 61992 + 2 = prime 28 * prime 924
    rw [ranked_773501, ranked_107, ranked_7229]
  · refine ⟨1563, 1, 50, by decide, by decide, by decide, ?_⟩
    change prime 23445 + 2 = prime 15 * prime 750
    rw [ranked_267569, ranked_47, ranked_5693]
  · refine ⟨959, 2, 13, by decide, by decide, by decide, ?_⟩
    change prime 15344 + 2 = prime 32 * prime 208
    rw [ranked_168071, ranked_131, ranked_1283]
  · refine ⟨8147, 3, 59, by decide, by decide, by decide, ?_⟩
    change prime 138499 + 2 = prime 51 * prime 1003
    rw [ranked_1849319, ranked_233, ranked_7937]
  · refine ⟨7055, 2, 75, by decide, by decide, by decide, ?_⟩
    change prime 126990 + 2 = prime 36 * prime 1350
    rw [ranked_1683497, ranked_151, ranked_11149]
  · refine ⟨5948, 10, 11, by decide, by decide, by decide, ?_⟩
    change prime 113012 + 2 = prime 190 * prime 209
    rw [ranked_1483637, ranked_1151, ranked_1289]
  · refine ⟨250, 2, 3, by decide, by decide, by decide, ?_⟩
    change prime 5000 + 2 = prime 40 * prime 60
    rw [ranked_48611, ranked_173, ranked_281]
  · refine ⟨7517, 1, 151, by decide, by decide, by decide, ?_⟩
    change prime 157857 + 2 = prime 21 * prime 3171
    rw [ranked_2129627, ranked_73, ranked_29173]
  · refine ⟨12706, 1, 233, by decide, by decide, by decide, ?_⟩
    change prime 279532 + 2 = prime 22 * prime 5126
    rw [ranked_3944231, ranked_79, ranked_49927]
  · refine ⟨8405, 5, 25, by decide, by decide, by decide, ?_⟩
    change prime 193315 + 2 = prime 115 * prime 575
    rw [ranked_2650829, ranked_631, ranked_4201]
  · refine ⟨2948, 2, 23, by decide, by decide, by decide, ?_⟩
    change prime 70752 + 2 = prime 48 * prime 552
    rw [ranked_892667, ranked_223, ranked_4003]
  · refine ⟨2610, 2, 20, by decide, by decide, by decide, ?_⟩
    change prime 65250 + 2 = prime 50 * prime 500
    rw [ranked_817757, ranked_229, ranked_3571]
  · refine ⟨1949, 4, 7, by decide, by decide, by decide, ?_⟩
    change prime 50674 + 2 = prime 104 * prime 182
    rw [ranked_620777, ranked_569, ranked_1091]
  · refine ⟨10424, 4, 32, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨2214, 1, 33, by decide, by decide, by decide, ?_⟩
    change prime 61992 + 2 = prime 28 * prime 924
    rw [ranked_773501, ranked_107, ranked_7229]
  · refine ⟨6722, 2, 42, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨1963, 1, 28, by decide, by decide, by decide, ?_⟩
    change prime 58890 + 2 = prime 30 * prime 840
    rw [ranked_731447, ranked_113, ranked_6473]
  · refine ⟨3335, 3, 13, by decide, by decide, by decide, ?_⟩
    change prime 103385 + 2 = prime 93 * prime 403
    rw [ranked_1347527, ranked_487, ranked_2767]
  · refine ⟨16382, 1, 187, by decide, by decide, by decide, ?_⟩
    change prime 524224 + 2 = prime 32 * prime 5984
    rw [ranked_7752971, ranked_131, ranked_59183]
  · refine ⟨15687, 5, 30, by decide, by decide, by decide, ?_⟩
    change prime 517671 + 2 = prime 165 * prime 990
    rw [ranked_7648931, ranked_977, ranked_7829]
  · refine ⟨17591, 7, 23, by decide, by decide, by decide, ?_⟩
    change prime 598094 + 2 = prime 238 * prime 782
    rw [ranked_8929631, ranked_1493, ranked_5981]
  · refine ⟨15073, 1, 153, by decide, by decide, by decide, ?_⟩
    change prime 527555 + 2 = prime 35 * prime 5355
    rw [ranked_7806257, ranked_149, ranked_52391]
  · refine ⟨7818, 3, 24, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨32202, 1, 303, by decide, by decide, by decide, ?_⟩
    change prime 1191474 + 2 = prime 37 * prime 11211
    rw [ranked_18671537, ranked_157, ranked_118927]
  · refine ⟨31169, 11, 22, by decide, by decide, by decide, ?_⟩
    change prime 1184422 + 2 = prime 418 * prime 836
    rw [ranked_18554747, ranked_2887, ranked_6427]
  · refine ⟨2248, 3, 7, by decide, by decide, by decide, ?_⟩
    change prime 87672 + 2 = prime 117 * prime 273
    rw [ranked_1127177, ranked_643, ranked_1753]
  · refine ⟨14899, 3, 40, by decide, by decide, by decide, ?_⟩
    change prime 595960 + 2 = prime 120 * prime 1600
    rw [ranked_8895839, ranked_659, ranked_13499]
  · refine ⟨69955, 1, 569, by decide, by decide, by decide, ?_⟩
    change prime 2868155 + 2 = prime 41 * prime 23329
    rw [ranked_47645681, ranked_179, ranked_266177]
  · refine ⟨7580, 3, 20, by decide, by decide, by decide, ?_⟩
    change prime 318360 + 2 = prime 126 * prime 840
    rw [ranked_4537571, ranked_701, ranked_6473]
  · refine ⟨2393, 1, 21, by decide, by decide, by decide, ?_⟩
    change prime 102899 + 2 = prime 43 * prime 903
    rw [ranked_1340627, ranked_191, ranked_7019]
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
  · refine ⟨3630, 1, 27, by decide, by decide, by decide, ?_⟩
    change prime 174240 + 2 = prime 48 * prime 1296
    rw [ranked_2369819, ranked_223, ranked_10627]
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
