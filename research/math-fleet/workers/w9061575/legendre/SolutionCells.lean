import CellRank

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
  (0x1a00001e703000003f205800008d80a000014401200002d502000006140480000df808000022b00e00004d00180000cbe018000208c0100004d50000000000 >>> (39*j)) % 549755813888
private def c219187 := Machine.checkedChild cellPi d219187 219187

private theorem h219187_0 : allOK c219187 86 0 = true := by decide +kernel

private theorem ranked_219187 : prime 19544 = 219187 :=
  rank_from_cells d219187 86 219187 19544 (by decide +kernel) (by decide +kernel)
    h219187_0 (by decide +kernel)

private def d260747 (j : ℕ) : ℕ :=
  (0xe000010501a000023d03000004a20580000a6c0c0000180816000035e028000074804800010ac0b000029381400005ba0180000f2a01800026c00100005bf8000000000 >>> (39*j)) % 549755813888
private def c260747 := Machine.checkedChild cellPi d260747 260747

private theorem h260747_0 : allOK c260747 92 0 = true := by decide +kernel

private theorem ranked_260747 : prime 22893 = 260747 :=
  rank_from_cells d260747 92 260747 22893 (by decide +kernel) (by decide +kernel)
    h260747_0 (by decide +kernel)

private def d266177 (j : ℕ) : ℕ :=
  (0xe000010a01a000024703000004bc0580000aac0c0000188816000036f028000076c04800011000b00002a101400005da0180000f7601800027880100005de8000000000 >>> (39*j)) % 549755813888
private def c266177 := Machine.checkedChild cellPi d266177 266177

private theorem h266177_0 : allOK c266177 92 0 = true := by decide +kernel

private theorem ranked_266177 : prime 23329 = 266177 :=
  rank_from_cells d266177 92 266177 23329 (by decide +kernel) (by decide +kernel)
    h266177_0 (by decide +kernel)

private def d267569 (j : ℕ) : ℕ :=
  (0xe000010a81a000024803000004c40580000ab80c000018a8160000375028000077404800011140b00002a581400005e30180000f9001800027b40100005e70000000000 >>> (39*j)) % 549755813888
private def c267569 := Machine.checkedChild cellPi d267569 267569

private theorem h267569_0 : allOK c267569 92 0 = true := by decide +kernel

private theorem ranked_267569 : prime 23445 = 267569 :=
  rank_from_cells d267569 92 267569 23445 (by decide +kernel) (by decide +kernel)
    h267569_0 (by decide +kernel)

private def d304009 (j : ℕ) : ℕ :=
  (0xe000012b81a000029203000005600680000c240c00001c081600003f1028000087604800013640b000030401400006b401800011ae0180002d280100006b30000000000 >>> (39*j)) % 549755813888
private def c304009 := Machine.checkedChild cellPi d304009 304009

private theorem h304009_0 : allOK c304009 96 0 = true := by decide +kernel

private theorem ranked_304009 : prime 26322 = 304009 :=
  rank_from_cells d304009 96 304009 26322 (by decide +kernel) (by decide +kernel)
    h304009_0 (by decide +kernel)

private def d412589 (j : ℕ) : ℕ :=
  (0x4800005aa0880000bb410000018f01e0000375038000074a068000107c0f000026001c000055b0340000b8e0600001a780b000041a014000091701800017fc0180003d400100009180000000000 >>> (39*j)) % 549755813888
private def c412589 := Machine.checkedChild cellPi d412589 412589

private theorem h412589_0 : allOK c412589 111 0 = true := by decide +kernel

private theorem ranked_412589 : prime 34816 = 412589 :=
  rank_from_cells d412589 111 412589 34816 (by decide +kernel) (by decide +kernel)
    h412589_0 (by decide +kernel)

private def d620777 (j : ℕ) : ℕ :=
  (0xa80000da81400001cf82600003d2054000084e0a0000115013000025182400005310440000aea08000018cc0f000039981c0000815034000117608000027f80f000062e8140000db1018000241c0180005c20010000dae0000000000 >>> (39*j)) % 549755813888
private def c620777 := Machine.checkedChild cellPi d620777 620777

private theorem h620777_0 : allOK c620777 133 0 = true := by decide +kernel

private theorem ranked_620777 : prime 50674 = 620777 :=
  rank_from_cells d620777 133 620777 50674 (by decide +kernel) (by decide +kernel)
    h620777_0 (by decide +kernel)

private def d645083 (j : ℕ) : ℕ :=
  (0xa80000e241400001e302600003f605400008a40a000011f813000026982400005630440000b5808000019d80f00003be01c000086a044000122c08000029880f000066c8140000e3901800025800180005fc4010000e370000000000 >>> (39*j)) % 549755813888
private def c645083 := Machine.checkedChild cellPi d645083 645083

private theorem h645083_0 : allOK c645083 134 0 = true := by decide +kernel

private theorem ranked_645083 : prime 52456 = 645083 :=
  rank_from_cells d645083 134 645083 52456 (by decide +kernel) (by decide +kernel)
    h645083_0 (by decide +kernel)

private def d666529 (j : ℕ) : ℕ :=
  (0xa80000e7c1400001f002c000041605400008ea0a0000128c13000027e82400005910440000bb80800001ab40f00003de02400008b404400012c80800002aec0f00006a38140000eb301800026be01800062f0010000eaf8000000000 >>> (39*j)) % 549755813888
private def c666529 := Machine.checkedChild cellPi d666529 666529

private theorem h666529_0 : allOK c666529 136 0 = true := by decide +kernel

private theorem ranked_666529 : prime 54060 = 666529 :=
  rank_from_cells d666529 136 666529 54060 (by decide +kernel) (by decide +kernel)
    h666529_0 (by decide +kernel)

private def d731447 (j : ℕ) : ℕ :=
  (0xa80000fc017000021d82c000047b05400009c60a0000145c1300002bb824000061b0440000cde0800001d54130000440824000098e044000149e0800002f140f000074981400010200180002a840180006ca001000101e8000000000 >>> (39*j)) % 549755813888
private def c731447 := Machine.checkedChild cellPi d731447 731447

private theorem h731447_0 : allOK c731447 142 0 = true := by decide +kernel

private theorem ranked_731447 : prime 58890 = 731447 :=
  rank_from_cells d731447 142 731447 58890 (by decide +kernel) (by decide +kernel)
    h731447_0 (by decide +kernel)

private def d773501 (j : ℕ) : ℕ :=
  (0x5800007ae0c0000109817000023b82c00004bc0540000a500a000015841300002e282400006760440000da00800001f0813000047f8240000a1c04400015ce08000031e00f00007b401400011110180002cf201800072d801000110c0000000000 >>> (39*j)) % 549755813888
private def c773501 := Machine.checkedChild cellPi d773501 773501

private theorem h773501_0 : allOK c773501 146 0 = true := by decide +kernel

private theorem ranked_773501 : prime 61992 = 773501 :=
  rank_from_cells d773501 146 773501 61992 (by decide +kernel) (by decide +kernel)
    h773501_0 (by decide +kernel)

private def d817757 (j : ℕ) : ℕ :=
  (0x64000080e0c0000118417000025d02c00005000540000ae60a000016b013000030c82400006d40440000e680a000020e81300004c18240000aae044000171208000034b80f0000825814000120a0180002f8401800079780100012050000000000 >>> (39*j)) % 549755813888
private def c817757 := Machine.checkedChild cellPi d817757 817757

private theorem h817757_0 : allOK c817757 149 0 = true := by decide +kernel

private theorem ranked_817757 : prime 65250 = 817757 :=
  rank_from_cells d817757 149 817757 65250 (by decide +kernel) (by decide +kernel)
    h817757_0 (by decide +kernel)

private def d892667 (j : ℕ) : ℕ :=
  (0x6400008ba0c0000130817000029102c000056d0540000bda0a000018c413000035602400007740440000fb80a000023f01300005308240000bb1044000193808000039a80f00008e501400013af01800033e001800084800100013ab0000000000 >>> (39*j)) % 549755813888
private def c892667 := Machine.checkedChild cellPi d892667 892667

private theorem h892667_0 : allOK c892667 155 0 = true := by decide +kernel

private theorem ranked_892667 : prime 70752 = 892667 :=
  rank_from_cells d892667 155 892667 70752 (by decide +kernel) (by decide +kernel)
    h892667_0 (by decide +kernel)

private def d1127177 (j : ℕ) : ℕ :=
  (0x1b000028c83400005350640000ada0c000017cc17000033582c00006cd0640000f000c00001f4c17000043682c000097605400013ec0a00002d6c13000069682e0000ecc0580001fe80a800048c40f0000b3c01400018dc018000417a018000a7580100018d78000000000 >>> (39*j)) % 549755813888
private def c1127177 := Machine.checkedChild cellPi d1127177 1127177

private theorem h1127177_0 : allOK c1127177 173 0 = true := by decide +kernel

private theorem ranked_1127177 : prime 87672 = 1127177 :=
  rank_from_cells d1127177 173 1127177 87672 (by decide +kernel) (by decide +kernel)
    h1127177_0 (by decide +kernel)

private def d1340627 (j : ℕ) : ℕ :=
  (0x740000b480e0000170c1b000030003400006230640000cd00c00001c181b00003d1834000081906400011d40c0000253417000050602c0000b4305400017cc0a0000362c1800007d682e000119d05800025f40a800056ac0f0000d5b0140001d8f01c0004de2018000c710010001d8b8000000000 >>> (39*j)) % 549755813888
private def c1340627 := Machine.checkedChild cellPi d1340627 1340627

private theorem h1340627_0 : allOK c1340627 186 0 = true := by decide +kernel

private theorem ranked_1340627 : prime 102899 = 1340627 :=
  rank_from_cells d1340627 186 1340627 102899 (by decide +kernel) (by decide +kernel)
    h1340627_0 (by decide +kernel)

private def d1347527 (j : ℕ) : ℕ :=
  (0x3c00005780740000b540e0000172c1b0000303034000062b0640000ce40c00001c401b00003d7034000082606400011f20c0000255c17000050c82c0000b5205400017e80a0000367c1800007e382e00011b805800026260a8000571c0f0000d6c0140001db701c0004e4e018000c814010001db18000000000 >>> (39*j)) % 549755813888
private def c1347527 := Machine.checkedChild cellPi d1347527 1347527

private theorem h1347527_0 : allOK c1347527 186 0 = true := by decide +kernel

private theorem ranked_1347527 : prime 103385 = 1347527 :=
  rank_from_cells d1347527 186 1347527 103385 (by decide +kernel) (by decide +kernel)
    h1347527_0 (by decide +kernel)

private def d1483637 (j : ℕ) : ℕ :=
  (0x3c00005ff0740000c600e0000194c1b000034883400006bc0640000e260e00001f101b000043683400008f806400013b60c0000293c17000059082c0000c7f0540001a540c80003c1c1800008b002e00013850700002a120a80005fe00f0000ec781400020b801c0005634018000dc400100020b18000000000 >>> (39*j)) % 549755813888
private def c1483637 := Machine.checkedChild cellPi d1483637 1483637

private theorem h1483637_0 : allOK c1483637 194 0 = true := by decide +kernel

private theorem ranked_1483637 : prime 113012 = 1483637 :=
  rank_from_cells d1483637 194 1483637 113012 (by decide +kernel) (by decide +kernel)
    h1483637_0 (by decide +kernel)

private def d1683497 (j : ℕ) : ℕ :=
  (0x1f000030503c00006b90840000df41000001c881f00003b783c00007a00740000ff80e000023281b00004c60340000a2a06400016760c00002eec1700006530360000e2e0680001df00c800044381e00009e003a00016290700002fbc0a80006ce80f00010c5816000251c01c00061ce018000f9f80100025198000000000 >>> (39*j)) % 549755813888
private def c1683497 := Machine.checkedChild cellPi d1683497 1683497

private theorem h1683497_0 : allOK c1683497 206 0 = true := by decide +kernel

private theorem ranked_1683497 : prime 126990 = 1683497 :=
  rank_from_cells d1683497 206 1683497 126990 (by decide +kernel) (by decide +kernel)
    h1683497_0 (by decide +kernel)

private def d1849319 (j : ℕ) : ℕ :=
  (0x1f000034704400007540840000f321000001f141f000041103c000085f074000117e0e000026ac1b00005408340000b3606400018a60c000033881c00006f38360000f9b06800020f40c80004b241e0000add03a0001865070000347a0a8000778c10000126d81600028c401c0006b68018001128c0100028c08000000000 >>> (39*j)) % 549755813888
private def c1849319 := Machine.checkedChild cellPi d1849319 1849319

private theorem h1849319_0 : allOK c1849319 212 0 = true := by decide +kernel

private theorem ranked_1849319 : prime 138499 = 1849319 :=
  rank_from_cells d1849319 212 1849319 138499 (by decide +kernel) (by decide +kernel)
    h1849319_0 (by decide +kernel)

private def d2129627 (j : ℕ) : ℕ :=
  (0x1200001d0c2300003bb8440000858084000116010000023981f00004a803c0000997074000142c0e00002c901b000060d83e0000ceb0780001c700e80003b741c0000806036000120608000026040f800056a41e0000c8503a0001c140700003c720b000089b41100015370180002ef201c0007bb60180013c20010002eee0000000000 >>> (39*j)) % 549755813888
private def c2129627 := Machine.checkedChild cellPi d2129627 2129627

private theorem h2129627_0 : allOK c2129627 227 0 = true := by decide +kernel

private theorem ranked_2129627 : prime 157857 = 2129627 :=
  rank_from_cells d2129627 227 2129627 157857 (by decide +kernel) (by decide +kernel)
    h2129627_0 (by decide +kernel)

private def d2369819 (j : ℕ) : ℕ :=
  (0x940000f4a1200001ff423000041e044000093b084000134810000027a01f000052f03c0000aaa074000167a108000318c2000006bc03e0000e600780001fae0e800042501c00008f404200014120800002a5e0f8000608c1e0000df303c0001f43074000434a0b00009940110001799818000343b01c00089ae0180015fd80100034388000000000 >>> (39*j)) % 549755813888
private def c2369819 := Machine.checkedChild cellPi d2369819 2369819

private theorem h2369819_0 : allOK c2369819 237 0 = true := by decide +kernel

private theorem ranked_2369819 : prime 174240 = 2369819 :=
  rank_from_cells d2369819 237 2369819 174240 (by decide +kernel) (by decide +kernel)
    h2369819_0 (by decide +kernel)

private def d2650829 (j : ℕ) : ℕ :=
  (0x4c000085509400010e612000023682300004908440000a4e084000158a1000002c241f00005c90460000bed0880001922108000378020000078983e000101c090000237e1180004a54220000a0704200016810800002f820f80006c08260000f9b84a00022ff0740004b3c0b8000ab58120001a640180003a6d01c00099fa018001898c010003a6a8000000000 >>> (39*j)) % 549755813888
private def c2650829 := Machine.checkedChild cellPi d2650829 2650829

private theorem h2650829_0 : allOK c2650829 253 0 = true := by decide +kernel

private theorem ranked_2650829 : prime 193315 = 2650829 :=
  rank_from_cells d2650829 253 2650829 193315 (by decide +kernel) (by decide +kernel)
    h2650829_0 (by decide +kernel)

private def d2675039 (j : ℕ) : ℕ :=
  (0x4c0000866094000111412000023b823000049c8440000a6608400015b81000002c901f00005d78460000c0a088000195810800037f020000079b83e000104509000023d61180004b10220000a1e04200016b50800002fec0f80006d1c260000fc084a000234e0740004bee0b8000ace8120001aa28180003af601c0009b600180018d1c010003af38000000000 >>> (39*j)) % 549755813888
private def c2675039 := Machine.checkedChild cellPi d2675039 2675039

private theorem h2675039_0 : allOK c2675039 253 0 = true := by decide +kernel

private theorem ranked_2675039 : prime 194938 = 2675039 :=
  rank_from_cells d2675039 253 2675039 194938 (by decide +kernel) (by decide +kernel)
    h2675039_0 (by decide +kernel)

private def d3379289 (j : ℕ) : ℕ :=
  (0x14000026982700004e304c0000a7909400015461200002c942800005c684e0000d0d0980001b4812800038342400007600460000f36088000201613800046f02600009a584a00014a60900002d661180005f08220000cd58440001cc10a00003cae1380008a202700013eb04c0002ca40780005ff20c8000da601200021a40180004a7801c000c44e018001f5b4010004a780000000000 >>> (39*j)) % 549755813888
private def c3379289 := Machine.checkedChild cellPi d3379289 3379289

private theorem h3379289_0 : allOK c3379289 277 0 = true := by decide +kernel

private theorem ranked_3379289 : prime 242164 = 3379289 :=
  rank_from_cells d3379289 277 3379289 242164 (by decide +kernel) (by decide +kernel)
    h3379289_0 (by decide +kernel)

private def d3810269 (j : ℕ) : ℕ :=
  (0xa400014d01400002b082700005738560000bb50a800017dc148000321428000067d84e0000eb90980001ed21580003f6c2a0000853052000112f0a00002438138000503c260000ae704a000174609000033541180006b6c2a0000e7d85200020780a0000447a1400009bc42f000167c04e000324f0800006c2c0c8000f63c1200025ee81c00053f501c000dd5201800235b40100053f78000000000 >>> (39*j)) % 549755813888
private def c3810269 := Machine.checkedChild cellPi d3810269 3810269

private theorem h3810269_0 : allOK c3810269 292 0 = true := by decide +kernel

private theorem ranked_3810269 : prime 270664 = 3810269 :=
  rank_from_cells d3810269 292 3810269 270664 (by decide +kernel) (by decide +kernel)
    h3810269_0 (by decide +kernel)

private def d3944231 (j : ℕ) : ℕ :=
  (0xa400015661680002c702c00005a40560000c140a800018ac14800033c02800006b484e0000f3d0b00001fe015800041a02a000089e05200011c60a0000257a1380005304260000b4984a000181d090000352a1200006f242a0000f02852000219e0a400046ee180000a14830000174405000034180800006ffc0c8000fee814000274481c00056e901c000e520018002498c0100056eb8000000000 >>> (39*j)) % 549755813888
private def c3944231 := Machine.checkedChild cellPi d3944231 3944231

private theorem h3944231_0 : allOK c3944231 294 0 = true := by decide +kernel

private theorem ranked_3944231 : prime 279532 = 3944231 :=
  rank_from_cells d3944231 294 3944231 279532 (by decide +kernel) (by decide +kernel)
    h3944231_0 (by decide +kernel)

private def d3973691 (j : ℕ) : ℕ :=
  (0xa4000158c1680002cc42c00005ac8560000c2d0a800018d614800034282800006c404e0000f590b0000201415800042202a00008ad85200011ee0a000025c213800053a8260000b6084a0001850090000358a12000070102a0000f2105200021e10a40004776180000a288300001771850000347c08000070d60c800100b814000278e01c000579001c000e6d60180024df00100057910000000000 >>> (39*j)) % 549755813888
private def c3973691 := Machine.checkedChild cellPi d3973691 3973691

private theorem h3973691_0 : allOK c3973691 296 0 = true := by decide +kernel

private theorem ranked_3973691 : prime 281448 = 3973691 :=
  rank_from_cells d3973691 296 3973691 281448 (by decide +kernel) (by decide +kernel)
    h3973691_0 (by decide +kernel)

private def d4537571 (j : ℕ) : ℕ :=
  (0x3000005bd85e0000bbe0b8000186416800032a82c00006700560000dd80a80001c421480003b842e00007b785a00011830b000024ac1580004b9c2a00009ed85200014800a00002b381380005fa4260000d0605a0001bd70b00003d4815800080482b000114c06400026c00c400051ae188000b9b4310001ac98500003beb08400080c80c80012518140002d2a01c00063fc01c0010790018002a1b00100063fe0000000000 >>> (39*j)) % 549755813888
private def c4537571 := Machine.checkedChild cellPi d4537571 4537571

private theorem h4537571_0 : allOK c4537571 315 0 = true := by decide +kernel

private theorem ranked_4537571 : prime 318360 = 4537571 :=
  rank_from_cells d4537571 315 4537571 318360 (by decide +kernel) (by decide +kernel)
    h4537571_0 (by decide +kernel)

private def d6015017 (j : ℕ) : ℕ :=
  (0x660000dc20c80001bd618800039a436000077486a0000f4e0d00001fdc198000427832000087706200012480c000025501780004e982e0000a3705a000173c0b400030bc1980006474320000d370620001b490c0000398e1800007f7837000115a06c000250a0d4000519a1a8000aa983e00016ff87a00033820f00006c821e0000f6783600023820580004f6a08c000aa9e0e8001847c160003bdc81c000848901c0015d620180037d0401000848d0000000000 >>> (39*j)) % 549755813888
private def c6015017 := Machine.checkedChild cellPi d6015017 6015017

private theorem h6015017_0 : allOK c6015017 358 0 = true := by decide +kernel

private theorem ranked_6015017 : prime 413832 = 6015017 :=
  rank_from_cells d6015017 358 6015017 413832 (by decide +kernel) (by decide +kernel)
    h6015017_0 (by decide +kernel)

private def d6428957 (j : ℕ) : ℕ :=
  (0x3400006f70660000e9f0e00001d941b80003d403600007ee86a00010500d000021ee198000471032000090e862000137d0c000027d817800053fc2e0000aed06a00018e10d0000342c1980006b8c320000e200620001d320c00003d9a180000885437000128e86c00027a20fc00057401f8000b6783e000189a87a00037110f400074041e8001076c3600025f385800054de08c000b6640f80019f38160003ffa81c0008da301c0017578018003ba74010008dac0000000000 >>> (39*j)) % 549755813888
private def c6428957 := Machine.checkedChild cellPi d6428957 6428957

private theorem h6428957_0 : allOK c6428957 365 0 = true := by decide +kernel

private theorem ranked_6428957 : prime 440249 = 6428957 :=
  rank_from_cells d6428957 365 6428957 440249 (by decide +kernel) (by decide +kernel)
    h6428957_0 (by decide +kernel)

private def d7648931 (j : ℕ) : ℕ :=
  (0xf00001fa01d800040903a000082887200011320e000022e21b8000484436000096006a000134b0d000028361980005428320000ab8864000172e0c40002f6c1b80006430360000d0c86c0001da40d40003e1e1a000080403b00010db07400022d50e400049781c8000a2a44200016240820002f4b100000680e200000d96c3f0001d4f094000419812c0008a20208001399c380002d2306000064f209c000d8f40f8001ede0190004c1e81c000a88901c001bc520180046f9401000a88f0000000000 >>> (39*j)) % 549755813888
private def c7648931 := Machine.checkedChild cellPi d7648931 7648931

private theorem h7648931_0 : allOK c7648931 397 0 = true := by decide +kernel

private theorem ranked_7648931 : prime 517671 = 7648931 :=
  rank_from_cells d7648931 397 7648931 517671 (by decide +kernel) (by decide +kernel)
    h7648931_0 (by decide +kernel)

private def d7752971 (j : ℕ) : ℕ :=
  (0x7a0000fdc0f0000200a1d800041603a0000840872000116f0e0000234e1b8000493436000097e06a000138a0d000028c61980005540320000ae2864000177d0e000030161b80006588360000d3806c0001e0a0d40003efe1e000081fc3b0001118074000234d0e40004a80210000a4d84200016740820002fee1000006976200000dc7c3f0001db5098000427d12c0008bf22080013dc4380002dbf060000665409c000dbe00f8001f49c190004d2801c000aad401c001c2680180047f0001000aad98000000000 >>> (39*j)) % 549755813888
private def c7752971 := Machine.checkedChild cellPi d7752971 7752971

private theorem h7752971_0 : allOK c7752971 399 0 = true := by decide +kernel

private theorem ranked_7752971 : prime 524224 = 7752971 :=
  rank_from_cells d7752971 399 7752971 524224 (by decide +kernel) (by decide +kernel)
    h7752971_0 (by decide +kernel)

private def d7806257 (j : ℕ) : ℕ :=
  (0x7a0000ff60f0000203e1d800041b03a000084d872000118b0e000023841b800049a836000098f86a00013ac0d0000290c19800055e8320000af406400017a90e000030721b80006640360000d4c86c0001e3e0d40003f7a1e000082f43b0001138074000238b0e40004b08210000a60042000169f08200030451040006a34200000de103f0001ded09800042f112c0008cee2080013fec380002e10060000670809c000dd640f8001f818190004dae81c000ac0001c001c57c01800486e401000ac070000000000 >>> (39*j)) % 549755813888
private def c7806257 := Machine.checkedChild cellPi d7806257 7806257

private theorem h7806257_0 : allOK c7806257 401 0 = true := by decide +kernel

private theorem ranked_7806257 : prime 527555 = 7806257 :=
  rank_from_cells d7806257 401 7806257 527555 (by decide +kernel) (by decide +kernel)
    h7806257_0 (by decide +kernel)

private def d8895839 (j : ℕ) : ℕ :=
  (0x3e000088487a00011ff0f0000245c1d80004a2c3a000096387200013d10e0000283a1b80005384360000add86a00016620f00002ec01d800061e03a0000c7e8720001afd0e000037301c0000749c370000f2887c000228c0f400048821e000095883c00013a9888000289811000055b0218000bdb44300019d10840003714130000793c260000fd5c4d000222289a0004c52130000a0a62180016ca03a000347c86400075620a4000fc480f80023e5819000588501c000c40101c00204c001800528a801000c4098000000000 >>> (39*j)) % 549755813888
private def c8895839 := Machine.checkedChild cellPi d8895839 8895839

private theorem h8895839_0 : allOK c8895839 424 0 = true := by decide +kernel

private theorem ranked_8895839 : prime 595960 = 8895839 :=
  rank_from_cells d8895839 424 8895839 595960 (by decide +kernel) (by decide +kernel)
    h8895839_0 (by decide +kernel)

private def d8929631 (j : ℕ) : ℕ :=
  (0x3e000088d07a000120e0f0000247c1d80004a703a000096c87200013e40e000028601b800053e4360000ae886a00016790f00002ef01d800062483a0000c8a0720001b160e0000376a1c00007508370000f3907c00022ad0f400048c81e000096283c00013bb88800028bb1100005602218000be5c4300019e7084000374913000079b2260000fe584d000224309a0004c9c130000a1462180016dfc3a00034b106400075d90a4000fd3c0f800240881900058dc01c000c4c201c00206ba0180052dac01000c4c80000000000 >>> (39*j)) % 549755813888
private def c8929631 := Machine.checkedChild cellPi d8929631 8929631

private theorem h8929631_0 : allOK c8929631 424 0 = true := by decide +kernel

private theorem ranked_8929631 : prime 598094 = 8929631 :=
  rank_from_cells d8929631 424 8929631 598094 (by decide +kernel) (by decide +kernel)
    h8929631_0 (by decide +kernel)

private def d10416347 (j : ℕ) : ℕ :=
  (0x1f80004ab43e00009d387a00014d10f00002a181d800056383a0000aec08200017221000002efc1f800061a43e0000cb287a0001a310f000036a41e000072703b0000e998840001fa210400040c620000088b43f00011d2092000288e120000552c238000af9846000171608a0002fb2114000649c220000de944f0001e4b0a000040a41400008e3627800128ec4f00028030b8000596e144000bc28228001aae43c0003d7186e00089700b00012756128002a07c1900067a981c000e58401c0025d1c0180060a6c01000e58b0000000000 >>> (39*j)) % 549755813888
private def c10416347 := Machine.checkedChild cellPi d10416347 10416347

private theorem h10416347_0 : allOK c10416347 451 0 = true := by decide +kernel

private theorem ranked_10416347 : prime 690410 = 10416347 :=
  rank_from_cells d10416347 451 10416347 690410 (by decide +kernel) (by decide +kernel)
    h10416347_0 (by decide +kernel)

private def d13806887 (j : ℕ) : ℕ :=
  (0x1300002d002580005aac4a0000b9f09200017a41200002fba238000612c460000cd588c0001b3a114000372e220000714c430000e5f8940001e781240003de624000080e04700010d208e00022b513c000489227800098344e000136e89a0002a1b1300005634258000b6284b00017b90aa000360c15400071682b0000e9cc550001ebe8aa0003f8115000085fa2a000128506000028478c400055e6184000bcdc3000018a706100035168c40007698154000f96a29800235a046000516a87a000b6190c800187701280037b3419000896401c001303701c003221401800801bc0100130418000000000 >>> (39*j)) % 549755813888
private def c13806887 := Machine.checkedChild cellPi d13806887 13806887

private theorem h13806887_0 : allOK c13806887 512 0 = true := by decide +kernel
private theorem h13806887_1 : allOK c13806887 1 512 = true := by decide +kernel

private theorem ranked_13806887 : prime 898363 = 13806887 :=
  rank_from_cells d13806887 513 13806887 898363 (by decide +kernel) (by decide +kernel)
    (joinOK 512 1 0 h13806887_0 h13806887_1) (by decide +kernel)

private def d14310557 (j : ℕ) : ℕ :=
  (0x1300002e802580005dc44a0000bfe8920001868120000314e2380006490470000d4c08c0001c39134000393626000075404b0000ee38940001f8d124000403024000085b848000116e0a000023f81400004b3c2780009dd04e000142a89a0002baa1300005964260000bce84b000189c0ac000380f15c00075a22b0000f270560001fe58aa00041de1500008ae62b0001332c6300029c48c4000590d184000c3d430000198d86e00037088c40007aea16800102882980024a5446000546187a000bcc50c800195aa1280039bac190008e6601c0013b5301c0033f500180084c90010013b5b0000000000 >>> (39*j)) % 549755813888
private def c14310557 := Machine.checkedChild cellPi d14310557 14310557

private theorem h14310557_0 : allOK c14310557 512 0 = true := by decide +kernel
private theorem h14310557_1 : allOK c14310557 9 512 = true := by decide +kernel

private theorem ranked_14310557 : prime 928935 = 14310557 :=
  rank_from_cells d14310557 521 14310557 928935 (by decide +kernel) (by decide +kernel)
    (joinOK 512 9 0 h14310557_0 h14310557_1) (by decide +kernel)

private def d17534729 (j : ℕ) : ℕ :=
  (0x28000066fc4f0000d2a89c0001ae5154000380a2a00007118530000e860a40001d9a1440003bda2800007a244f00010300b0000226d15c00045d02b80008f605600012350aa00026b31500004eb8298000a3ec5200015630a40002c211440005c78280000c1e05900018c48b400035ae16c0006de42d0000e8405a0001e488b400044fe16c00090a42d00012a386400027308cc00050e6194000aaa2320001792865000334c0e20006d521d0000f02a3b0001f5647a000436f0d8000969e1840013ca42b0002ce384f0006760880000e7380c8001f1061280046bc419000ae7b81c001825e01c003faa401800a2b2c0100182690000000000 >>> (39*j)) % 549755813888
private def c17534729 := Machine.checkedChild cellPi d17534729 17534729

private theorem h17534729_0 : allOK c17534729 145 0 = true := by decide +kernel
private theorem h17534729_1 : allOK c17534729 424 145 = true := by decide +kernel

private theorem ranked_17534729 : prime 1123470 = 17534729 :=
  rank_from_cells d17534729 569 17534729 1123470 (by decide +kernel) (by decide +kernel)
    (joinOK 145 424 0 h17534729_0 h17534729_1) (by decide +kernel)

private def d18554747 (j : ℕ) : ℕ :=
  (0x2800006c644f0000dde0ac0001c631540003b142a0000776c530000f538a40001f441440003f44280000811859000111a0b2000246b16000049f02b800097d85600013478aa00028f2150000534c2a0000ad885300016a50a40002ebe16c00061e22d8000cd7c5b0001a400b800038d816c000746a2d8000f6285a000200f0b8000490a198000992a3400013bc06700029830cc00055b5194000b4b03300018f7072000364e8e600073be214000fe3644800212947a00047600dc0009f591900014f142c8002f8104f0006d5e080000f4ab0c80020df0148004ad9419000b8a201c00198d501c00435e801800ac29c0100198e38000000000 >>> (39*j)) % 549755813888
private def c18554747 := Machine.checkedChild cellPi d18554747 18554747

private theorem h18554747_0 : allOK c18554747 50 0 = true := by decide +kernel
private theorem h18554747_1 : allOK c18554747 512 50 = true := by decide +kernel
private theorem h18554747_2 : allOK c18554747 23 562 = true := by decide +kernel

private theorem ranked_18554747 : prime 1184422 = 18554747 :=
  rank_from_cells d18554747 585 18554747 1184422 (by decide +kernel) (by decide +kernel)
    (joinOK 50 535 0 h18554747_0 (joinOK 512 23 50 h18554747_1 h18554747_2)) (by decide +kernel)

private def d18671537 (j : ℕ) : ℕ :=
  (0x14400035662800006d0c570000df28ac0001c8f1540003b6e2a0000781c530000f698a40001f741440003fac28000081f45900011300b200024a41600004a662b800098cc5600013660aa000293215000053ca2a0000ae9c5300016c98a40002f0817000062842d8000cec05b0001a6b0b80003930170000752c2d8000f7b45a00020448b8000497e1a40009a263400013dc86700029c58cc0005640194000b5d633000192087200036a20e60007476214000ffda44800215e87a00047d48dc000a05b190001512c2c8002fcc04f0006e0f080000f6370c80021136148004b52019000b9ca01c0019b6a01c0043ca801800ad3ec010019b760000000000 >>> (39*j)) % 549755813888
private def c18671537 := Machine.checkedChild cellPi d18671537 18671537

private theorem h18671537_0 : allOK c18671537 50 0 = true := by decide +kernel
private theorem h18671537_1 : allOK c18671537 512 50 = true := by decide +kernel
private theorem h18671537_2 : allOK c18671537 23 562 = true := by decide +kernel

private theorem ranked_18671537 : prime 1191474 = 18671537 :=
  rank_from_cells d18671537 585 18671537 1191474 (by decide +kernel) (by decide +kernel)
    (joinOK 50 535 0 h18671537_0 (joinOK 512 23 50 h18671537_1 h18671537_2)) (by decide +kernel)

private def d20305541 (j : ℕ) : ℕ :=
  (0xb40001ca616400039b22c000075ec570000f158ac0001ee915800040642a800082105d00010b50b8000221116c00044fa2d80008ce85a00012b50b200027db16000050ee2b8000a6045600015160ac0002ccc1540005b322f0000be185e00018d00bc000334317c0006b542f0000e11c5e0001cc48ba0003e4a1700007fa82e00010e005d00023290d400050091a4000a7ee3400015a20670002d7b8cc0005de519c000c6003a8001b578790003b7790c0007eba228001166244800244d87c0004e198e6000ae6319c0016ea02e00033f784f00077ad8800010bb90d80023f741480051ea019000ca0c81c001bf7101c0049b9601800bc68801001bf778000000000 >>> (39*j)) % 549755813888
private def c20305541 := Machine.checkedChild cellPi d20305541 20305541

private theorem h20305541_0 : allOK c20305541 48 0 = true := by decide +kernel
private theorem h20305541_1 : allOK c20305541 512 48 = true := by decide +kernel
private theorem h20305541_2 : allOK c20305541 45 560 = true := by decide +kernel

private theorem ranked_20305541 : prime 1288737 = 20305541 :=
  rank_from_cells d20305541 605 20305541 1288737 (by decide +kernel) (by decide +kernel)
    (joinOK 48 557 0 h20305541_0 (joinOK 512 45 48 h20305541_1 h20305541_2)) (by decide +kernel)

private def d25860797 (j : ℕ) : ℕ :=
  (0xd000021361a000044a23380008a4066000118e8ca00023e4190000486c31800094346200012fd8c200026f7184000514c300000a4745f000152a8bc0002b3817400057902e0000b30c6600017c80d000032b819c0006716330000d3ac650001ae78ca000393f1900007480318000f300630001fbe0c4000418d18c00089403800011fe06f00024ca8dc0004fbf1b4000a350360001591c6b0002cf40f600066591f0000d6a43f0001ba3c8b0003a1e11400077f0238000fcc04680022e58910004bd6142000a19729400162c24c0002e3dc8900063758f8000de091b4001d2cc318004229c53000986209000154f10e8002dcde148006852019001015581c00239d801c005de5201800eff400100239e28000000000 >>> (39*j)) % 549755813888
private def c25860797 := Machine.checkedChild cellPi d25860797 25860797

private theorem h25860797_0 : allOK c25860797 42 0 = true := by decide +kernel
private theorem h25860797_1 : allOK c25860797 512 42 = true := by decide +kernel
private theorem h25860797_2 : allOK c25860797 120 554 = true := by decide +kernel

private theorem ranked_25860797 : prime 1616355 = 25860797 :=
  rank_from_cells d25860797 674 25860797 1616355 (by decide +kernel) (by decide +kernel)
    (joinOK 42 632 0 h25860797_0 (joinOK 512 120 42 h25860797_1 h25860797_2)) (by decide +kernel)

private def d26347247 (j : ℕ) : ℕ :=
  (0xd200021c71a000045e03380008cc86600011dc8ca000248719000049b231800096e06200013580c200027aa18400052ca300000a7845f000158c0bc0002c001740005932330000b6686700018398d000033ab19c0006900338000d7d0660001b720ca0003a4b19000076c0318000f7c46300020568c800042cd1b80008bce38000125706f00025830dc00051421b4000a6663600015fc06d0002dd20f600068521fc000daba3f0001c2b88b0003b3b91e0007a32238001019247800238cc910004d49142000a49d2a000169704d0002f1c08c00065590f8000e2321c0001db963180043690530009b410900015b5a0e8002eaa8148006a48c19001062c01c002449001c005fa9001800f477401002449c0000000000 >>> (39*j)) % 549755813888
private def c26347247 := Machine.checkedChild cellPi d26347247 26347247

private theorem h26347247_0 : allOK c26347247 41 0 = true := by decide +kernel
private theorem h26347247_1 : allOK c26347247 512 41 = true := by decide +kernel
private theorem h26347247_2 : allOK c26347247 127 553 = true := by decide +kernel

private theorem ranked_26347247 : prime 1644797 = 26347247 :=
  rank_from_cells d26347247 680 26347247 1644797 (by decide +kernel) (by decide +kernel)
    (joinOK 41 639 0 h26347247_0 (joinOK 512 127 41 h26347247_1 h26347247_2)) (by decide +kernel)

private def d27785969 (j : ℕ) : ℕ :=
  (0x6a00010fe0d200023811a0000496033800093f06600012c58ca000266d1900004d7e3180009ecc6300014560c400029bf184000571c300000b06c6a00016b60d20002e691a00005e18340000c06869000198b8d2000368a1a00006ed8338000e3ac660001cee0cc0003d911940007d74330001056070000221c0de00046761c400093a838000135e06f000279d0dc00055cb1b4000afb437000173607a000305c1000006e15234000e6d2488001dbc0900003e8091e00080ed2380010fc6490002580ca2000518814c000adaa2a80017d244e80031ae88c0006adc0fe000ee901c0001f582318004716857000a3b80980016e4b0e8003135c148007015c19001148001c002644101c0064e260180101d100100264510000000000 >>> (39*j)) % 549755813888
private def c27785969 := Machine.checkedChild cellPi d27785969 27785969

private theorem h27785969_0 : allOK c27785969 40 0 = true := by decide +kernel
private theorem h27785969_1 : allOK c27785969 512 40 = true := by decide +kernel
private theorem h27785969_2 : allOK c27785969 141 552 = true := by decide +kernel

private theorem ranked_27785969 : prime 1728980 = 27785969 :=
  rank_from_cells d27785969 693 27785969 1728980 (by decide +kernel) (by decide +kernel)
    (joinOK 40 653 0 h27785969_0 (joinOK 512 141 40 h27785969_1 h27785969_2)) (by decide +kernel)

private def d28361147 (j : ℕ) : ℕ :=
  (0x6a000114f0d200024331a00004ad233800096c46600013278ca00027231900004f0a320000a1d06300014bf0c40002a921ac00058f0358000b4046a00017318d20002f651a40006004350000c444690001a130d200037ab1a00007122338000e86c660001d8c0cc0003ede19400080003300010af47000022d00e400047f51c400096c83800013c886f00028708e000057911bc000b3623d80017b247a000316491c0007064248000ebb8488001e5a0900003fca11e00083a6240001157449000264a4a70005339952000b1432a800185004e80032b7c8c0006d160fe000f3781d0001ffdc31800488dc57000a71b89800175db0e800323b01480072698190011a3901c00270ec01c0066f9001801072700100270fd0000000000 >>> (39*j)) % 549755813888
private def c28361147 := Machine.checkedChild cellPi d28361147 28361147

private theorem h28361147_0 : allOK c28361147 39 0 = true := by decide +kernel
private theorem h28361147_1 : allOK c28361147 512 39 = true := by decide +kernel
private theorem h28361147_2 : allOK c28361147 149 551 = true := by decide +kernel

private theorem ranked_28361147 : prime 1762512 = 28361147 :=
  rank_from_cells d28361147 700 28361147 1762512 (by decide +kernel) (by decide +kernel)
    (joinOK 39 661 0 h28361147_0 (joinOK 512 149 39 h28361147_1 h28361147_2)) (by decide +kernel)

private def d30515897 (j : ℕ) : ℕ :=
  (0x1b000048be358000925c6a00012880d200026b81a4000500c340000a1886700014838cc00029fc19400054c6320000adb46e00016450da0002dc61b40005fb4370000c1a06d00018ed8d800032f51ac0006744358000d3606a0001c130d40003bf51a400079f0340000fa5c670001fd60e600043a01c800089ce3a00011f787300025890e40004d971c4000a282380001550c710002b8d8fa0005e5c1f0000c14c3e800198947e00035319260007911248000fdd84880020b149200044b21220008db524c0012ab2540002938caa0005996976000bebd2bc001a29c4e800369088f000755e90c00105ee1d000226ba338004e0e45b000b3c709800192450e800360c2148007b194190012fa781c002a06901c006ecbe018011b25801002a0788000000000 >>> (39*j)) % 549755813888
private def c30515897 := Machine.checkedChild cellPi d30515897 30515897

private theorem h30515897_0 : allOK c30515897 38 0 = true := by decide +kernel
private theorem h30515897_1 : allOK c30515897 512 38 = true := by decide +kernel
private theorem h30515897_2 : allOK c30515897 175 550 = true := by decide +kernel

private theorem ranked_30515897 : prime 1887840 = 30515897 :=
  rank_from_cells d30515897 725 30515897 1887840 (by decide +kernel) (by decide +kernel)
    (joinOK 38 687 0 h30515897_0 (joinOK 512 175 38 h30515897_1 h30515897_2)) (by decide +kernel)

private def d30617891 (j : ℕ) : ℕ :=
  (0x1b000048f235800092c86a00012968d200026d41a40005050340000a2106700014920cc0002a191940005508320000ae3c6e00016598da0002dec1bc0005ff8370000c23c6d00019030d8000331d1ac0006792358000d4186a0001c2a8d40003c281a40007a58340000fb48690001fef0e600043d91d40008a483a0001207c7300025a78e40004dd91c4000a308380001562c710002bb60fa0005ead1f0000c2003e800199ec7e000355d926000797d248000febc4880020ccc9200044ee1220008e3224c0012bb654000295bcba00059e4976000bf5c2bc001a4044e80036bf48f00075bf90c00106d31d0002288c338004e5285b000b46189800193a00e800363a4148007b8281900130ab01c002a2ac01c006f2ae018011c17401002a2b88000000000 >>> (39*j)) % 549755813888
private def c30617891 := Machine.checkedChild cellPi d30617891 30617891

private theorem h30617891_0 : allOK c30617891 38 0 = true := by decide +kernel
private theorem h30617891_1 : allOK c30617891 512 38 = true := by decide +kernel
private theorem h30617891_2 : allOK c30617891 177 550 = true := by decide +kernel

private theorem ranked_30617891 : prime 1893825 = 30617891 :=
  rank_from_cells d30617891 727 30617891 1893825 (by decide +kernel) (by decide +kernel)
    (joinOK 38 689 0 h30617891_0 (joinOK 512 177 38 h30617891_1 h30617891_2)) (by decide +kernel)

private def d30824681 (j : ℕ) : ℕ :=
  (0x1b0000496835800093c46a00012b28d200027131a400050d8340000a3286700014b58cc0002a5f1940005586370000af606e000167e0da0002e3a1bc000609e370000c39c6d000192e0d800033751ac0006858358000d59c6a0001c5c0d40003c9a1a40007b24340000fcf46900020298e600044591d40008b383a0001225c7300025eb0e40004e5e1c4000a4283900015860710002c000fa0005f561f0000c34c3e80019cb88100035bf1260007a59248001007e48800210409200045651220008f2e24c0012dc85400029a40bc0005a7b976000c0a92bc001a6d44e800371e08f000768890c001089d1d00022c44338004eda85b000b59a09800196570e80036982148007c5741900132ba01c002a73701c006feaa018011e03001002a7470000000000 >>> (39*j)) % 549755813888
private def c30824681 := Machine.checkedChild cellPi d30824681 30824681

private theorem h30824681_0 : allOK c30824681 38 0 = true := by decide +kernel
private theorem h30824681_1 : allOK c30824681 512 38 = true := by decide +kernel
private theorem h30824681_2 : allOK c30824681 177 550 = true := by decide +kernel

private theorem ranked_30824681 : prime 1905840 = 30824681 :=
  rank_from_cells d30824681 727 30824681 1905840 (by decide +kernel) (by decide +kernel)
    (joinOK 38 689 0 h30824681_0 (joinOK 512 177 38 h30824681_1 h30824681_2)) (by decide +kernel)

private def d31998557 (j : ℕ) : ℕ :=
  (0xda00025851b00004c0635800098f86a00013590d400028781a400053c0340000a8ec6700015708e00002bf01c000058b4378000b6086f000175a8e00002ff21bc000644a370000caf46e0001a258da00035711b00006c5e358000ddac6a0001d780d80003ee21ac0007fd23a8001069c7400021630ec00047061d4000909c3a00012db87300027688e4000516a1c4000aa8039000166087e0002dba0fe00063131f8000cae6410001ac888f00037d49260007f0b2500010a4e49800224a095000481312800094b52900013966558002b3e0bc0005df2984000c8032bc001b7005000039374930007b0990c00112a81d0002416c3380051d8c5f000bc82098001a5cf0e80038abc1480081138190013e6b01c002c11601c00742e20180128e7401002c1258000000000 >>> (39*j)) % 549755813888
private def c31998557 := Machine.checkedChild cellPi d31998557 31998557

private theorem h31998557_0 : allOK c31998557 37 0 = true := by decide +kernel
private theorem h31998557_1 : allOK c31998557 512 37 = true := by decide +kernel
private theorem h31998557_2 : allOK c31998557 190 549 = true := by decide +kernel

private theorem ranked_31998557 : prime 1973720 = 31998557 :=
  rank_from_cells d31998557 739 31998557 1973720 (by decide +kernel) (by decide +kernel)
    (joinOK 37 702 0 h31998557_0 (joinOK 512 190 37 h31998557_1 h31998557_2)) (by decide +kernel)

private def d32609327 (j : ℕ) : ℕ :=
  (0xda00026341b00004d4a3580009b9c6a00013b00d400029301a4000553a340000ac0c7100015d78e20002cbb1c00005a5e378000b9787100017cb0e000030e31bc000661e378000cee06e0001aa30da000367c1b00006e6e358000e1d86b0001e0a8d8000401c1ac00082463a80010b787500022060ec00048671d400093703a000133b473000282b0e400053041cc000adda3f80016cdc7e0002e9a8fe00064fa200000cec0410001b51c8f00038eb92600081762500010f724980022f4495000497a14600097962980013f5c558002c12cc10005fbf984000cbda2c8001bf5a500003a4d0930007d6490c00117e41d00024c6e33800536885f000c01a098001add90e80039c1014800838b019001447d81c002ce8a01c0076660018012e91c01002ce9b0000000000 >>> (39*j)) % 549755813888
private def c32609327 := Machine.checkedChild cellPi d32609327 32609327

private theorem h32609327_0 : allOK c32609327 36 0 = true := by decide +kernel
private theorem h32609327_1 : allOK c32609327 512 36 = true := by decide +kernel
private theorem h32609327_2 : allOK c32609327 198 548 = true := by decide +kernel

private theorem ranked_32609327 : prime 2009095 = 32609327 :=
  rank_from_cells d32609327 746 32609327 2009095 (by decide +kernel) (by decide +kernel)
    (joinOK 36 710 0 h32609327_0 (joinOK 512 198 36 h32609327_1 h32609327_2)) (by decide +kernel)

private def d35409089 (j : ℕ) : ℕ :=
  (0x6f00013c98dc00029271b4000535c360000a7d86b00015420ea0002c811d40005c483a0000ba447500017aa8e800030871cc00061fc390000c8f47200019d00e200035071c00006ed2378000e07c6e0001cee8dc0003b301b40007806360000f58878000209d8f400045a41e40008da43c000123047700025010ec0004ec01d4000a06c3b00014e74750002bb61020005a41200000bd104080018cbc8200032ae1240006dcc250000e0e84a8001db14940003de09300008cc129800127325380026014ab0004fd8954000a4b32b00015b08610002fdecd400067fb98a000dd612d8001e5c6538003f4e49900088269140012fe01e00027eea378005a8e05f000d099098001d2c20e8003eb4c148008ed7419001605881c0030c3c01c008090001801488cc010030c4d8000000000 >>> (39*j)) % 549755813888
private def c35409089 := Machine.checkedChild cellPi d35409089 35409089

private theorem h35409089_0 : allOK c35409089 34 0 = true := by decide +kernel
private theorem h35409089_1 : allOK c35409089 512 34 = true := by decide +kernel
private theorem h35409089_2 : allOK c35409089 229 546 = true := by decide +kernel

private theorem ranked_35409089 : prime 2170320 = 35409089 :=
  rank_from_cells d35409089 775 35409089 2170320 (by decide +kernel) (by decide +kernel)
    (joinOK 34 741 0 h35409089_0 (joinOK 512 229 34 h35409089_1 h35409089_2)) (by decide +kernel)

private def d41601071 (j : ℕ) : ℕ :=
  (0x1f000057b03d8000b4607b00016f28f80002fd91ec00061063d0000c3887900018cb0f2000340b1e00006be03b8000d9dc760001bb48ec00038d51d400072e23a0000ebb0750001e450e80003e37204000822c40000107c87f00021fd8fc00045871f40008d0c3e000120f47b00026690f8000520c1ec000a6ee438001570c860002b9d90e0005cd4218000bd1c4380018a3089000337f12c0006a60268000dec04c8001d380980003bbc132000815026000108d24d00022f80aa00048df182000a5c13080015b5a608002cb54c70005df098c000c1bc358001980e6d00038440e00007a3a19e001042530c0023aae588004a5e09d0009fea92400164f2200002ee6a398006a6045f000f5088a200224530fc0049ac214800a7d101a0019df701e00394aa01c00970b6018018200c0100394c08000000000 >>> (39*j)) % 549755813888
private def c41601071 := Machine.checkedChild cellPi d41601071 41601071

private theorem h41601071_0 : allOK c41601071 31 0 = true := by decide +kernel
private theorem h41601071_1 : allOK c41601071 32 31 = true := by decide +kernel
private theorem h41601071_2 : allOK c41601071 512 63 = true := by decide +kernel
private theorem h41601071_3 : allOK c41601071 257 575 = true := by decide +kernel

private theorem ranked_41601071 : prime 2524962 = 41601071 :=
  rank_from_cells d41601071 832 41601071 2524962 (by decide +kernel) (by decide +kernel)
    (joinOK 63 769 0 (joinOK 31 32 0 h41601071_0 h41601071_1) (joinOK 512 257 63 h41601071_2 h41601071_3)) (by decide +kernel)

private def d45761069 (j : ℕ) : ℕ :=
  (0x410000b96c8100017929000002fa31fc0005fd63f0000c5407e000191c8fa00034621f00006a483d8000d6507a0001b2f0f400039191ec00076723d0000ef40790001e699060003e552080007e14420001030083000214510400044742040008f5e400001227c7f00025710fc0004c9c1f40009b5e3f00013e148a0002a509160005a70228000b7e645800179e08a000300c1340006644264000d0584e8001b2709c00038bc1360007539268000f5984d800202f89a00041cd15a0008e8a2b000123e4580002687cb20005046994000b6763240017e7a6c80031390dd000676d1b8000d54236c001c10c720003deb8e300086721ac0011e2031800273a05a80051c84a5000afe112c001888d21000339643980075000640010d860a20025b1e0fc00510aa14800b89941a001c75c81e003f05b01c00a626801801a89a401003f06d0000000000 >>> (39*j)) % 549755813888
private def c45761069 := Machine.checkedChild cellPi d45761069 45761069

private theorem h45761069_0 : allOK c45761069 30 0 = true := by decide +kernel
private theorem h45761069_1 : allOK c45761069 30 30 = true := by decide +kernel
private theorem h45761069_2 : allOK c45761069 512 60 = true := by decide +kernel
private theorem h45761069_3 : allOK c45761069 294 572 = true := by decide +kernel

private theorem ranked_45761069 : prime 2761542 = 45761069 :=
  rank_from_cells d45761069 866 45761069 2761542 (by decide +kernel) (by decide +kernel)
    (joinOK 60 806 0 (joinOK 30 30 0 h45761069_0 h45761069_1) (joinOK 512 294 60 h45761069_2 h45761069_3)) (by decide +kernel)

private def d47645681 (j : ℕ) : ℕ :=
  (0x20c0005e58410000c088810001871102000317b20000063923f8000ccf87e0001a148fa000367b1f00006e963e0000df047b0001c4c0f80003b582180007b1a428000f89c870001fa510c00040e221400083584200010db08300022a7904000475320400095464000012e8c8100026fc9000004fd11fc000a1f24580014b948a0002c1691a0005e2a23c000bf8a47000189c49b000321913e0006a87278000d9044e8001c4bc9c0003b2393a0007a26270000ffb84f000218a0ac000449496400094812c4001301e5980028224c4000539c1b6000be0f3700018e7a6f00033488dd0006bb09b8000de0f37c001d3a67c000407c0ea0008c001b200129eb3280028d745c80055258a5000b72012c00198b92100035b583980079d2464001189d0ac00273f40fc005461415000c03381a001da1e01e00419dd01c00acfe001801ba1600100419f50000000000 >>> (39*j)) % 549755813888
private def c47645681 := Machine.checkedChild cellPi d47645681 47645681

private theorem h47645681_0 : allOK c47645681 29 0 = true := by decide +kernel
private theorem h47645681_1 : allOK c47645681 29 29 = true := by decide +kernel
private theorem h47645681_2 : allOK c47645681 512 58 = true := by decide +kernel
private theorem h47645681_3 : allOK c47645681 312 570 = true := by decide +kernel

private theorem ranked_47645681 : prime 2868155 = 47645681 :=
  rank_from_cells d47645681 882 47645681 2868155 (by decide +kernel) (by decide +kernel)
    (joinOK 58 824 0 (joinOK 29 29 0 h47645681_0 h47645681_1) (joinOK 512 312 58 h47645681_2 h47645681_3)) (by decide +kernel)

private def d50816627 (j : ℕ) : ℕ :=
  (0x10a0003145210000641a418000cc708200019f7902000348620000069c03f8000d9cc7f0001bc390000039f41fc00075983f0000ed4c7d0001e199140003f2b224000833844000109408700021bf10c000454d2140008c1e4200011fec8300024fa9040004c1420c0009f6847800142f88e000299e91a000552c230000acce46800161e48e0002f0f13c0006495274000cc94508001a474a0000357813e00071c5278000e7cc4f8001e3789e0003f1d14000082642b800111285880023d24b0000493996a0009e8a318001448e628002ad68c9000593d1c0000cae337c001a91c6f00036b74e400072ee9c6000eced3e4001f2ee7f80044c94f000095581c00013db5338002b8ec5c8005ad04a9000c346134001b3de22000394563980081eb0690012b488ac0029dc60fc0059fe415000ccfd81b001f9af81e0045fc101c00b881001801d7824010045fd68000000000 >>> (39*j)) % 549755813888
private def c50816627 := Machine.checkedChild cellPi d50816627 50816627

private theorem h50816627_0 : allOK c50816627 28 0 = true := by decide +kernel
private theorem h50816627_1 : allOK c50816627 27 28 = true := by decide +kernel
private theorem h50816627_2 : allOK c50816627 512 55 = true := by decide +kernel
private theorem h50816627_3 : allOK c50816627 341 567 = true := by decide +kernel

private theorem ranked_50816627 : prime 3047172 = 50816627 :=
  rank_from_cells d50816627 908 50816627 3047172 (by decide +kernel) (by decide +kernel)
    (joinOK 55 853 0 (joinOK 28 27 0 h50816627_0 h50816627_1) (joinOK 512 341 55 h50816627_2 h50816627_3)) (by decide +kernel)

private def d65449247 (j : ℕ) : ℕ :=
  (0x8d0001d0d9180003aa725800077804c0000f2b4970001ead12c0003e4d2540007ec04a0001036893000210412400042f024400086cc48000116148f00023711200004a2623c00096aa47000130609a00026a51320005143268000a8fa4c800155ac980002b79138000594226c000b4a44d00017354a70002fb7956000623b2a8000cde0548001a164a800035d214e0006e35298000df7e538001c9c8a90003ce697200082312e000108e05c80022078bb000453e17a00093502f00012c1066800271b4d100051ac9a0000a8bb3440016148708002e538e20005eb11c8000ccdd39c001a372748003759ceb000733fa0a00105f241c00224c68480046989210009436a40001317b49800283048b800589b0ff000c04f1d8001991e35800381506280074eb4ba000fb6595000231292480049c0443800a74c06f001816b0ba0035e951040073e8616001080741c0028b4b81e005a22a01c00eda18018025f48001005a24b0000000000 >>> (39*j)) % 549755813888
private def c65449247 := Machine.checkedChild cellPi d65449247 65449247

private theorem h65449247_0 : allOK c65449247 26 0 = true := by decide +kernel
private theorem h65449247_1 : allOK c65449247 20 26 = true := by decide +kernel
private theorem h65449247_2 : allOK c65449247 26 46 = true := by decide +kernel
private theorem h65449247_3 : allOK c65449247 512 72 = true := by decide +kernel
private theorem h65449247_4 : allOK c65449247 428 584 = true := by decide +kernel

private theorem ranked_65449247 : prime 3865512 = 65449247 :=
  rank_from_cells d65449247 1012 65449247 3865512 (by decide +kernel) (by decide +kernel)
    (joinOK 46 966 0 (joinOK 26 20 0 h65449247_0 h65449247_1) (joinOK 26 940 46 h65449247_2 (joinOK 512 428 72 h65449247_3 h65449247_4))) (by decide +kernel)

private def d66613289 (j : ℕ) : ℕ :=
  (0x470000e7f0980001d8112e0003b9726400079784c0000f6c0970001f2992c0003f6125400080ea4a000107dc930002197124000440c24400089204800011ac48f000240e1200004b8327000099504d800135ac9a000275213600052ae268000abea4d80015b7c9a0002c3d1380005adf26c000b7e654000179ecac000309615600063fa2a8000d19e548001a904a800036d114e000702b2a0000e388538001d218a90003e0017200084902e80010d9e5e00022a60bb000468397a00095fa33800131706680027d00d1000532c1a4000abc238800167b4718002f2a8e500060611d0000d0a239c001aaf0760003859cff000755aa0a0010aa94280022e9a8f00047dc92100096d824600136eb4980028e788b8005a2b0ff000c3b59d8001a05d368003913a6480076fc8ba000ffd79500023b2025c004b0f443800aa43c6f00188470ba0036de71040075f88160010cb901c00296e101e005bbd501c00f1dbc018026a14801005bbf10000000000 >>> (39*j)) % 549755813888
private def c66613289 := Machine.checkedChild cellPi d66613289 66613289

private theorem h66613289_0 : allOK c66613289 25 0 = true := by decide +kernel
private theorem h66613289_1 : allOK c66613289 20 25 = true := by decide +kernel
private theorem h66613289_2 : allOK c66613289 26 45 = true := by decide +kernel
private theorem h66613289_3 : allOK c66613289 512 71 = true := by decide +kernel
private theorem h66613289_4 : allOK c66613289 436 583 = true := by decide +kernel

private theorem ranked_66613289 : prime 3930340 = 66613289 :=
  rank_from_cells d66613289 1019 66613289 3930340 (by decide +kernel) (by decide +kernel)
    (joinOK 45 974 0 (joinOK 25 20 0 h66613289_0 h66613289_1) (joinOK 26 948 45 h66613289_2 (joinOK 512 436 71 h66613289_3 h66613289_4))) (by decide +kernel)

private def d68536547 (j : ℕ) : ℕ :=
  (0x4c8000edf09b0001e499340003d2d2640007cb84c0000fd8497000200d12c0004128254000849e4a00010f4c93000228b12400045f42440008cf848000122b091000251193a0004da22700009dae4d80013e7c9a0002874136000551327c000b0da4f0001659c9d0002d899540005d852a4000bd3a56800184f0ac00031fe95600066fb2a8000d7b8548001b57caa000386115200073662a0000ea32538001dfd4b80003fd817c000887b2f400115a85e00023ae8be000489419e0009a563380013a666900028fd0d3000559a1a4000b0ce390001725c73000308b0e500063321d6000d6b43a8001b7828000039fecff00078c7a10001126447c0023ec09100049ef1280009b3fa4e0013fe54a4002a1668b8005cca103000c95f1d8001ac61378003ab7e648007a6acba001074195a0024b9e25c004d38e44000af2d06f00193998bc003873e104007960816001147b81c002aa0581e005e63401c00f8d74018027bed001005e6538000000000 >>> (39*j)) % 549755813888
private def c68536547 := Machine.checkedChild cellPi d68536547 68536547

private theorem h68536547_0 : allOK c68536547 25 0 = true := by decide +kernel
private theorem h68536547_1 : allOK c68536547 19 25 = true := by decide +kernel
private theorem h68536547_2 : allOK c68536547 25 44 = true := by decide +kernel
private theorem h68536547_3 : allOK c68536547 512 69 = true := by decide +kernel
private theorem h68536547_4 : allOK c68536547 452 581 = true := by decide +kernel

private theorem ranked_68536547 : prime 4037022 = 68536547 :=
  rank_from_cells d68536547 1033 68536547 4037022 (by decide +kernel) (by decide +kernel)
    (joinOK 44 989 0 (joinOK 25 19 0 h68536547_0 h68536547_1) (joinOK 25 964 44 h68536547_2 (joinOK 512 452 69 h68536547_3 h68536547_4))) (by decide +kernel)

private def d72430157 (j : ℕ) : ℕ :=
  (0x2740007a604e0000fa4c9b0001fe7934000406a26400083904c00010b3c9700021c992c00044bf2540008bce4a00011e0095000246792800049cc24c00094c64f800133109e000272793e0005201278000a6bc4e800150a09c0002ac014000059e52b4000baf65600017a04b0000302295e00062de2b8000c8345680019b68ac00034e61560006cde2b0000e3fc558001ce70ad0003ba79580007a1f2e8000f7d45c8001fb9cbf000438f982000905f30000125ac6880025b94d00004cbf1a8000a34f3540014c966a0002b5b4e40005a8f1d0000bb1139c00187a07500033598e900068e9a04000e311404001d0c2800003d541060007faba4800122174a80025fa6948004e2792b000a412a5400152304c0002c7ac8b800620d103000d4cc1e0001c4b238c003e0bc67000815e0bf001162895a0026cfb27000519b844000b91fc7b001aa860bc003ba8f1080080460168012430c1c002d0c501e0063c0001c0106fa001802a00e0010063c210000000000 >>> (39*j)) % 549755813888
private def c72430157 := Machine.checkedChild cellPi d72430157 72430157

private theorem h72430157_0 : allOK c72430157 25 0 = true := by decide +kernel
private theorem h72430157_1 : allOK c72430157 18 25 = true := by decide +kernel
private theorem h72430157_2 : allOK c72430157 24 43 = true := by decide +kernel
private theorem h72430157_3 : allOK c72430157 512 67 = true := by decide +kernel
private theorem h72430157_4 : allOK c72430157 476 579 = true := by decide +kernel

private theorem ranked_72430157 : prime 4252584 = 72430157 :=
  rank_from_cells d72430157 1055 72430157 4252584 (by decide +kernel) (by decide +kernel)
    (joinOK 43 1012 0 (joinOK 25 18 0 h72430157_0 h72430157_1) (joinOK 24 988 43 h72430157_2 (joinOK 512 476 67 h72430157_3 h72430157_4))) (by decide +kernel)

private def d86192441 (j : ℕ) : ℕ :=
  (0x144000442c284000898c50000116c09f0002300940000478f27c0008fea4f00012704aa000259d1520004bfb2a00009b3e5380013b9ca800027ec14e0005155298000a57a53800152c8a90002b2a150000579029c000b09e5a00016cb4b80002e8816e00061892d8000c6325a80019080b400032e216a0006b072d0000dea8598001c27cb5000396196800075ea308000eecc618001eb0cc20003f2498c0008202314001106a6380022868d8000473b1ae00091d435800127f26a80025e44db00050a81d6000ac603b00015eaa770002d0aced0005ba61d8000c2f83bc0018d1e7880033c2cf30006c13a0c000df35414001d352858003d3d50a0007d25a480010ecd48c0022a1894800491852c000982626a00159a2528002d3dca48005d16d4f000c36129c001927f4d00034f049400074ad914000fd27a040021a743d40049d286e00099e50ca0014aef170002e2d32a000611884a800dc4907d001fb8b8c00046ff21140098a5c170015bb681c00359bb01e0076b4301c0138f20018031fc04010076b678000000000 >>> (39*j)) % 549755813888
private def c86192441 := Machine.checkedChild cellPi d86192441 86192441

private theorem h86192441_0 : allOK c86192441 24 0 = true := by decide +kernel
private theorem h86192441_1 : allOK c86192441 15 24 = true := by decide +kernel
private theorem h86192441_2 : allOK c86192441 20 39 = true := by decide +kernel
private theorem h86192441_3 : allOK c86192441 424 59 = true := by decide +kernel
private theorem h86192441_4 : allOK c86192441 512 483 = true := by decide +kernel
private theorem h86192441_5 : allOK c86192441 150 995 = true := by decide +kernel

private theorem ranked_86192441 : prime 5009004 = 86192441 :=
  rank_from_cells d86192441 1145 86192441 5009004 (by decide +kernel) (by decide +kernel)
    (joinOK 59 1086 0 (joinOK 24 35 0 h86192441_0 (joinOK 15 20 24 h86192441_1 h86192441_2)) (joinOK 424 662 59 h86192441_3 (joinOK 512 150 483 h86192441_4 h86192441_5))) (by decide +kernel)

private def d101667029 (j : ℕ) : ℕ :=
  (0x5600011a44ab0002386158000481d2ac00091665500012764b600025c316a0004c202d000098ee598001347cb400027381660004f7f2c8000a08e5880014558b000028e116800053aa2cc000a8545900015918bf0002c0997c0005920308000b6126080017280c00002eec17e0005f962f8000c2b05e80018f14bc00032d517600067262f0000d0145d8001ada8ba00036e29960007316328000ea04658001d8dcca0003c2119c0007e97340001076e67800214dcce00043e89be0008b733780011a4e6e80024488e10004aad1c400099ba3c8001423e7880028d94f200054589e8000aca23cc0015e4a790002cd74f50005f781f4000cbf93e40019ebe86000354bd0b0006c6fa1a000e69c430001d5a2878003d375140007fcf25000107ee4ac002285a988004866d3000093eb26c0013ff14e00028ea0a68005657d4c000b3b5aa4001981d554003565cac0006dd7976000e6802b6001dad0514003e7089f000899712a0012a85a2a0027b0340000570a873800b5798d5001864a99400367492d800728404e00103d188000256a68c60053bdc11800b40f6178019a2581c003f3b981e008c03f01c017121401803af55801008c06a8000000000 >>> (39*j)) % 549755813888
private def c101667029 := Machine.checkedChild cellPi d101667029 101667029

private theorem h101667029_0 : allOK c101667029 23 0 = true := by decide +kernel
private theorem h101667029_1 : allOK c101667029 13 23 = true := by decide +kernel
private theorem h101667029_2 : allOK c101667029 16 36 = true := by decide +kernel
private theorem h101667029_3 : allOK c101667029 20 52 = true := by decide +kernel
private theorem h101667029_4 : allOK c101667029 512 72 = true := by decide +kernel
private theorem h101667029_5 : allOK c101667029 512 584 = true := by decide +kernel
private theorem h101667029_6 : allOK c101667029 136 1096 = true := by decide +kernel

private theorem ranked_101667029 : prime 5851889 = 101667029 :=
  rank_from_cells d101667029 1232 101667029 5851889 (by decide +kernel) (by decide +kernel)
    (joinOK 52 1180 0 (joinOK 23 29 0 h101667029_0 (joinOK 13 16 23 h101667029_1 h101667029_2)) (joinOK 532 648 52 (joinOK 20 512 52 h101667029_3 h101667029_4) (joinOK 512 136 584 h101667029_5 h101667029_6))) (by decide +kernel)

private def d127987787 (j : ℕ) : ℕ :=
  (0xbf000235918000047ef2fc00090505f00012284bd00024a999200049f632000094686380012b78c600025c618a0004ccb3100009b0c6180013724c400027449860004f60308000a14a60800145ccc50002a051880005455344000ac5c6800015c78cf0002be49a60005918348000b3946880016cecd00002ec219e0005e60338000bdb06680017ecccc00030c119600062d1328000c7c06580019540ca00032fa192000687c320000d266650001af90d8000372a1ae0006fb2360000e4826b8001d160d80003af21b4000780e364000f4ce6c0001f620da00040019b200081ef3a0001063e7480021dece8000453b9dc000912a3b4001273676000254b8eb0004be49fa0009fe83fc0014cc67f0002a14cfd00055c79f8000b0503ec001650e7f0002de0d000005e79204000c28345400197b08a00033aa5130006aa0a2a000da3a450001bae48b80038b391900078b7a6800101d14cc0020c4c9c800435a9380008902a7400123644e4002516c9e0004d5613e000a172aa60014d42564002b974ac0005b5fd57000baa12b4001939a56400339acbd8006cde57a000e285b5400202237140043436d40008a57d95001222eaf600255be594004e94ea8800ad2614600177a9a620031f0b48c006d8a285000e4604f3001eb2f9b400448a52fc009025a50801470d48b002f1a58cc00696ca12000e2ad217802045581e004f9a701e00b043b01c01d0b1a01804a38e00100b04710000000000 >>> (39*j)) % 549755813888
private def c127987787 := Machine.checkedChild cellPi d127987787 127987787

private theorem h127987787_0 : allOK c127987787 22 0 = true := by decide +kernel
private theorem h127987787_1 : allOK c127987787 10 22 = true := by decide +kernel
private theorem h127987787_2 : allOK c127987787 13 32 = true := by decide +kernel
private theorem h127987787_3 : allOK c127987787 16 45 = true := by decide +kernel
private theorem h127987787_4 : allOK c127987787 19 61 = true := by decide +kernel
private theorem h127987787_5 : allOK c127987787 20 80 = true := by decide +kernel
private theorem h127987787_6 : allOK c127987787 512 100 = true := by decide +kernel
private theorem h127987787_7 : allOK c127987787 512 612 = true := by decide +kernel
private theorem h127987787_8 : allOK c127987787 238 1124 = true := by decide +kernel

private theorem ranked_127987787 : prime 7270366 = 127987787 :=
  rank_from_cells d127987787 1362 127987787 7270366 (by decide +kernel) (by decide +kernel)
    (joinOK 61 1301 0 (joinOK 32 29 0 (joinOK 22 10 0 h127987787_0 h127987787_1) (joinOK 13 16 32 h127987787_2 h127987787_3)) (joinOK 39 1262 61 (joinOK 19 20 61 h127987787_4 h127987787_5) (joinOK 512 750 100 h127987787_6 (joinOK 512 238 612 h127987787_7 h127987787_8)))) (by decide +kernel)

private def d128315177 (j : ℕ) : ℕ :=
  (0x6000011774bf000236e180000481b2fc00090ae5f0001232cbd00024c09920004a2532000094c26380012c24c600025dc98a0004cfb3100009b6e61800137e8c4000275d1860004f93308000a1b06180014694c50002a1d1880005488344000acc46800015d4ccf0002bfb9a6000594b348000b3fc6880016e10d00002edd99e0005e9b338000be226680017fd0cc00030e01960006317330000c8326580019640ca000331819200068c3320000d2ec650001b0c0d8000374e9ae0006ffa360000e51e6b8001d280d80003b1a1b40007861364000f5666c0001f750da000402a9b200082473a800106ca7480021f48e800045679dc00091843b4001280c7600025654eb0004c159fa000a0533fc0014d8e7f0002a30cfd00055ff1f8000b0c33fc00166047f0002dffd000005eb3204000c30045400198c28a00033ce9130006ae822a000dad6450001bc108b80038da11c0007907a6800102804cc0020da89c8004389138000895f27400124264e400252fc9f8004d8813e000a1d92a60014e19564002bb3cac0005b9bd57000bb1dab400194a45640033bdabd8006d2597a000e31ab8c002037a71400436f6d40008ab499500122e9af6002573c594004ec80a8800ad98546001789ca62003212048c006dd1485000e4f60f3001ec719c00044b6e2fc009083e5400147e308c002f3908cc0069b1e12000e341e1780205a981e004fce901e00b0b7101c01d1e2201804a69740100b0ba78000000000 >>> (39*j)) % 549755813888
private def c128315177 := Machine.checkedChild cellPi d128315177 128315177

private theorem h128315177_0 : allOK c128315177 22 0 = true := by decide +kernel
private theorem h128315177_1 : allOK c128315177 10 22 = true := by decide +kernel
private theorem h128315177_2 : allOK c128315177 13 32 = true := by decide +kernel
private theorem h128315177_3 : allOK c128315177 16 45 = true := by decide +kernel
private theorem h128315177_4 : allOK c128315177 19 61 = true := by decide +kernel
private theorem h128315177_5 : allOK c128315177 20 80 = true := by decide +kernel
private theorem h128315177_6 : allOK c128315177 512 100 = true := by decide +kernel
private theorem h128315177_7 : allOK c128315177 512 612 = true := by decide +kernel
private theorem h128315177_8 : allOK c128315177 240 1124 = true := by decide +kernel

private theorem ranked_128315177 : prime 7287872 = 128315177 :=
  rank_from_cells d128315177 1364 128315177 7287872 (by decide +kernel) (by decide +kernel)
    (joinOK 61 1303 0 (joinOK 32 29 0 (joinOK 22 10 0 h128315177_0 h128315177_1) (joinOK 13 16 32 h128315177_2 h128315177_3)) (joinOK 39 1264 61 (joinOK 19 20 61 h128315177_4 h128315177_5) (joinOK 512 752 100 h128315177_6 (joinOK 512 240 612 h128315177_7 h128315177_8)))) (by decide +kernel)

private def d134361629 (j : ℕ) : ℕ :=
  (0x3140008d986300011bfcc500023cc988000483c30c000914e6100012388ce00024f899a0004b3833000096ea6580012fa4ca000264f9920004d583200009b266480013928c8000278518e0005051318000a2266280014538c6000290998a00052e231c000a8a063000154ccd30002bef9a4000582a358000b41e6a80016c40d40002de99a60005d3c348000bbf26880017decd000030f119e00062ca338000c6a467800190d0ce000330499a000678a330000d156670001a8e8cd000356f1b60006da1368000dcc86d8001c538da00039e49b60007541374000efca6e0001e860db0003de29ba0007e0c37000100f27680020ec0ec00043341d600088673a8001135c7700023968ef00048b31fe00098863f800136187e80027304fe0004fc4200000a7eb3fc0015d96810002c381010005a24a06000b952408001773482000303a917000634322c000cc64454001ac3c8b800364751a000700e232000e56046c001d1688d0003b95d350007ed9a760010ef84e800226f69e00046c293b0008ff228200132285000026f58aa800513a154000a9922b40015e12564002dc8cac0005ff8957000c409afa001a7d95f00036314bd8007252999000edd7b8c0021be273800469d2d8800913959a00130a7afe00273695b800527ceab800b5c4d4c0018a50a6e00346ca48c0072fb288000efbfcf400203a11c00047f29300009751654801575708d003172e8ce006eacd12000edf72178021e0d81e005391501e00b90ad01c01e7d5e01804deb140100b90e60000000000 >>> (39*j)) % 549755813888
private def c134361629 := Machine.checkedChild cellPi d134361629 134361629

private theorem h134361629_0 : allOK c134361629 22 0 = true := by decide +kernel
private theorem h134361629_1 : allOK c134361629 10 22 = true := by decide +kernel
private theorem h134361629_2 : allOK c134361629 13 32 = true := by decide +kernel
private theorem h134361629_3 : allOK c134361629 15 45 = true := by decide +kernel
private theorem h134361629_4 : allOK c134361629 18 60 = true := by decide +kernel
private theorem h134361629_5 : allOK c134361629 19 78 = true := by decide +kernel
private theorem h134361629_6 : allOK c134361629 324 97 = true := by decide +kernel
private theorem h134361629_7 : allOK c134361629 512 421 = true := by decide +kernel
private theorem h134361629_8 : allOK c134361629 456 933 = true := by decide +kernel

private theorem ranked_134361629 : prime 7611296 = 134361629 :=
  rank_from_cells d134361629 1389 134361629 7611296 (by decide +kernel) (by decide +kernel)
    (joinOK 60 1329 0 (joinOK 32 28 0 (joinOK 22 10 0 h134361629_0 h134361629_1) (joinOK 13 15 32 h134361629_2 h134361629_3)) (joinOK 37 1292 60 (joinOK 18 19 60 h134361629_4 h134361629_5) (joinOK 324 968 97 h134361629_6 (joinOK 512 456 421 h134361629_7 h134361629_8)))) (by decide +kernel)

private def d138074411 (j : ℕ) : ℕ :=
  (0x64000119dcc90002380990000476431c000913a6300012354c500024be9a20004a1834000095086780012ae0ce00025e299a0004d273300009ac8658001376ccc00027469960004f513280009f326480014130c80002885192000524532c000a62a6500014d78c90002a161900005507354000acf46a00015d70d80002d069ae0005a60358000b8d06a800175acd40002f151a60005f9d348000c0d268800187c8d200032329a20006555340000cbb66780019b6cce00034699a00006a4e33c000d6ea6e8001b480dc00036ed9ba00070aa370000e2ce6e8001d18cdf0003b791bc000786d374000f67c6f8001f5d0de0003f8d1de000817c3b800108007680021d88ec00045111e00008c453bc0011b1278000248e4ef0004abaa020009ce34000013f0681000284c90100051f9a00000aca940c001675e828002d77d040005cb9a0c000be8641400181cc8c0003197117000660fa2c000d21d470001b8648d80037d191d0007333238000ebda478001de94990003d44d350008264a7c00116854f400236529e00048c1d3f00094022820013aba55800280f2aa800538395b000ae552b400167df564002f106ae00062a6d5b000c9832fa001b39e5f00037b24cd000757cd9e000f469b940022aca73c004891edb000953d19a0013913afe00284c55b80054c2cb1000bac494c0019534a700035def4b800762a688800f65a8f600211d89c20049ef3300009b7e65580160d5c8d0032d058ce0071bc012400f48b2188022d0781e0055e0601e00be27b01c01f551401805012440100be2b78000000000 >>> (39*j)) % 549755813888
private def c138074411 := Machine.checkedChild cellPi d138074411 138074411

private theorem h138074411_0 : allOK c138074411 22 0 = true := by decide +kernel
private theorem h138074411_1 : allOK c138074411 10 22 = true := by decide +kernel
private theorem h138074411_2 : allOK c138074411 12 32 = true := by decide +kernel
private theorem h138074411_3 : allOK c138074411 15 44 = true := by decide +kernel
private theorem h138074411_4 : allOK c138074411 17 59 = true := by decide +kernel
private theorem h138074411_5 : allOK c138074411 19 76 = true := by decide +kernel
private theorem h138074411_6 : allOK c138074411 20 95 = true := by decide +kernel
private theorem h138074411_7 : allOK c138074411 512 115 = true := by decide +kernel
private theorem h138074411_8 : allOK c138074411 512 627 = true := by decide +kernel
private theorem h138074411_9 : allOK c138074411 265 1139 = true := by decide +kernel

private theorem ranked_138074411 : prime 7809460 = 138074411 :=
  rank_from_cells d138074411 1404 138074411 7809460 (by decide +kernel) (by decide +kernel)
    (joinOK 76 1328 0 (joinOK 32 44 0 (joinOK 22 10 0 h138074411_0 h138074411_1) (joinOK 12 32 32 h138074411_2 (joinOK 15 17 44 h138074411_3 h138074411_4))) (joinOK 39 1289 76 (joinOK 19 20 76 h138074411_5 h138074411_6) (joinOK 512 777 115 h138074411_7 (joinOK 512 265 627 h138074411_8 h138074411_9)))) (by decide +kernel)

private def d145499897 (j : ℕ) : ℕ :=
  (0x3340008b986600011a08cd00023b2198000482b32c00092606b800127bcd600025479aa0004aee35000098626980013198d200026859a20004db53480009c546880013984d000027cc19e00050f7338000a25e6780014698ce00029301a0000532a33c000a6d667000150c4cd0002a7f9b4000565f364000ae586c00015df8da0002c291b6000592c368000b5526c80016e90d80002f429ae0005ede358000c1fa6a80018824d4000316c1aa000645a350000ca646980019ba8d500034c59a80006a9634c000d656690001b114e000037271c20007000380000e2586f8001cba0e000039d59c40007693384000eed6700001ea68e20003e9f9c20007edd3c8001036c7880021090f000042f31de000886e3cc00116587a00023ab0f300048d19e400093cb3c40012a5e80800268e9020004ed9208000a55840c001503c810002a7a9010005676a0e000b6304240017b44840002ff911b00061cf234000c8fe46400196ee8c000344d11a0006b9ea3a000dda647c001d0a6908003ae3935000798a270000f8c54dc001f8ba9b000409d93c000898a28400125cf504002556aa18004cbb1420009c1b2ae0014bf0564002a3e8ae000581015b000b7d2ab40017b725740031a10bd000680097e000d46cb02001cb4166c003ab5ed18007bd55c700101aa3e200248a874c004c78edb0009d431a300149eab10002a7635d00059522b4000c4cb958001aaf2a7a0038c314bc007c8128900103991020022e519c4004de8e32400a3db05980173cac8d00358c10d00077da51240101b10198024afbc1e005a7ec81e00c861901c021047201805460b80100c86598000000000 >>> (39*j)) % 549755813888
private def c145499897 := Machine.checkedChild cellPi d145499897 145499897

private theorem h145499897_0 : allOK c145499897 22 0 = true := by decide +kernel
private theorem h145499897_1 : allOK c145499897 9 22 = true := by decide +kernel
private theorem h145499897_2 : allOK c145499897 12 31 = true := by decide +kernel
private theorem h145499897_3 : allOK c145499897 14 43 = true := by decide +kernel
private theorem h145499897_4 : allOK c145499897 16 57 = true := by decide +kernel
private theorem h145499897_5 : allOK c145499897 18 73 = true := by decide +kernel
private theorem h145499897_6 : allOK c145499897 19 91 = true := by decide +kernel
private theorem h145499897_7 : allOK c145499897 512 110 = true := by decide +kernel
private theorem h145499897_8 : allOK c145499897 512 622 = true := by decide +kernel
private theorem h145499897_9 : allOK c145499897 305 1134 = true := by decide +kernel

private theorem ranked_145499897 : prime 8205120 = 145499897 :=
  rank_from_cells d145499897 1439 145499897 8205120 (by decide +kernel) (by decide +kernel)
    (joinOK 73 1366 0 (joinOK 31 42 0 (joinOK 22 9 0 h145499897_0 h145499897_1) (joinOK 12 30 31 h145499897_2 (joinOK 14 16 43 h145499897_3 h145499897_4))) (joinOK 37 1329 73 (joinOK 18 19 73 h145499897_5 h145499897_6) (joinOK 512 817 110 h145499897_7 (joinOK 512 305 622 h145499897_8 h145499897_9)))) (by decide +kernel)

private def d149862551 (j : ℕ) : ℕ :=
  (0x6800011908cf000234f9a0000472433c0008f5a67000121c4cd00024b81b20004a28360000963e6b80012fb8d600026499aa0004cfe3580009c926a800139fcd400027979a60004fe9348000a0a26880014228d200028d51a8000532734c000a6ce6900014f9cd10002a561a0000557a374000ab826e00015a1cdb0002bad1be00058b9378000b3126e80016748dc0002d5e9b60005bac368000ba626c800178b0d800030909ae0006176360000c7326b800192e4d600032c21aa0006737350000d0406b0001a764e400036561c60006db9388000dcbe718001bde4e200038c81c60007347394000e8f6720001d920e30003b859c40007a24384000f5e8718001f8d0f4000407a1e600082953c80010b44798002205cf500044fd1e80008c913d40011e927a00024bf1040004b06a06000984040800133728300027c0505000513ea08000aa6141c0015aa6830002bcb1050005915a14000bbc147400186e08e000317351b00064c8a34000cf15464001a3528f80035e4d1e0006eed240000e4764dc001ded89b0003cae5390007d33a7000100554e8002082e9e800429853f0008dba28a0012ebc510002679eac8004f11d58000a0ddabc0015612574002b87eae0005abcd5b000bd652bc00186f75ec0033200bf8006b2457e000dacf342001d90d690003c7aae40007f91dc700109713e20025a3c75c004ec4adf800a1fe5a300153c331c002bbc05fc005bfc8b7000cab1158001b7ba290003a76f4c000803b68c8010b5c5020023f0a9d200503ea32400a8c54598017eef48e00372750d2007b72312401096a8198025c95c1e005d35801e00ce63c01c02201e0018056e8600100ce67d0000000000 >>> (39*j)) % 549755813888
private def c149862551 := Machine.checkedChild cellPi d149862551 149862551

private theorem h149862551_0 : allOK c149862551 21 0 = true := by decide +kernel
private theorem h149862551_1 : allOK c149862551 9 21 = true := by decide +kernel
private theorem h149862551_2 : allOK c149862551 11 30 = true := by decide +kernel
private theorem h149862551_3 : allOK c149862551 13 41 = true := by decide +kernel
private theorem h149862551_4 : allOK c149862551 15 54 = true := by decide +kernel
private theorem h149862551_5 : allOK c149862551 17 69 = true := by decide +kernel
private theorem h149862551_6 : allOK c149862551 18 86 = true := by decide +kernel
private theorem h149862551_7 : allOK c149862551 19 104 = true := by decide +kernel
private theorem h149862551_8 : allOK c149862551 512 123 = true := by decide +kernel
private theorem h149862551_9 : allOK c149862551 512 635 = true := by decide +kernel
private theorem h149862551_10 : allOK c149862551 311 1147 = true := by decide +kernel

private theorem ranked_149862551 : prime 8437113 = 149862551 :=
  rank_from_cells d149862551 1458 149862551 8437113 (by decide +kernel) (by decide +kernel)
    (joinOK 69 1389 0 (joinOK 30 39 0 (joinOK 21 9 0 h149862551_0 h149862551_1) (joinOK 11 28 30 h149862551_2 (joinOK 13 15 41 h149862551_3 h149862551_4))) (joinOK 54 1335 69 (joinOK 17 37 69 h149862551_5 (joinOK 18 19 86 h149862551_6 h149862551_7)) (joinOK 512 823 123 h149862551_8 (joinOK 512 311 635 h149862551_9 h149862551_10)))) (by decide +kernel)

private def d153324671 (j : ℕ) : ℕ :=
  (0xd300023159a4000468734c0008e146900011f04d1000240d1a000048a933c00092866d800127f8da00025761b20004bb336000099786b80013644d800027199ae0004ea23580009ffc6a800140c8d4000286c9aa000517f350000a3ee69800148c4d500029b49a800054ea34c000aa6270000156e8df0002b3e1bc0005745374000af1c6f80016160e00002c939be0005a8f378000b6f46e80016f3cdc0002e5a1b60005d97368000be4c6c8001808cda00031931b20006381360000cb646b80019bb0d600033e69b0000697135c000d4cc728001b114e6000378f9ca0007033390000e1ac718001c7d0e70003a0c9cc00075d8394000ee3a720001e40ce30003ce69ca0007cdb390000fb747a80020414f400041f41e600085973dc001117c7b00022d2cf700046909ec0008fcf3d4001254882800259bd040004ccca0a0009be441c0013aae8300028a85050005317210000ae6941c00162ba848002cd15080005b3a23c000c03247400190048e000329711b0006726a3a000d3f5480001ad268f800372d521000718aa46000e9df4ec001ea149d0003e1913c000802aa7e00106644f800214869e800442a14300091132b600135e25680027606ac80050f1d58000a4a3abc0015e12574002c8c4ae0005cda95f000c1d32c400190156000034522bf8006da597e000dff034a001e41a690003de2ce4000828b9c70010f983e20026830770005096adf800a5b71a90015b9fb24002cbe65fc005e1c2b7800cf5a558001c1d829c003bd014dc00833088c801118ad030024c4f9d4005218632c00acab65a00187c8c8e00386d78d2007e4be12c010f8d4198026a8f41e005f5ca01e00d328501c022cafe018058ea500100d32c88000000000 >>> (39*j)) % 549755813888
private def c153324671 := Machine.checkedChild cellPi d153324671 153324671

private theorem h153324671_0 : allOK c153324671 21 0 = true := by decide +kernel
private theorem h153324671_1 : allOK c153324671 9 21 = true := by decide +kernel
private theorem h153324671_2 : allOK c153324671 11 30 = true := by decide +kernel
private theorem h153324671_3 : allOK c153324671 13 41 = true := by decide +kernel
private theorem h153324671_4 : allOK c153324671 15 54 = true := by decide +kernel
private theorem h153324671_5 : allOK c153324671 17 69 = true := by decide +kernel
private theorem h153324671_6 : allOK c153324671 18 86 = true := by decide +kernel
private theorem h153324671_7 : allOK c153324671 19 104 = true := by decide +kernel
private theorem h153324671_8 : allOK c153324671 512 123 = true := by decide +kernel
private theorem h153324671_9 : allOK c153324671 512 635 = true := by decide +kernel
private theorem h153324671_10 : allOK c153324671 326 1147 = true := by decide +kernel

private theorem ranked_153324671 : prime 8620703 = 153324671 :=
  rank_from_cells d153324671 1473 153324671 8620703 (by decide +kernel) (by decide +kernel)
    (joinOK 69 1404 0 (joinOK 30 39 0 (joinOK 21 9 0 h153324671_0 h153324671_1) (joinOK 11 28 30 h153324671_2 (joinOK 13 15 41 h153324671_3 h153324671_4))) (joinOK 54 1350 69 (joinOK 17 37 69 h153324671_5 (joinOK 18 19 86 h153324671_6 h153324671_7)) (joinOK 512 838 123 h153324671_8 (joinOK 512 326 635 h153324671_9 h153324671_10)))) (by decide +kernel)

private def d221057231 (j : ℕ) : ℕ :=
  (0x4140008b5a82000117f9030002321204000465c4040008d388100011ebd01000240aa0000048393fc00091d27f000124210a00024d2a120004a0b420000945c8380012b4506000257b20a0004b5d4100009752818001321502000267a2020004d844080009bf280800139b900000275c1fe0004fd53f8000a08a7e800142ecfc00028841fa000519d3f0000a4ea7f00014ca4fd00029bf1f80005545424000ab3a8400015715070002b15a0c0005776414000af9a8200015fed080002c3020e00059b1418000b5648280016ba9040002daca060005b97408000b94a8080017361000002f0f1fe0005f323f8000c19a7e800184fcfc00031159f600062a53f0000c6b67d8001913cfa00032649f2000658e3e0000ccb47b80019dc8f9000345d1f000069d6418000d6aa828001b2010600036b1a0a0006e06410000dfb2818001c0a5040003892a0c0007212414000e570820001cc39030003a5e20400076d3410000ee5e818001df85020003c7aa020007a1f440000f4fe888001ee71100003e6c21e0007eec438001008686800202fd11000411922000083a44440010c028800021e2920000461aa3e0008cf747800120d68f800249352100049d8240000964947c0012f748f000269c11d0004f58a40000a06c47c00142fa8f00028ce520000533f23e000a930478001563a900002b7c51f0005797a64000b3dd4c40016a86980002e8e12f0005f3da5c000c0fe4c00018b1e99800325a932000661ba68000d03a4cc001a8f0a500036841490006f51a98000e20852c001c864a50003afbd5000078a02a4000fd24544002030ea80004113d4f000846faaa00117105a800244d8b4800497a56800095d92dc00133ea5b40026f74b60005023d6b000a4e5ad400153925b4002c79cb60005a2e56f000ba17b100017cd763000304cac580062e1d8e000d26f362001c1566d00039172ea000754b1d3000ee89bac001fb187680040824fd800866ddfa001187a42e00242c487c004ba81120009e8122300143a3472002bb4e8f800595d535000bc68e4f00187cec84003788588000742cb03000eed95ec001f4e43b0004077c6ec008796ad68012ac09a1002882e30400562ea59800bd0cea18018a36d220034ffda26007658b3b400f8ecc6400234dec9b00515b70e600b618814401878501a8037bd0c1e00897cf81e013070201c03229be01808031d40101307640000000000 >>> (39*j)) % 549755813888
private def c221057231 := Machine.checkedChild cellPi d221057231 221057231

private theorem h221057231_0 : allOK c221057231 20 0 = true := by decide +kernel
private theorem h221057231_1 : allOK c221057231 7 20 = true := by decide +kernel
private theorem h221057231_2 : allOK c221057231 7 27 = true := by decide +kernel
private theorem h221057231_3 : allOK c221057231 9 34 = true := by decide +kernel
private theorem h221057231_4 : allOK c221057231 11 43 = true := by decide +kernel
private theorem h221057231_5 : allOK c221057231 12 54 = true := by decide +kernel
private theorem h221057231_6 : allOK c221057231 13 66 = true := by decide +kernel
private theorem h221057231_7 : allOK c221057231 14 79 = true := by decide +kernel
private theorem h221057231_8 : allOK c221057231 15 93 = true := by decide +kernel
private theorem h221057231_9 : allOK c221057231 15 108 = true := by decide +kernel
private theorem h221057231_10 : allOK c221057231 16 123 = true := by decide +kernel
private theorem h221057231_11 : allOK c221057231 15 139 = true := by decide +kernel
private theorem h221057231_12 : allOK c221057231 15 154 = true := by decide +kernel
private theorem h221057231_13 : allOK c221057231 512 169 = true := by decide +kernel
private theorem h221057231_14 : allOK c221057231 512 681 = true := by decide +kernel
private theorem h221057231_15 : allOK c221057231 512 1193 = true := by decide +kernel
private theorem h221057231_16 : allOK c221057231 31 1705 = true := by decide +kernel

private theorem ranked_221057231 : prime 12177525 = 221057231 :=
  rank_from_cells d221057231 1736 221057231 12177525 (by decide +kernel) (by decide +kernel)
    (joinOK 93 1643 0 (joinOK 43 50 0 (joinOK 27 16 0 (joinOK 20 7 0 h221057231_0 h221057231_1) (joinOK 7 9 27 h221057231_2 h221057231_3)) (joinOK 23 27 43 (joinOK 11 12 43 h221057231_4 h221057231_5) (joinOK 13 14 66 h221057231_6 h221057231_7))) (joinOK 61 1582 93 (joinOK 30 31 93 (joinOK 15 15 93 h221057231_8 h221057231_9) (joinOK 16 15 123 h221057231_10 h221057231_11)) (joinOK 527 1055 154 (joinOK 15 512 154 h221057231_12 h221057231_13) (joinOK 512 543 681 h221057231_14 (joinOK 512 31 1193 h221057231_15 h221057231_16))))) (by decide +kernel)

private def d224620271 (j : ℕ) : ℕ :=
  (0x84000116250700022ed20c00046534140008d588300011c150500023a3208000476240c0008f52810001233d01000249b200000495743000093e285800128550a000255ca120004b2042000096808380012fe106000260ca0a0004c864100009996818001369d04000270ba060004ea94080009e568080013e790000027f51fe00050f4400000a2d07f8001477cfe000291920000052dd3fc000a7687f00015188fd0002a5f214000567d424000adbe8400015c2d070002bb921600058b6428000b22684800164fd080002cd320e0005b18418000b8388280017141040002e5da060005ceb408000bc0080800178cd000002fc11fe000609f3f8000c4627f80018ab0fe00031cb9fa00064103f0000c9887d80019718fa00033269f2000671d3ec000cfbe7d0001a3b4f9000352820e0006b82418000d9e6838001b881060003785a0a0006fa6418000e2fa828001c73107000396320c00073c4414000e8d6820001d301030003b43a0a0007889410000f1d6818001e6ad140003d5d2260007bd7448000f884888001f5e1100003f58a1e00080d444c001048c8900020b3d11000421b22400085a0444001102488000226b9200004730a3e0008f2548c001255e9100025299210004b0124000098a347c001341e8f000273bd2100050a4240000a2f447c00147fe908002976120000549c23e000abe94840015bd09a0002c329330005907264000b6d24c4001704c980002f4e13200060c9262000c41b4d000191b099800332d53500067c5a68000d3ae4d8001aff8a5000376a54d0007122298000e5a652c001cfb8a88003bf49500007a972a400101515440020b92a8000422615300086a2aaa0011ba95a80024e84b48004ab256b000984fadc00138ff5b400279ceb60005171d6b000a7992d4001591f5b4002d346b80005bab989000bd23b1a001830d630003113ec58006482da9000d5d5b74001c8b0754003a050ea00077389d3000f2753b600203477dc00418fefd800889ce180011d08c360024c3587c004ce0912000a114a2700148e147e002c68f974005acf135800bf746540018e21c8400386c788800760b503000f2b11f7001fcf9bb000418096ec0089c52d68012f8cda1002929d304005792159800c0198a20019091d2b0035da822c007840e3b400fcef4648023df7c9b0052ab28ea00b9083144018dd521a8038a30c1e008bb4881e013558501c032f8c401808242bc0101355e80000000000 >>> (39*j)) % 549755813888
private def c224620271 := Machine.checkedChild cellPi d224620271 224620271

private theorem h224620271_0 : allOK c224620271 20 0 = true := by decide +kernel
private theorem h224620271_1 : allOK c224620271 7 20 = true := by decide +kernel
private theorem h224620271_2 : allOK c224620271 7 27 = true := by decide +kernel
private theorem h224620271_3 : allOK c224620271 8 34 = true := by decide +kernel
private theorem h224620271_4 : allOK c224620271 10 42 = true := by decide +kernel
private theorem h224620271_5 : allOK c224620271 11 52 = true := by decide +kernel
private theorem h224620271_6 : allOK c224620271 13 63 = true := by decide +kernel
private theorem h224620271_7 : allOK c224620271 14 76 = true := by decide +kernel
private theorem h224620271_8 : allOK c224620271 14 90 = true := by decide +kernel
private theorem h224620271_9 : allOK c224620271 15 104 = true := by decide +kernel
private theorem h224620271_10 : allOK c224620271 16 119 = true := by decide +kernel
private theorem h224620271_11 : allOK c224620271 15 135 = true := by decide +kernel
private theorem h224620271_12 : allOK c224620271 15 150 = true := by decide +kernel
private theorem h224620271_13 : allOK c224620271 15 165 = true := by decide +kernel
private theorem h224620271_14 : allOK c224620271 512 180 = true := by decide +kernel
private theorem h224620271_15 : allOK c224620271 512 692 = true := by decide +kernel
private theorem h224620271_16 : allOK c224620271 512 1204 = true := by decide +kernel
private theorem h224620271_17 : allOK c224620271 33 1716 = true := by decide +kernel

private theorem ranked_224620271 : prime 12363148 = 224620271 :=
  rank_from_cells d224620271 1749 224620271 12363148 (by decide +kernel) (by decide +kernel)
    (joinOK 104 1645 0 (joinOK 42 62 0 (joinOK 27 15 0 (joinOK 20 7 0 h224620271_0 h224620271_1) (joinOK 7 8 27 h224620271_2 h224620271_3)) (joinOK 21 41 42 (joinOK 10 11 42 h224620271_4 h224620271_5) (joinOK 13 28 63 h224620271_6 (joinOK 14 14 76 h224620271_7 h224620271_8)))) (joinOK 61 1584 104 (joinOK 31 30 104 (joinOK 15 16 104 h224620271_9 h224620271_10) (joinOK 15 15 135 h224620271_11 h224620271_12)) (joinOK 527 1057 165 (joinOK 15 512 165 h224620271_13 h224620271_14) (joinOK 512 545 692 h224620271_15 (joinOK 512 33 1204 h224620271_16 h224620271_17))))) (by decide +kernel)

private def d227803907 (j : ℕ) : ℕ :=
  (0x4240008c2084000119a9090002360210000473641c0008f388300011fe505000241d208000485c40c000913c87800126f10e0002510a1a0004a4443000095bc8580012c010a00025d72120004c1b420000988883800133c906000268da0a0004d804100009b9e8280013a9d040002793a060004fc0408000a0548080014271000002875a0200051f9400000a4e48100014bdd0100029a3a0000053f53fc000a99e860001562d0b0002aec21400057a2424000aff485800160b90c0002c4721600059d9428000b47684800169b5080002d6aa0e0005c48418000ba8682800175f5040002ef6a060005e21408000be5e8080017da90000030621fe00061d7400000c6da7f80018f94fe000326a1fa00065573f0000cc2a7d80019ca8fd00033d29f8000686e3ec000d2707d0001a9450800035e0a0e0006ce5420000dcbe838001be4d080003839a0e0007121424000e5ec840001cd1d070003a2420c0007548414000ebf2820001d955060003bfda0a0007a26458000f5028a8001ecad140003e2aa260007d7d448000fbd6888001fc89100004030a2800082a344c001080889000212491300042f8a24000876544400113e29080022e3922000483c242000913148c001296a9100025aa1210004c052400009aad47c001386c8f00027c952100051bfa46000a54a4880014cb4908002a0e12000055cc244000ae574d400160cc9a0002cd39330005a4c264000b9604c40017592980002ffa9320006225a6a000c6f04d0001977a9b00033e81350006949a6e000d6bf52c001b62ca7000383294d00072bb298000e8fe52c001d676a88003cd41500007c60aa4001050c5540021334aa000431cd560008896ad60011fb35a80025710b60004bc7d6f0009a812dc0013d845b400282deb600052a196b000aa07adc0015e205c4002ddc8c50005cfa98e000bfdbb1a00188956300031c96c580065fa1ae000d8eabac001cf36754003ada0ea00078f31d3000f5f8bf00020aaf7e00042818fd8008a8fa180012118c40002549487c004dfb514000a3626270014d944bc002d0b6984005c19f37800c22a25400193c2484003939c89c0077b6906000f61f1f700204293b200426d8700008bb74d980133dc5a20029be93060058cf359c00c2d1ea2001963c13300369d822c0079f593d8010085064802461a89b0053d740ea00bba6b14401937861a803970841e008daf801e0139baa01c033b1ae0180841b6c010139c110000000000 >>> (39*j)) % 549755813888
private def c227803907 := Machine.checkedChild cellPi d227803907 227803907

private theorem h227803907_0 : allOK c227803907 20 0 = true := by decide +kernel
private theorem h227803907_1 : allOK c227803907 7 20 = true := by decide +kernel
private theorem h227803907_2 : allOK c227803907 7 27 = true := by decide +kernel
private theorem h227803907_3 : allOK c227803907 8 34 = true := by decide +kernel
private theorem h227803907_4 : allOK c227803907 10 42 = true := by decide +kernel
private theorem h227803907_5 : allOK c227803907 11 52 = true := by decide +kernel
private theorem h227803907_6 : allOK c227803907 12 63 = true := by decide +kernel
private theorem h227803907_7 : allOK c227803907 13 75 = true := by decide +kernel
private theorem h227803907_8 : allOK c227803907 14 88 = true := by decide +kernel
private theorem h227803907_9 : allOK c227803907 15 102 = true := by decide +kernel
private theorem h227803907_10 : allOK c227803907 15 117 = true := by decide +kernel
private theorem h227803907_11 : allOK c227803907 15 132 = true := by decide +kernel
private theorem h227803907_12 : allOK c227803907 15 147 = true := by decide +kernel
private theorem h227803907_13 : allOK c227803907 15 162 = true := by decide +kernel
private theorem h227803907_14 : allOK c227803907 512 177 = true := by decide +kernel
private theorem h227803907_15 : allOK c227803907 512 689 = true := by decide +kernel
private theorem h227803907_16 : allOK c227803907 512 1201 = true := by decide +kernel
private theorem h227803907_17 : allOK c227803907 45 1713 = true := by decide +kernel

private theorem ranked_227803907 : prime 12528435 = 227803907 :=
  rank_from_cells d227803907 1758 227803907 12528435 (by decide +kernel) (by decide +kernel)
    (joinOK 102 1656 0 (joinOK 42 60 0 (joinOK 27 15 0 (joinOK 20 7 0 h227803907_0 h227803907_1) (joinOK 7 8 27 h227803907_2 h227803907_3)) (joinOK 21 39 42 (joinOK 10 11 42 h227803907_4 h227803907_5) (joinOK 12 27 63 h227803907_6 (joinOK 13 14 75 h227803907_7 h227803907_8)))) (joinOK 60 1596 102 (joinOK 30 30 102 (joinOK 15 15 102 h227803907_9 h227803907_10) (joinOK 15 15 132 h227803907_11 h227803907_12)) (joinOK 527 1069 162 (joinOK 15 512 162 h227803907_13 h227803907_14) (joinOK 512 557 689 h227803907_15 (joinOK 512 45 1201 h227803907_16 h227803907_17))))) (by decide +kernel)

private def d258678281 (j : ℕ) : ℕ :=
  (0x23c000458f4740008b4a8e000117bd1b0002315234000464146c0008e568d00011ec519000242e23000048bb45c00091b88b000124c92200024bfa4200049b948000094c88f80012b511e0002596a3a0004b8b47000098568d800132a11a00026a22320004d644680009d8e8c80013ced1800027cfa2e000501c458000a0fc8a80014399140002892a2a000514b450000a3148b00014b751500029a2228000536b44c000a8528900015141110002a8e23c000558b474000ab608e000159c91b0002b51a34000571e464000aee68e800161911c0002c702360005982468000b40a8c80016a3d180002d7622e0005c30458000b97c8a80017501140002ed22260005e5b448000be9e8880018051100003041a1e0006275440000c5b88780018c290e00031bba1a00064e7430000cab0858001964d0a00032ffa18000679d42c000d172850001a3f10900034be21000069b6458000d5ec8a8001aced14000365b22a0006e06450000dfae8a8001c1851400038bb22c0007205454000e5be8a0001d009130003a4da24000757e444000ecd6898001de79120003c8d2420007a64488000f7e4908001f529200003f27a3e0007f0348c00102429100020619210004150a4000083c348400108e890000213511f0004361a3c000893a474001136e9680022a552c00045f9a560008d544a80011bc09580023db12a000487025800093654ac00129fe9500025681290004ba725000098ff49c00137ec95000277812c00051b5a56000a4554b400150c6960002aaad3f000562da7c000af854f400162989e0002d2413b0005ccca7a000bb994f000179c29d8002fbb93e000616e27a000c6064f000190da9f00032ee13d000669b2a8000d2c054c001a8caab000368dd550006fa32a8000e23c568001cf86ac8003b0e95800077ceab4000f44e564001f286ac0003ff495b00082a02ba001094f5700021784ad800453e5700008d98aec00129395d40025ccaba0004c679730009b81ae400147a85d4002aa08ba0005643573000afe5320001696563c002dbb0c98005e0b592000c18632a0018e856d000342ead980069cddb6000da57b7c001bed17640038a7cec00074011db000f6d44020020ef88000042f20ff800898921c00117aa448002524088c004b991160009d84236001489cc7a002a60999400589eb37800b9a1a6e0017aed4f600332b5a0000689ef44800dc82666001ca8a4b60040f8e8fc0087e7715801176920c00249f9bf0004b6a8790009e9d2e50015d7d5b2002f64c31c0064d4f60c00dd300b0001cd3e549003e037248008a7b43ec0123484668029500ca2005f3468ee00d517714c01ca2761a804139701e00a0e2e81e01643fe01c03ab34801809602fc0101644700000000000 >>> (39*j)) % 549755813888
private def c258678281 := Machine.checkedChild cellPi d258678281 258678281

private theorem h258678281_0 : allOK c258678281 20 0 = true := by decide +kernel
private theorem h258678281_1 : allOK c258678281 7 20 = true := by decide +kernel
private theorem h258678281_2 : allOK c258678281 6 27 = true := by decide +kernel
private theorem h258678281_3 : allOK c258678281 7 33 = true := by decide +kernel
private theorem h258678281_4 : allOK c258678281 9 40 = true := by decide +kernel
private theorem h258678281_5 : allOK c258678281 10 49 = true := by decide +kernel
private theorem h258678281_6 : allOK c258678281 11 59 = true := by decide +kernel
private theorem h258678281_7 : allOK c258678281 12 70 = true := by decide +kernel
private theorem h258678281_8 : allOK c258678281 13 82 = true := by decide +kernel
private theorem h258678281_9 : allOK c258678281 13 95 = true := by decide +kernel
private theorem h258678281_10 : allOK c258678281 14 108 = true := by decide +kernel
private theorem h258678281_11 : allOK c258678281 14 122 = true := by decide +kernel
private theorem h258678281_12 : allOK c258678281 15 136 = true := by decide +kernel
private theorem h258678281_13 : allOK c258678281 14 151 = true := by decide +kernel
private theorem h258678281_14 : allOK c258678281 14 165 = true := by decide +kernel
private theorem h258678281_15 : allOK c258678281 14 179 = true := by decide +kernel
private theorem h258678281_16 : allOK c258678281 512 193 = true := by decide +kernel
private theorem h258678281_17 : allOK c258678281 512 705 = true := by decide +kernel
private theorem h258678281_18 : allOK c258678281 512 1217 = true := by decide +kernel
private theorem h258678281_19 : allOK c258678281 137 1729 = true := by decide +kernel

private theorem ranked_258678281 : prime 14127728 = 258678281 :=
  rank_from_cells d258678281 1866 258678281 14127728 (by decide +kernel) (by decide +kernel)
    (joinOK 108 1758 0 (joinOK 49 59 0 (joinOK 27 22 0 (joinOK 20 7 0 h258678281_0 h258678281_1) (joinOK 6 16 27 h258678281_2 (joinOK 7 9 33 h258678281_3 h258678281_4))) (joinOK 21 38 49 (joinOK 10 11 49 h258678281_5 h258678281_6) (joinOK 12 26 70 h258678281_7 (joinOK 13 13 82 h258678281_8 h258678281_9)))) (joinOK 71 1687 108 (joinOK 28 43 108 (joinOK 14 14 108 h258678281_10 h258678281_11) (joinOK 15 28 136 h258678281_12 (joinOK 14 14 151 h258678281_13 h258678281_14))) (joinOK 526 1161 179 (joinOK 14 512 179 h258678281_15 h258678281_16) (joinOK 512 649 705 h258678281_17 (joinOK 512 137 1217 h258678281_18 h258678281_19))))) (by decide +kernel)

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
