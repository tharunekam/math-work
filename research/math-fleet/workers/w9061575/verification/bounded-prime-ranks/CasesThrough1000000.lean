import CellRank

namespace A257926Finite.Legendre.CaseProgress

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

theorem ranked_3 : prime 2 = 3 := at_small 2 3 (by decide +kernel)


theorem ranked_5 : prime 3 = 5 := at_small 3 5 (by decide +kernel)


theorem ranked_7 : prime 4 = 7 := at_small 4 7 (by decide +kernel)


theorem ranked_13 : prime 6 = 13 := at_small 6 13 (by decide +kernel)


theorem ranked_19 : prime 8 = 19 := at_small 8 19 (by decide +kernel)


theorem ranked_23 : prime 9 = 23 := at_small 9 23 (by decide +kernel)


theorem ranked_31 : prime 11 = 31 := at_small 11 31 (by decide +kernel)


theorem ranked_37 : prime 12 = 37 := at_small 12 37 (by decide +kernel)


theorem ranked_47 : prime 15 = 47 := at_small 15 47 (by decide +kernel)


theorem ranked_71 : prime 20 = 71 := at_small 20 71 (by decide +kernel)


theorem ranked_79 : prime 22 = 79 := at_small 22 79 (by decide +kernel)


theorem ranked_89 : prime 24 = 89 := at_small 24 89 (by decide +kernel)


theorem ranked_107 : prime 28 = 107 := at_small 28 107 (by decide +kernel)


theorem ranked_113 : prime 30 = 113 := at_small 30 113 (by decide +kernel)


theorem ranked_131 : prime 32 = 131 := at_small 32 131 (by decide +kernel)


theorem ranked_173 : prime 40 = 173 := at_small 40 173 (by decide +kernel)


theorem ranked_223 : prime 48 = 223 := at_small 48 223 (by decide +kernel)


theorem ranked_229 : prime 50 = 229 := at_small 50 229 (by decide +kernel)


theorem ranked_239 : prime 52 = 239 := at_small 52 239 (by decide +kernel)


theorem ranked_281 : prime 60 = 281 := at_small 60 281 (by decide +kernel)


theorem ranked_389 : prime 77 = 389 := at_small 77 389 (by decide +kernel)


theorem ranked_569 : prime 104 = 569 := at_small 104 569 (by decide +kernel)


theorem ranked_619 : prime 114 = 619 := at_small 114 619 (by decide +kernel)


theorem ranked_1091 : prime 182 = 1091 := at_small 182 1091 (by decide +kernel)


theorem ranked_1283 : prime 208 = 1283 := at_small 208 1283 (by decide +kernel)


theorem ranked_2347 : prime 348 = 2347 := at_small 348 2347 (by decide +kernel)


theorem ranked_2447 : prime 363 = 2447 := at_small 363 2447 (by decide +kernel)


theorem ranked_3571 : prime 500 = 3571 := at_small 500 3571 (by decide +kernel)


theorem ranked_4003 : prime 552 = 4003 := at_small 552 4003 (by decide +kernel)


theorem ranked_5693 : prime 750 = 5693 := at_small 750 5693 (by decide +kernel)


theorem ranked_5987 : prime 783 = 5987 := at_small 783 5987 (by decide +kernel)


theorem ranked_6473 : prime 840 = 6473 := at_small 840 6473 (by decide +kernel)


theorem ranked_7229 : prime 924 = 7229 := at_small 924 7229 (by decide +kernel)


theorem ranked_11657 : prime 1400 = 11657 := at_small 1400 11657 (by decide +kernel)


theorem ranked_19949 : prime 2255 = 19949 := at_small 2255 19949 (by decide +kernel)


theorem ranked_22901 : prime 2556 = 22901 := at_small 2556 22901 (by decide +kernel)


theorem ranked_41621 : prime 4354 = 41621 := at_small 4354 41621 (by decide +kernel)


theorem ranked_48611 : prime 5000 = 48611 := at_small 5000 48611 (by decide +kernel)


theorem ranked_86837 : prime 8436 = 86837 := at_small 8436 86837 (by decide +kernel)


theorem ranked_137699 : prime 12816 = 137699 := at_small 12816 137699 (by decide +kernel)


theorem ranked_168071 : prime 15344 = 168071 := at_small 15344 168071 (by decide +kernel)


private def d260747 (j : ℕ) : ℕ :=
  (0xe000010501a000023d03000004a20580000a6c0c0000180816000035e028000074804800010ac0b000029381400005ba0180000f2a01800026c00100005bf8000000000 >>> (39*j)) % 549755813888
private def c260747 := Machine.checkedChild cellPi d260747 260747

private theorem h260747_0 : allOK c260747 92 0 = true := by decide +kernel

theorem ranked_260747 : prime 22893 = 260747 :=
  rank_from_cells d260747 92 260747 22893 (by norm_num1) (by decide +kernel)
    h260747_0 (by decide +kernel)


private def d267569 (j : ℕ) : ℕ :=
  (0xe000010a81a000024803000004c40580000ab80c000018a8160000375028000077404800011140b00002a581400005e30180000f9001800027b40100005e70000000000 >>> (39*j)) % 549755813888
private def c267569 := Machine.checkedChild cellPi d267569 267569

private theorem h267569_0 : allOK c267569 92 0 = true := by decide +kernel

theorem ranked_267569 : prime 23445 = 267569 :=
  rank_from_cells d267569 92 267569 23445 (by norm_num1) (by decide +kernel)
    h267569_0 (by decide +kernel)


private def d620777 (j : ℕ) : ℕ :=
  (0xa80000da81400001cf82600003d2054000084e0a0000115013000025182400005310440000aea08000018cc0f000039981c0000815034000117608000027f80f000062e8140000db1018000241c0180005c20010000dae0000000000 >>> (39*j)) % 549755813888
private def c620777 := Machine.checkedChild cellPi d620777 620777

private theorem h620777_0 : allOK c620777 133 0 = true := by decide +kernel

theorem ranked_620777 : prime 50674 = 620777 :=
  rank_from_cells d620777 133 620777 50674 (by norm_num1) (by decide +kernel)
    h620777_0 (by decide +kernel)


private def d731447 (j : ℕ) : ℕ :=
  (0xa80000fc017000021d82c000047b05400009c60a0000145c1300002bb824000061b0440000cde0800001d54130000440824000098e044000149e0800002f140f000074981400010200180002a840180006ca001000101e8000000000 >>> (39*j)) % 549755813888
private def c731447 := Machine.checkedChild cellPi d731447 731447

private theorem h731447_0 : allOK c731447 142 0 = true := by decide +kernel

theorem ranked_731447 : prime 58890 = 731447 :=
  rank_from_cells d731447 142 731447 58890 (by norm_num1) (by decide +kernel)
    h731447_0 (by decide +kernel)


private def d773501 (j : ℕ) : ℕ :=
  (0x5800007ae0c0000109817000023b82c00004bc0540000a500a000015841300002e282400006760440000da00800001f0813000047f8240000a1c04400015ce08000031e00f00007b401400011110180002cf201800072d801000110c0000000000 >>> (39*j)) % 549755813888
private def c773501 := Machine.checkedChild cellPi d773501 773501

private theorem h773501_0 : allOK c773501 146 0 = true := by decide +kernel

theorem ranked_773501 : prime 61992 = 773501 :=
  rank_from_cells d773501 146 773501 61992 (by norm_num1) (by decide +kernel)
    h773501_0 (by decide +kernel)


private def d817757 (j : ℕ) : ℕ :=
  (0x64000080e0c0000118417000025d02c00005000540000ae60a000016b013000030c82400006d40440000e680a000020e81300004c18240000aae044000171208000034b80f0000825814000120a0180002f8401800079780100012050000000000 >>> (39*j)) % 549755813888
private def c817757 := Machine.checkedChild cellPi d817757 817757

private theorem h817757_0 : allOK c817757 149 0 = true := by decide +kernel

theorem ranked_817757 : prime 65250 = 817757 :=
  rank_from_cells d817757 149 817757 65250 (by norm_num1) (by decide +kernel)
    h817757_0 (by decide +kernel)


private def d892667 (j : ℕ) : ℕ :=
  (0x6400008ba0c0000130817000029102c000056d0540000bda0a000018c413000035602400007740440000fb80a000023f01300005308240000bb1044000193808000039a80f00008e501400013af01800033e001800084800100013ab0000000000 >>> (39*j)) % 549755813888
private def c892667 := Machine.checkedChild cellPi d892667 892667

private theorem h892667_0 : allOK c892667 155 0 = true := by decide +kernel

theorem ranked_892667 : prime 70752 = 892667 :=
  rank_from_cells d892667 155 892667 70752 (by norm_num1) (by decide +kernel)
    h892667_0 (by decide +kernel)


theorem completed_1 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*1) + 2 = prime (i*1) * prime (j*1) := by
  refine ⟨6, 2, 3, by decide, by decide, by decide, ?_⟩
  change prime 6 + 2 = prime 2 * prime 3
  rw [ranked_13, ranked_3, ranked_5]

theorem completed_2 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*2) + 2 = prime (i*2) * prime (j*2) := by
  refine ⟨4, 1, 2, by decide, by decide, by decide, ?_⟩
  change prime 8 + 2 = prime 2 * prime 4
  rw [ranked_19, ranked_3, ranked_7]

theorem completed_3 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*3) + 2 = prime (i*3) * prime (j*3) := by
  refine ⟨10, 1, 3, by decide, by decide, by decide, ?_⟩
  change prime 30 + 2 = prime 3 * prime 9
  rw [ranked_113, ranked_5, ranked_23]

theorem completed_4 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*4) + 2 = prime (i*4) * prime (j*4) := by
  refine ⟨8, 1, 2, by decide, by decide, by decide, ?_⟩
  change prime 32 + 2 = prime 4 * prime 8
  rw [ranked_131, ranked_7, ranked_19]

theorem completed_5 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*5) + 2 = prime (i*5) * prime (j*5) := by
  refine ⟨451, 4, 12, by decide, by decide, by decide, ?_⟩
  change prime 2255 + 2 = prime 20 * prime 60
  rw [ranked_19949, ranked_71, ranked_281]

theorem completed_6 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*6) + 2 = prime (i*6) * prime (j*6) := by
  refine ⟨426, 2, 19, by decide, by decide, by decide, ?_⟩
  change prime 2556 + 2 = prime 12 * prime 114
  rw [ranked_22901, ranked_37, ranked_619]

theorem completed_7 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*7) + 2 = prime (i*7) * prime (j*7) := by
  refine ⟨622, 4, 11, by decide, by decide, by decide, ?_⟩
  change prime 4354 + 2 = prime 28 * prime 77
  rw [ranked_41621, ranked_107, ranked_389]

theorem completed_8 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*8) + 2 = prime (i*8) * prime (j*8) := by
  refine ⟨175, 3, 4, by decide, by decide, by decide, ?_⟩
  change prime 1400 + 2 = prime 24 * prime 32
  rw [ranked_11657, ranked_89, ranked_131]

theorem completed_9 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*9) + 2 = prime (i*9) * prime (j*9) := by
  refine ⟨1424, 1, 87, by decide, by decide, by decide, ?_⟩
  change prime 12816 + 2 = prime 9 * prime 783
  rw [ranked_137699, ranked_23, ranked_5987]

theorem completed_10 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*10) + 2 = prime (i*10) * prime (j*10) := by
  refine ⟨500, 4, 6, by decide, by decide, by decide, ?_⟩
  change prime 5000 + 2 = prime 40 * prime 60
  rw [ranked_48611, ranked_173, ranked_281]

theorem completed_11 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*11) + 2 = prime (i*11) * prime (j*11) := by
  refine ⟨33, 1, 2, by decide, by decide, by decide, ?_⟩
  change prime 363 + 2 = prime 11 * prime 22
  rw [ranked_2447, ranked_31, ranked_79]

theorem completed_12 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*12) + 2 = prime (i*12) * prime (j*12) := by
  refine ⟨703, 1, 29, by decide, by decide, by decide, ?_⟩
  change prime 8436 + 2 = prime 12 * prime 348
  rw [ranked_86837, ranked_37, ranked_2347]

theorem completed_13 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*13) + 2 = prime (i*13) * prime (j*13) := by
  refine ⟨1761, 4, 14, by decide, by decide, by decide, ?_⟩
  change prime 22893 + 2 = prime 52 * prime 182
  rw [ranked_260747, ranked_239, ranked_1091]

theorem completed_14 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*14) + 2 = prime (i*14) * prime (j*14) := by
  refine ⟨4428, 2, 66, by decide, by decide, by decide, ?_⟩
  change prime 61992 + 2 = prime 28 * prime 924
  rw [ranked_773501, ranked_107, ranked_7229]

theorem completed_15 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*15) + 2 = prime (i*15) * prime (j*15) := by
  refine ⟨1563, 1, 50, by decide, by decide, by decide, ?_⟩
  change prime 23445 + 2 = prime 15 * prime 750
  rw [ranked_267569, ranked_47, ranked_5693]

theorem completed_16 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*16) + 2 = prime (i*16) * prime (j*16) := by
  refine ⟨959, 2, 13, by decide, by decide, by decide, ?_⟩
  change prime 15344 + 2 = prime 32 * prime 208
  rw [ranked_168071, ranked_131, ranked_1283]

theorem completed_20 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*20) + 2 = prime (i*20) * prime (j*20) := by
  refine ⟨250, 2, 3, by decide, by decide, by decide, ?_⟩
  change prime 5000 + 2 = prime 40 * prime 60
  rw [ranked_48611, ranked_173, ranked_281]

theorem completed_24 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*24) + 2 = prime (i*24) * prime (j*24) := by
  refine ⟨2948, 2, 23, by decide, by decide, by decide, ?_⟩
  change prime 70752 + 2 = prime 48 * prime 552
  rw [ranked_892667, ranked_223, ranked_4003]

theorem completed_25 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*25) + 2 = prime (i*25) * prime (j*25) := by
  refine ⟨2610, 2, 20, by decide, by decide, by decide, ?_⟩
  change prime 65250 + 2 = prime 50 * prime 500
  rw [ranked_817757, ranked_229, ranked_3571]

theorem completed_26 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*26) + 2 = prime (i*26) * prime (j*26) := by
  refine ⟨1949, 4, 7, by decide, by decide, by decide, ?_⟩
  change prime 50674 + 2 = prime 104 * prime 182
  rw [ranked_620777, ranked_569, ranked_1091]

theorem completed_28 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*28) + 2 = prime (i*28) * prime (j*28) := by
  refine ⟨2214, 1, 33, by decide, by decide, by decide, ?_⟩
  change prime 61992 + 2 = prime 28 * prime 924
  rw [ranked_773501, ranked_107, ranked_7229]

theorem completed_30 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*30) + 2 = prime (i*30) * prime (j*30) := by
  refine ⟨1963, 1, 28, by decide, by decide, by decide, ?_⟩
  change prime 58890 + 2 = prime 30 * prime 840
  rw [ranked_731447, ranked_113, ranked_6473]

theorem completed_50 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*50) + 2 = prime (i*50) * prime (j*50) := by
  refine ⟨1305, 1, 10, by decide, by decide, by decide, ?_⟩
  change prime 65250 + 2 = prime 50 * prime 500
  rw [ranked_817757, ranked_229, ranked_3571]

end A257926Finite.Legendre.CaseProgress
