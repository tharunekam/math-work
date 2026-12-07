import CasesThrough1000000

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

theorem ranked_73 : prime 21 = 73 := at_small 21 73 (by decide +kernel)


theorem ranked_151 : prime 36 = 151 := at_small 36 151 (by decide +kernel)


theorem ranked_191 : prime 43 = 191 := at_small 43 191 (by decide +kernel)


theorem ranked_233 : prime 51 = 233 := at_small 51 233 (by decide +kernel)


theorem ranked_271 : prime 58 = 271 := at_small 58 271 (by decide +kernel)


theorem ranked_487 : prime 93 = 487 := at_small 93 487 (by decide +kernel)


theorem ranked_593 : prime 108 = 593 := at_small 108 593 (by decide +kernel)


theorem ranked_631 : prime 115 = 631 := at_small 115 631 (by decide +kernel)


theorem ranked_643 : prime 117 = 643 := at_small 117 643 (by decide +kernel)


theorem ranked_701 : prime 126 = 701 := at_small 126 701 (by decide +kernel)


theorem ranked_1151 : prime 190 = 1151 := at_small 190 1151 (by decide +kernel)


theorem ranked_1289 : prime 209 = 1289 := at_small 209 1289 (by decide +kernel)


theorem ranked_1753 : prime 273 = 1753 := at_small 273 1753 (by decide +kernel)


theorem ranked_1783 : prime 276 = 1783 := at_small 276 1783 (by decide +kernel)


theorem ranked_2137 : prime 322 = 2137 := at_small 322 2137 (by decide +kernel)


theorem ranked_2767 : prime 403 = 2767 := at_small 403 2767 (by decide +kernel)


theorem ranked_4201 : prime 575 = 4201 := at_small 575 4201 (by decide +kernel)


theorem ranked_5939 : prime 780 = 5939 := at_small 780 5939 (by decide +kernel)


theorem ranked_6701 : prime 864 = 6701 := at_small 864 6701 (by decide +kernel)


theorem ranked_7019 : prime 903 = 7019 := at_small 903 7019 (by decide +kernel)


theorem ranked_7937 : prime 1003 = 7937 := at_small 1003 7937 (by decide +kernel)


theorem ranked_9871 : prime 1218 = 9871 := at_small 1218 9871 (by decide +kernel)


theorem ranked_10627 : prime 1296 = 10627 := at_small 1296 10627 (by decide +kernel)


theorem ranked_11149 : prime 1350 = 11149 := at_small 1350 11149 (by decide +kernel)


theorem ranked_29173 : prime 3171 = 29173 := at_small 3171 29173 (by decide +kernel)


theorem ranked_49927 : prime 5126 = 49927 := at_small 5126 49927 (by decide +kernel)


private def d1127177 (j : ℕ) : ℕ :=
  (0x1b000028c83400005350640000ada0c000017cc17000033582c00006cd0640000f000c00001f4c17000043682c000097605400013ec0a00002d6c13000069682e0000ecc0580001fe80a800048c40f0000b3c01400018dc018000417a018000a7580100018d78000000000 >>> (39*j)) % 549755813888
private def c1127177 := Machine.checkedChild cellPi d1127177 1127177

private theorem h1127177_0 : allOK c1127177 173 0 = true := by decide +kernel

theorem ranked_1127177 : prime 87672 = 1127177 :=
  rank_from_cells d1127177 173 1127177 87672 (by norm_num1) (by decide +kernel)
    h1127177_0 (by decide +kernel)


private def d1340627 (j : ℕ) : ℕ :=
  (0x740000b480e0000170c1b000030003400006230640000cd00c00001c181b00003d1834000081906400011d40c0000253417000050602c0000b4305400017cc0a0000362c1800007d682e000119d05800025f40a800056ac0f0000d5b0140001d8f01c0004de2018000c710010001d8b8000000000 >>> (39*j)) % 549755813888
private def c1340627 := Machine.checkedChild cellPi d1340627 1340627

private theorem h1340627_0 : allOK c1340627 186 0 = true := by decide +kernel

theorem ranked_1340627 : prime 102899 = 1340627 :=
  rank_from_cells d1340627 186 1340627 102899 (by norm_num1) (by decide +kernel)
    h1340627_0 (by decide +kernel)


private def d1347527 (j : ℕ) : ℕ :=
  (0x3c00005780740000b540e0000172c1b0000303034000062b0640000ce40c00001c401b00003d7034000082606400011f20c0000255c17000050c82c0000b5205400017e80a0000367c1800007e382e00011b805800026260a8000571c0f0000d6c0140001db701c0004e4e018000c814010001db18000000000 >>> (39*j)) % 549755813888
private def c1347527 := Machine.checkedChild cellPi d1347527 1347527

private theorem h1347527_0 : allOK c1347527 186 0 = true := by decide +kernel

theorem ranked_1347527 : prime 103385 = 1347527 :=
  rank_from_cells d1347527 186 1347527 103385 (by norm_num1) (by decide +kernel)
    h1347527_0 (by decide +kernel)


private def d1483637 (j : ℕ) : ℕ :=
  (0x3c00005ff0740000c600e0000194c1b000034883400006bc0640000e260e00001f101b000043683400008f806400013b60c0000293c17000059082c0000c7f0540001a540c80003c1c1800008b002e00013850700002a120a80005fe00f0000ec781400020b801c0005634018000dc400100020b18000000000 >>> (39*j)) % 549755813888
private def c1483637 := Machine.checkedChild cellPi d1483637 1483637

private theorem h1483637_0 : allOK c1483637 194 0 = true := by decide +kernel

theorem ranked_1483637 : prime 113012 = 1483637 :=
  rank_from_cells d1483637 194 1483637 113012 (by norm_num1) (by decide +kernel)
    h1483637_0 (by decide +kernel)


private def d1683497 (j : ℕ) : ℕ :=
  (0x1f000030503c00006b90840000df41000001c881f00003b783c00007a00740000ff80e000023281b00004c60340000a2a06400016760c00002eec1700006530360000e2e0680001df00c800044381e00009e003a00016290700002fbc0a80006ce80f00010c5816000251c01c00061ce018000f9f80100025198000000000 >>> (39*j)) % 549755813888
private def c1683497 := Machine.checkedChild cellPi d1683497 1683497

private theorem h1683497_0 : allOK c1683497 206 0 = true := by decide +kernel

theorem ranked_1683497 : prime 126990 = 1683497 :=
  rank_from_cells d1683497 206 1683497 126990 (by norm_num1) (by decide +kernel)
    h1683497_0 (by decide +kernel)


private def d1849319 (j : ℕ) : ℕ :=
  (0x1f000034704400007540840000f321000001f141f000041103c000085f074000117e0e000026ac1b00005408340000b3606400018a60c000033881c00006f38360000f9b06800020f40c80004b241e0000add03a0001865070000347a0a8000778c10000126d81600028c401c0006b68018001128c0100028c08000000000 >>> (39*j)) % 549755813888
private def c1849319 := Machine.checkedChild cellPi d1849319 1849319

private theorem h1849319_0 : allOK c1849319 212 0 = true := by decide +kernel

theorem ranked_1849319 : prime 138499 = 1849319 :=
  rank_from_cells d1849319 212 1849319 138499 (by norm_num1) (by decide +kernel)
    h1849319_0 (by decide +kernel)


private def d2129627 (j : ℕ) : ℕ :=
  (0x1200001d0c2300003bb8440000858084000116010000023981f00004a803c0000997074000142c0e00002c901b000060d83e0000ceb0780001c700e80003b741c0000806036000120608000026040f800056a41e0000c8503a0001c140700003c720b000089b41100015370180002ef201c0007bb60180013c20010002eee0000000000 >>> (39*j)) % 549755813888
private def c2129627 := Machine.checkedChild cellPi d2129627 2129627

private theorem h2129627_0 : allOK c2129627 227 0 = true := by decide +kernel

theorem ranked_2129627 : prime 157857 = 2129627 :=
  rank_from_cells d2129627 227 2129627 157857 (by norm_num1) (by decide +kernel)
    h2129627_0 (by decide +kernel)


private def d2369819 (j : ℕ) : ℕ :=
  (0x940000f4a1200001ff423000041e044000093b084000134810000027a01f000052f03c0000aaa074000167a108000318c2000006bc03e0000e600780001fae0e800042501c00008f404200014120800002a5e0f8000608c1e0000df303c0001f43074000434a0b00009940110001799818000343b01c00089ae0180015fd80100034388000000000 >>> (39*j)) % 549755813888
private def c2369819 := Machine.checkedChild cellPi d2369819 2369819

private theorem h2369819_0 : allOK c2369819 237 0 = true := by decide +kernel

theorem ranked_2369819 : prime 174240 = 2369819 :=
  rank_from_cells d2369819 237 2369819 174240 (by norm_num1) (by decide +kernel)
    h2369819_0 (by decide +kernel)


private def d2650829 (j : ℕ) : ℕ :=
  (0x4c000085509400010e612000023682300004908440000a4e084000158a1000002c241f00005c90460000bed0880001922108000378020000078983e000101c090000237e1180004a54220000a0704200016810800002f820f80006c08260000f9b84a00022ff0740004b3c0b8000ab58120001a640180003a6d01c00099fa018001898c010003a6a8000000000 >>> (39*j)) % 549755813888
private def c2650829 := Machine.checkedChild cellPi d2650829 2650829

private theorem h2650829_0 : allOK c2650829 253 0 = true := by decide +kernel

theorem ranked_2650829 : prime 193315 = 2650829 :=
  rank_from_cells d2650829 253 2650829 193315 (by norm_num1) (by decide +kernel)
    h2650829_0 (by decide +kernel)


private def d2675039 (j : ℕ) : ℕ :=
  (0x4c0000866094000111412000023b823000049c8440000a6608400015b81000002c901f00005d78460000c0a088000195810800037f020000079b83e000104509000023d61180004b10220000a1e04200016b50800002fec0f80006d1c260000fc084a000234e0740004bee0b8000ace8120001aa28180003af601c0009b600180018d1c010003af38000000000 >>> (39*j)) % 549755813888
private def c2675039 := Machine.checkedChild cellPi d2675039 2675039

private theorem h2675039_0 : allOK c2675039 253 0 = true := by decide +kernel

theorem ranked_2675039 : prime 194938 = 2675039 :=
  rank_from_cells d2675039 253 2675039 194938 (by norm_num1) (by decide +kernel)
    h2675039_0 (by decide +kernel)


private def d3379289 (j : ℕ) : ℕ :=
  (0x14000026982700004e304c0000a7909400015461200002c942800005c684e0000d0d0980001b4812800038342400007600460000f36088000201613800046f02600009a584a00014a60900002d661180005f08220000cd58440001cc10a00003cae1380008a202700013eb04c0002ca40780005ff20c8000da601200021a40180004a7801c000c44e018001f5b4010004a780000000000 >>> (39*j)) % 549755813888
private def c3379289 := Machine.checkedChild cellPi d3379289 3379289

private theorem h3379289_0 : allOK c3379289 277 0 = true := by decide +kernel

theorem ranked_3379289 : prime 242164 = 3379289 :=
  rank_from_cells d3379289 277 3379289 242164 (by norm_num1) (by decide +kernel)
    h3379289_0 (by decide +kernel)


private def d3810269 (j : ℕ) : ℕ :=
  (0xa400014d01400002b082700005738560000bb50a800017dc148000321428000067d84e0000eb90980001ed21580003f6c2a0000853052000112f0a00002438138000503c260000ae704a000174609000033541180006b6c2a0000e7d85200020780a0000447a1400009bc42f000167c04e000324f0800006c2c0c8000f63c1200025ee81c00053f501c000dd5201800235b40100053f78000000000 >>> (39*j)) % 549755813888
private def c3810269 := Machine.checkedChild cellPi d3810269 3810269

private theorem h3810269_0 : allOK c3810269 292 0 = true := by decide +kernel

theorem ranked_3810269 : prime 270664 = 3810269 :=
  rank_from_cells d3810269 292 3810269 270664 (by norm_num1) (by decide +kernel)
    h3810269_0 (by decide +kernel)


private def d3944231 (j : ℕ) : ℕ :=
  (0xa400015661680002c702c00005a40560000c140a800018ac14800033c02800006b484e0000f3d0b00001fe015800041a02a000089e05200011c60a0000257a1380005304260000b4984a000181d090000352a1200006f242a0000f02852000219e0a400046ee180000a14830000174405000034180800006ffc0c8000fee814000274481c00056e901c000e520018002498c0100056eb8000000000 >>> (39*j)) % 549755813888
private def c3944231 := Machine.checkedChild cellPi d3944231 3944231

private theorem h3944231_0 : allOK c3944231 294 0 = true := by decide +kernel

theorem ranked_3944231 : prime 279532 = 3944231 :=
  rank_from_cells d3944231 294 3944231 279532 (by norm_num1) (by decide +kernel)
    h3944231_0 (by decide +kernel)


private def d3973691 (j : ℕ) : ℕ :=
  (0xa4000158c1680002cc42c00005ac8560000c2d0a800018d614800034282800006c404e0000f590b0000201415800042202a00008ad85200011ee0a000025c213800053a8260000b6084a0001850090000358a12000070102a0000f2105200021e10a40004776180000a288300001771850000347c08000070d60c800100b814000278e01c000579001c000e6d60180024df00100057910000000000 >>> (39*j)) % 549755813888
private def c3973691 := Machine.checkedChild cellPi d3973691 3973691

private theorem h3973691_0 : allOK c3973691 296 0 = true := by decide +kernel

theorem ranked_3973691 : prime 281448 = 3973691 :=
  rank_from_cells d3973691 296 3973691 281448 (by norm_num1) (by decide +kernel)
    h3973691_0 (by decide +kernel)


private def d4537571 (j : ℕ) : ℕ :=
  (0x3000005bd85e0000bbe0b8000186416800032a82c00006700560000dd80a80001c421480003b842e00007b785a00011830b000024ac1580004b9c2a00009ed85200014800a00002b381380005fa4260000d0605a0001bd70b00003d4815800080482b000114c06400026c00c400051ae188000b9b4310001ac98500003beb08400080c80c80012518140002d2a01c00063fc01c0010790018002a1b00100063fe0000000000 >>> (39*j)) % 549755813888
private def c4537571 := Machine.checkedChild cellPi d4537571 4537571

private theorem h4537571_0 : allOK c4537571 315 0 = true := by decide +kernel

theorem ranked_4537571 : prime 318360 = 4537571 :=
  rank_from_cells d4537571 315 4537571 318360 (by norm_num1) (by decide +kernel)
    h4537571_0 (by decide +kernel)


theorem completed_17 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*17) + 2 = prime (i*17) * prime (j*17) := by
  refine ⟨8147, 3, 59, by decide, by decide, by decide, ?_⟩
  change prime 138499 + 2 = prime 51 * prime 1003
  rw [ranked_1849319, ranked_233, ranked_7937]

theorem completed_18 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*18) + 2 = prime (i*18) * prime (j*18) := by
  refine ⟨7055, 2, 75, by decide, by decide, by decide, ?_⟩
  change prime 126990 + 2 = prime 36 * prime 1350
  rw [ranked_1683497, ranked_151, ranked_11149]

theorem completed_19 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*19) + 2 = prime (i*19) * prime (j*19) := by
  refine ⟨5948, 10, 11, by decide, by decide, by decide, ?_⟩
  change prime 113012 + 2 = prime 190 * prime 209
  rw [ranked_1483637, ranked_1151, ranked_1289]

theorem completed_21 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*21) + 2 = prime (i*21) * prime (j*21) := by
  refine ⟨7517, 1, 151, by decide, by decide, by decide, ?_⟩
  change prime 157857 + 2 = prime 21 * prime 3171
  rw [ranked_2129627, ranked_73, ranked_29173]

theorem completed_22 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*22) + 2 = prime (i*22) * prime (j*22) := by
  refine ⟨12706, 1, 233, by decide, by decide, by decide, ?_⟩
  change prime 279532 + 2 = prime 22 * prime 5126
  rw [ranked_3944231, ranked_79, ranked_49927]

theorem completed_23 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*23) + 2 = prime (i*23) * prime (j*23) := by
  refine ⟨8405, 5, 25, by decide, by decide, by decide, ?_⟩
  change prime 193315 + 2 = prime 115 * prime 575
  rw [ranked_2650829, ranked_631, ranked_4201]

theorem completed_27 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*27) + 2 = prime (i*27) * prime (j*27) := by
  refine ⟨10424, 4, 32, by decide, by decide, by decide, ?_⟩
  change prime 281448 + 2 = prime 108 * prime 864
  rw [ranked_3973691, ranked_593, ranked_6701]

theorem completed_29 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*29) + 2 = prime (i*29) * prime (j*29) := by
  refine ⟨6722, 2, 42, by decide, by decide, by decide, ?_⟩
  change prime 194938 + 2 = prime 58 * prime 1218
  rw [ranked_2675039, ranked_271, ranked_9871]

theorem completed_31 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*31) + 2 = prime (i*31) * prime (j*31) := by
  refine ⟨3335, 3, 13, by decide, by decide, by decide, ?_⟩
  change prime 103385 + 2 = prime 93 * prime 403
  rw [ranked_1347527, ranked_487, ranked_2767]

theorem completed_36 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*36) + 2 = prime (i*36) * prime (j*36) := by
  refine ⟨7818, 3, 24, by decide, by decide, by decide, ?_⟩
  change prime 281448 + 2 = prime 108 * prime 864
  rw [ranked_3973691, ranked_593, ranked_6701]

theorem completed_39 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*39) + 2 = prime (i*39) * prime (j*39) := by
  refine ⟨2248, 3, 7, by decide, by decide, by decide, ?_⟩
  change prime 87672 + 2 = prime 117 * prime 273
  rw [ranked_1127177, ranked_643, ranked_1753]

theorem completed_42 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*42) + 2 = prime (i*42) * prime (j*42) := by
  refine ⟨7580, 3, 20, by decide, by decide, by decide, ?_⟩
  change prime 318360 + 2 = prime 126 * prime 840
  rw [ranked_4537571, ranked_701, ranked_6473]

theorem completed_43 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*43) + 2 = prime (i*43) * prime (j*43) := by
  refine ⟨2393, 1, 21, by decide, by decide, by decide, ?_⟩
  change prime 102899 + 2 = prime 43 * prime 903
  rw [ranked_1340627, ranked_191, ranked_7019]

theorem completed_46 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*46) + 2 = prime (i*46) * prime (j*46) := by
  refine ⟨5884, 6, 7, by decide, by decide, by decide, ?_⟩
  change prime 270664 + 2 = prime 276 * prime 322
  rw [ranked_3810269, ranked_1783, ranked_2137]

theorem completed_48 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*48) + 2 = prime (i*48) * prime (j*48) := by
  refine ⟨3630, 1, 27, by decide, by decide, by decide, ?_⟩
  change prime 174240 + 2 = prime 48 * prime 1296
  rw [ranked_2369819, ranked_223, ranked_10627]

theorem completed_52 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*52) + 2 = prime (i*52) * prime (j*52) := by
  refine ⟨4657, 2, 15, by decide, by decide, by decide, ?_⟩
  change prime 242164 + 2 = prime 104 * prime 780
  rw [ranked_3379289, ranked_569, ranked_5939]

theorem completed_54 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*54) + 2 = prime (i*54) * prime (j*54) := by
  refine ⟨5212, 2, 16, by decide, by decide, by decide, ?_⟩
  change prime 281448 + 2 = prime 108 * prime 864
  rw [ranked_3973691, ranked_593, ranked_6701]

theorem completed_58 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*58) + 2 = prime (i*58) * prime (j*58) := by
  refine ⟨3361, 1, 21, by decide, by decide, by decide, ?_⟩
  change prime 194938 + 2 = prime 58 * prime 1218
  rw [ranked_2675039, ranked_271, ranked_9871]

end A257926Finite.Legendre.CaseProgress
