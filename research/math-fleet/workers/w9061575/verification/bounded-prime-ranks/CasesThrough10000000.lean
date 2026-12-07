import CasesThrough5000000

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

theorem ranked_149 : prime 35 = 149 := at_small 35 149 (by decide +kernel)


theorem ranked_211 : prime 47 = 211 := at_small 47 211 (by decide +kernel)


theorem ranked_659 : prime 120 = 659 := at_small 120 659 (by decide +kernel)


theorem ranked_977 : prime 165 = 977 := at_small 165 977 (by decide +kernel)


theorem ranked_1493 : prime 238 = 1493 := at_small 238 1493 (by decide +kernel)


theorem ranked_1627 : prime 258 = 1627 := at_small 258 1627 (by decide +kernel)


theorem ranked_3697 : prime 516 = 3697 := at_small 516 3697 (by decide +kernel)


theorem ranked_5981 : prime 782 = 5981 := at_small 782 5981 (by decide +kernel)


theorem ranked_7829 : prime 990 = 7829 := at_small 990 7829 (by decide +kernel)


theorem ranked_13499 : prime 1600 = 13499 := at_small 1600 13499 (by decide +kernel)


theorem ranked_30469 : prime 3290 = 30469 := at_small 3290 30469 (by decide +kernel)


theorem ranked_52391 : prime 5355 = 52391 := at_small 5355 52391 (by decide +kernel)


theorem ranked_59183 : prime 5984 = 59183 := at_small 5984 59183 (by decide +kernel)


private def d6015017 (j : ℕ) : ℕ :=
  (0x660000dc20c80001bd618800039a436000077486a0000f4e0d00001fdc198000427832000087706200012480c000025501780004e982e0000a3705a000173c0b400030bc1980006474320000d370620001b490c0000398e1800007f7837000115a06c000250a0d4000519a1a8000aa983e00016ff87a00033820f00006c821e0000f6783600023820580004f6a08c000aa9e0e8001847c160003bdc81c000848901c0015d620180037d0401000848d0000000000 >>> (39*j)) % 549755813888
private def c6015017 := Machine.checkedChild cellPi d6015017 6015017

private theorem h6015017_0 : allOK c6015017 358 0 = true := by decide +kernel

theorem ranked_6015017 : prime 413832 = 6015017 :=
  rank_from_cells d6015017 358 6015017 413832 (by norm_num1) (by decide +kernel)
    h6015017_0 (by decide +kernel)


private def d6428957 (j : ℕ) : ℕ :=
  (0x3400006f70660000e9f0e00001d941b80003d403600007ee86a00010500d000021ee198000471032000090e862000137d0c000027d817800053fc2e0000aed06a00018e10d0000342c1980006b8c320000e200620001d320c00003d9a180000885437000128e86c00027a20fc00057401f8000b6783e000189a87a00037110f400074041e8001076c3600025f385800054de08c000b6640f80019f38160003ffa81c0008da301c0017578018003ba74010008dac0000000000 >>> (39*j)) % 549755813888
private def c6428957 := Machine.checkedChild cellPi d6428957 6428957

private theorem h6428957_0 : allOK c6428957 365 0 = true := by decide +kernel

theorem ranked_6428957 : prime 440249 = 6428957 :=
  rank_from_cells d6428957 365 6428957 440249 (by norm_num1) (by decide +kernel)
    h6428957_0 (by decide +kernel)


private def d7648931 (j : ℕ) : ℕ :=
  (0xf00001fa01d800040903a000082887200011320e000022e21b8000484436000096006a000134b0d000028361980005428320000ab8864000172e0c40002f6c1b80006430360000d0c86c0001da40d40003e1e1a000080403b00010db07400022d50e400049781c8000a2a44200016240820002f4b100000680e200000d96c3f0001d4f094000419812c0008a20208001399c380002d2306000064f209c000d8f40f8001ede0190004c1e81c000a88901c001bc520180046f9401000a88f0000000000 >>> (39*j)) % 549755813888
private def c7648931 := Machine.checkedChild cellPi d7648931 7648931

private theorem h7648931_0 : allOK c7648931 397 0 = true := by decide +kernel

theorem ranked_7648931 : prime 517671 = 7648931 :=
  rank_from_cells d7648931 397 7648931 517671 (by norm_num1) (by decide +kernel)
    h7648931_0 (by decide +kernel)


private def d7752971 (j : ℕ) : ℕ :=
  (0x7a0000fdc0f0000200a1d800041603a0000840872000116f0e0000234e1b8000493436000097e06a000138a0d000028c61980005540320000ae2864000177d0e000030161b80006588360000d3806c0001e0a0d40003efe1e000081fc3b0001118074000234d0e40004a80210000a4d84200016740820002fee1000006976200000dc7c3f0001db5098000427d12c0008bf22080013dc4380002dbf060000665409c000dbe00f8001f49c190004d2801c000aad401c001c2680180047f0001000aad98000000000 >>> (39*j)) % 549755813888
private def c7752971 := Machine.checkedChild cellPi d7752971 7752971

private theorem h7752971_0 : allOK c7752971 399 0 = true := by decide +kernel

theorem ranked_7752971 : prime 524224 = 7752971 :=
  rank_from_cells d7752971 399 7752971 524224 (by norm_num1) (by decide +kernel)
    h7752971_0 (by decide +kernel)


private def d7806257 (j : ℕ) : ℕ :=
  (0x7a0000ff60f0000203e1d800041b03a000084d872000118b0e000023841b800049a836000098f86a00013ac0d0000290c19800055e8320000af406400017a90e000030721b80006640360000d4c86c0001e3e0d40003f7a1e000082f43b0001138074000238b0e40004b08210000a60042000169f08200030451040006a34200000de103f0001ded09800042f112c0008cee2080013fec380002e10060000670809c000dd640f8001f818190004dae81c000ac0001c001c57c01800486e401000ac070000000000 >>> (39*j)) % 549755813888
private def c7806257 := Machine.checkedChild cellPi d7806257 7806257

private theorem h7806257_0 : allOK c7806257 401 0 = true := by decide +kernel

theorem ranked_7806257 : prime 527555 = 7806257 :=
  rank_from_cells d7806257 401 7806257 527555 (by norm_num1) (by decide +kernel)
    h7806257_0 (by decide +kernel)


private def d8895839 (j : ℕ) : ℕ :=
  (0x3e000088487a00011ff0f0000245c1d80004a2c3a000096387200013d10e0000283a1b80005384360000add86a00016620f00002ec01d800061e03a0000c7e8720001afd0e000037301c0000749c370000f2887c000228c0f400048821e000095883c00013a9888000289811000055b0218000bdb44300019d10840003714130000793c260000fd5c4d000222289a0004c52130000a0a62180016ca03a000347c86400075620a4000fc480f80023e5819000588501c000c40101c00204c001800528a801000c4098000000000 >>> (39*j)) % 549755813888
private def c8895839 := Machine.checkedChild cellPi d8895839 8895839

private theorem h8895839_0 : allOK c8895839 424 0 = true := by decide +kernel

theorem ranked_8895839 : prime 595960 = 8895839 :=
  rank_from_cells d8895839 424 8895839 595960 (by norm_num1) (by decide +kernel)
    h8895839_0 (by decide +kernel)


private def d8929631 (j : ℕ) : ℕ :=
  (0x3e000088d07a000120e0f0000247c1d80004a703a000096c87200013e40e000028601b800053e4360000ae886a00016790f00002ef01d800062483a0000c8a0720001b160e0000376a1c00007508370000f3907c00022ad0f400048c81e000096283c00013bb88800028bb1100005602218000be5c4300019e7084000374913000079b2260000fe584d000224309a0004c9c130000a1462180016dfc3a00034b106400075d90a4000fd3c0f800240881900058dc01c000c4c201c00206ba0180052dac01000c4c80000000000 >>> (39*j)) % 549755813888
private def c8929631 := Machine.checkedChild cellPi d8929631 8929631

private theorem h8929631_0 : allOK c8929631 424 0 = true := by decide +kernel

theorem ranked_8929631 : prime 598094 = 8929631 :=
  rank_from_cells d8929631 424 8929631 598094 (by norm_num1) (by decide +kernel)
    h8929631_0 (by decide +kernel)


theorem completed_32 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*32) + 2 = prime (i*32) * prime (j*32) := by
  refine ⟨16382, 1, 187, by decide, by decide, by decide, ?_⟩
  change prime 524224 + 2 = prime 32 * prime 5984
  rw [ranked_7752971, ranked_131, ranked_59183]

theorem completed_33 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*33) + 2 = prime (i*33) * prime (j*33) := by
  refine ⟨15687, 5, 30, by decide, by decide, by decide, ?_⟩
  change prime 517671 + 2 = prime 165 * prime 990
  rw [ranked_7648931, ranked_977, ranked_7829]

theorem completed_34 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*34) + 2 = prime (i*34) * prime (j*34) := by
  refine ⟨17591, 7, 23, by decide, by decide, by decide, ?_⟩
  change prime 598094 + 2 = prime 238 * prime 782
  rw [ranked_8929631, ranked_1493, ranked_5981]

theorem completed_35 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*35) + 2 = prime (i*35) * prime (j*35) := by
  refine ⟨15073, 1, 153, by decide, by decide, by decide, ?_⟩
  change prime 527555 + 2 = prime 35 * prime 5355
  rw [ranked_7806257, ranked_149, ranked_52391]

theorem completed_40 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*40) + 2 = prime (i*40) * prime (j*40) := by
  refine ⟨14899, 3, 40, by decide, by decide, by decide, ?_⟩
  change prime 595960 + 2 = prime 120 * prime 1600
  rw [ranked_8895839, ranked_659, ranked_13499]

theorem completed_47 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*47) + 2 = prime (i*47) * prime (j*47) := by
  refine ⟨9367, 1, 70, by decide, by decide, by decide, ?_⟩
  change prime 440249 + 2 = prime 47 * prime 3290
  rw [ranked_6428957, ranked_211, ranked_30469]

theorem completed_86 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*86) + 2 = prime (i*86) * prime (j*86) := by
  refine ⟨4812, 3, 6, by decide, by decide, by decide, ?_⟩
  change prime 413832 + 2 = prime 258 * prime 516
  rw [ranked_6015017, ranked_1627, ranked_3697]

end A257926Finite.Legendre.CaseProgress
