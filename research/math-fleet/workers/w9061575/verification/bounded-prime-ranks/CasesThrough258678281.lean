import CasesThrough230000000
import ProgressFixedRank

namespace A257926Finite.Legendre.CaseProgress

open OMA.S_oeis_a257926
open A257926Finite.Legendre.CheckedProgress

private theorem at_small (rank p : ℕ) (h : p < 200000 ∧ 0 < rank ∧
    primePrefix p = rank-1 ∧ primePrefix (p+1) = rank) : prime rank = p := by
  obtain ⟨hb, hr, h0, h1⟩ := h
  have c0 := (primePrefix_correct (n:=p) (by omega)).trans h0
  have c1 := (primePrefix_correct (n:=p+1) (by omega)).trans h1
  have hp : p.Prime := (Nat.count_succ_eq_succ_count_iff (p:=Nat.Prime) (n:=p)).mp (by omega)
  exact prime_at_of_count hp c0

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem ranked_401 : prime 79 = 401 := at_small 79 401 (by decide +kernel)


private def d645083 (j : ℕ) : ℕ :=
  (0x780000e240e00001e301a00003f603000008a405800011f80a000026981200005630200000b5803800019d80600003be00a000086a010000122c018000298802000066c8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c645083 := Machine.checkedFixedChild fixedCellPi d645083 645083

private theorem h645083_0 : allOK c645083 134 0 = true := by decide +kernel

theorem ranked_645083 : prime 52456 = 645083 :=
  rank_from_fixed_cells d645083 134 645083 52456 (by norm_num1) (by decide +kernel)
    h645083_0 (by decide +kernel)


private def d258678281 (j : ℕ) : ℕ :=
  (0x1d8000458f3ac0008b4a75000117bce900023151d0000464139c0008e567300011ec4e5000242e1c800048bb38c00091b871000124c8ea00024bf9d200049b93a000094c87380012b50e600025969ca0004b8b390000985671800132a0e200026a21c20004d643800009d8e6f80013cecde00027cf9ba000501c370000a0fc6d80014398da00028929b2000514b360000a3146b80014b74d600029a21aa000536b350000a8526980015140d20002a8e1b6000558b368000ab606c800159c8d80002b519ae000571e358000aee66a80016190d40002c701a60005982348000b40a6880016a3cd00002d7619e0005c30338000b97c6680017500cc0002ed21960005e5b328000be9e6480018050c8000304198e0006275318000c5b86280018c28c400031bb98600064e7308000cab0608001964cc000032ff97e000679d2f8000d1725e8001a3f0bc00034be17600069b6314000d5ec620001acecc3000365b1840006e06304000dfae600001c184bf00038bb17c00072052f4000e5be5e0001d008bb0003a4d974000757e2e4000ecd65c0001de78b70003c8d1840007a64304000f7e4600001f528bf0003f2797c0007f032f400102425e00020618bb000415097400083c32e400108e85c00021350b7000436196c000893a2d4001136e6080022a54c000045f997e0008d542f80011bc05e80023db0bc000487017600093652e800129fe5c80025680b80004ba716e00098ff2d800137ec5a80027780b400051b5966000a4552c800150c6588002aaacbe000562d97a000af852f000162985d8002d240ba0005ccc972000bb992e000179c25b8002fbb8b6000616e16a000c6062d000190da5980032ee0b2000669b180000d2c02fc001a8ca5f000368dcbd0006fa3178000e23c2ec001cf865d0003b0e8b900077ce970000f44e2dc001f2865b0003ff48b500082a0168001094f2cc002178459000453e4c10008d9898000129392fc0025cca5f0004c678bd0009b8197800147a82ec002aa085d00056434b9000afe51920016965320002dbb0648005e0b4c8000c18618e0018e8536800342ea6c80069cdcd8000da579b2001bed13ac0038a7c7500074010e9000f6d41fc0020ef83f40042f207e000898911000117aa2220025240440004b990890009d84116001489ca2a002a6094b000589ea97000b9a192d0017aed26000332b54c800689ee99800dc8251c001ca8a2200040f8e3f40087e767800117690dd00249f99a0004b6a8310009e9d25a8015d7d4a8002f64c12a0064d4f24000dd3003f801cd3e474003e0370c2008a7b413c01234841c8029500c24005f34682a00d517702c01ca27602804139700200a0e2e8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c258678281 := Machine.checkedFixedChild fixedCellPi d258678281 258678281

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

theorem ranked_258678281 : prime 14127728 = 258678281 :=
  rank_from_fixed_cells d258678281 1866 258678281 14127728 (by norm_num1) (by decide +kernel)
    (joinOK 131 1735 0 (joinOK 66 65 0 (joinOK 30 36 0 h258678281_0 (joinOK 15 21 30 h258678281_1 h258678281_2)) (joinOK 22 43 66 h258678281_3 (joinOK 22 21 88 h258678281_4 h258678281_5))) (joinOK 58 1677 131 (joinOK 21 37 131 h258678281_6 (joinOK 19 18 152 h258678281_7 h258678281_8)) (joinOK 923 754 189 (joinOK 411 512 189 h258678281_9 h258678281_10) (joinOK 512 242 1112 h258678281_11 h258678281_12)))) (by decide +kernel)

/-- The 86 positive indices from the accepted finite reduction. -/

theorem completed_79 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*79) + 2 = prime (i*79) * prime (j*79) := by
  refine ⟨178832, 1, 664, by decide, by decide, by decide, ?_⟩
  change prime 14127728 + 2 = prime 79 * prime 52456
  rw [ranked_258678281, ranked_401, ranked_645083]

theorem all_completed : OMA.R_oeis_a257926_R1.H1 := by
  intro n lo hi
  interval_cases n
  · exact completed_1
  · exact completed_2
  · exact completed_3
  · exact completed_4
  · exact completed_5
  · exact completed_6
  · exact completed_7
  · exact completed_8
  · exact completed_9
  · exact completed_10
  · exact completed_11
  · exact completed_12
  · exact completed_13
  · exact completed_14
  · exact completed_15
  · exact completed_16
  · exact completed_17
  · exact completed_18
  · exact completed_19
  · exact completed_20
  · exact completed_21
  · exact completed_22
  · exact completed_23
  · exact completed_24
  · exact completed_25
  · exact completed_26
  · exact completed_27
  · exact completed_28
  · exact completed_29
  · exact completed_30
  · exact completed_31
  · exact completed_32
  · exact completed_33
  · exact completed_34
  · exact completed_35
  · exact completed_36
  · exact completed_37
  · exact completed_38
  · exact completed_39
  · exact completed_40
  · exact completed_41
  · exact completed_42
  · exact completed_43
  · exact completed_44
  · exact completed_45
  · exact completed_46
  · exact completed_47
  · exact completed_48
  · exact completed_49
  · exact completed_50
  · exact completed_51
  · exact completed_52
  · exact completed_53
  · exact completed_54
  · exact completed_55
  · exact completed_56
  · exact completed_57
  · exact completed_58
  · exact completed_59
  · exact completed_60
  · exact completed_61
  · exact completed_62
  · exact completed_63
  · exact completed_64
  · exact completed_65
  · exact completed_66
  · exact completed_67
  · exact completed_68
  · exact completed_69
  · exact completed_70
  · exact completed_71
  · exact completed_72
  · exact completed_73
  · exact completed_74
  · exact completed_75
  · exact completed_76
  · exact completed_77
  · exact completed_78
  · exact completed_79
  · exact completed_80
  · exact completed_81
  · exact completed_82
  · exact completed_83
  · exact completed_84
  · exact completed_85
  · exact completed_86

end A257926Finite.Legendre.CaseProgress
