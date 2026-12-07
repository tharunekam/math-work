import CasesThrough80000000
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

theorem ranked_911 : prime 156 = 911 := at_small 156 911 (by decide +kernel)


theorem ranked_5171 : prime 689 = 5171 := at_small 689 5171 (by decide +kernel)


theorem ranked_19661 : prime 2226 = 19661 := at_small 2226 19661 (by decide +kernel)


theorem ranked_94613 : prime 9126 = 94613 := at_small 9126 94613 (by decide +kernel)


private def d86192441 (j : ℕ) : ℕ :=
  (0xe0000442c1bc000898c37000116c06d00023008d8000478f1ac0008fea350001270472000259d0e20004bfb1c00009b3e3780013b9c6e00027ec0da00051551b0000a57a35800152c86a0002b2a0d200057901a0000b09e3880016cb4700002e880de00061891b8000c63236800190806c00032e20d60006b071a8000dea8348001c27c6800039618ce00075ea1c4000eecc380001eb0c6f0003f248dc00082021b4001106a360002286877000473b0ec00091d41d400127f23a00025e447300050a80fe000ac601f80015eaa3e8002d0ac7c0005ba60f6000c2f81e80018d1e3c80033c2c780006c1390a000df35210001d352418003d3d4820007d259200010ecd23c0022a1847000491848d000982611800159a226c002d3dc4d0005d16c99000c361130001927f21c0034f043c80074ad86a000fd278bc0021a7414c0049d282380099e503e0014aef06c002e2d30c0006118814800dc49020001fb8b82a0046ff202c0098a5c028015bb680200359bb0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c86192441 := Machine.checkedFixedChild fixedCellPi d86192441 86192441

private theorem h86192441_0 : allOK c86192441 44 0 = true := by decide +kernel
private theorem h86192441_1 : allOK c86192441 83 44 = true := by decide +kernel
private theorem h86192441_2 : allOK c86192441 512 127 = true := by decide +kernel
private theorem h86192441_3 : allOK c86192441 506 639 = true := by decide +kernel

theorem ranked_86192441 : prime 5009004 = 86192441 :=
  rank_from_fixed_cells d86192441 1145 86192441 5009004 (by norm_num1) (by decide +kernel)
    (joinOK 127 1018 0 (joinOK 44 83 0 h86192441_0 h86192441_1) (joinOK 512 506 127 h86192441_2 h86192441_3)) (by decide +kernel)


private def d101667029 (j : ℕ) : ℕ :=
  (0x3d00011a447900023860f0000481d1dc00091663b000127647e00025c30fa0004c201f000098ee3d8001347c7a00027380f20004f7f1e0000a08e3b800145587600028e10ea00053aa1d0000a85439800159187c0002c098f600059201e8000b6123c80017280780002eec0ee0005f961d8000c2b03a80018f147400032d50e600067261c8000d014388001ada87000036e28f400073161e4000ea043c0001d8dc770003c210ec0007e971d4001076e3a000214dc7300043e88fc0008b731f40011a4e3e000244887b0004aad0f400099ba218001423e4280028d94840005458906000aca22080015e4a408002cd74800005f780fe000cbf91f80019ebe45800354bc8a0006c6f912000e69c220001d5a2438003d374860007fcf12800107ee24c002285a490004866c9100093eb1200013ff123c0028ea04f0005657c9d000b3b5938001981d26c003565c4d0006dd78ac000e680134001dad0224003e7083e800899706e0012a858c40027b0315c00570a825800b579843001864a87c00367490d800728401600103d182000256a682a0053bdc02c00b40f6028019a25802003f3b98000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c101667029 := Machine.checkedFixedChild fixedCellPi d101667029 101667029

private theorem h101667029_0 : allOK c101667029 41 0 = true := by decide +kernel
private theorem h101667029_1 : allOK c101667029 33 41 = true := by decide +kernel
private theorem h101667029_2 : allOK c101667029 512 74 = true := by decide +kernel
private theorem h101667029_3 : allOK c101667029 512 586 = true := by decide +kernel
private theorem h101667029_4 : allOK c101667029 134 1098 = true := by decide +kernel

theorem ranked_101667029 : prime 5851889 = 101667029 :=
  rank_from_fixed_cells d101667029 1232 101667029 5851889 (by norm_num1) (by decide +kernel)
    (joinOK 74 1158 0 (joinOK 41 33 0 h101667029_0 h101667029_1) (joinOK 512 646 74 h101667029_2 (joinOK 512 134 586 h101667029_3 h101667029_4))) (by decide +kernel)


theorem completed_53 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*53) + 2 = prime (i*53) * prime (j*53) := by
  refine ⟨110413, 13, 42, by decide, by decide, by decide, ?_⟩
  change prime 5851889 + 2 = prime 689 * prime 2226
  rw [ranked_101667029, ranked_5171, ranked_19661]

theorem completed_78 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*78) + 2 = prime (i*78) * prime (j*78) := by
  refine ⟨64218, 2, 117, by decide, by decide, by decide, ?_⟩
  change prime 5009004 + 2 = prime 156 * prime 9126
  rw [ranked_86192441, ranked_911, ranked_94613]

end A257926Finite.Legendre.CaseProgress
