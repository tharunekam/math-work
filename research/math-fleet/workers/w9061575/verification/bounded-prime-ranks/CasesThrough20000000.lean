import CasesThrough10000000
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

theorem ranked_157 : prime 37 = 157 := at_small 37 157 (by decide +kernel)


theorem ranked_227 : prime 49 = 227 := at_small 49 227 (by decide +kernel)


theorem ranked_353 : prime 71 = 353 := at_small 71 353 (by decide +kernel)


theorem ranked_419 : prime 81 = 419 := at_small 81 419 (by decide +kernel)


theorem ranked_2087 : prime 315 = 2087 := at_small 315 2087 (by decide +kernel)


theorem ranked_2887 : prime 418 = 2887 := at_small 418 2887 (by decide +kernel)


theorem ranked_6427 : prime 836 = 6427 := at_small 836 6427 (by decide +kernel)


theorem ranked_6857 : prime 882 = 6857 := at_small 882 6857 (by decide +kernel)


theorem ranked_39113 : prime 4118 = 39113 := at_small 4118 39113 (by decide +kernel)


theorem ranked_41849 : prime 4374 = 41849 := at_small 4374 41849 (by decide +kernel)


theorem ranked_45887 : prime 4753 = 45887 := at_small 4753 45887 (by decide +kernel)


theorem ranked_118927 : prime 11211 = 118927 := at_small 11211 118927 (by decide +kernel)


private def d10416347 (j : ℕ) : ℕ :=
  (0x1600004ab42b00009d385400014d10a40002a181400005638270000aec05400017220a40002efc14000061a4270000cb284c0001a3109400036a41200007270230000e9984e0001fa209800040c612800088b42400011d2052000288e0a0000552c138000af9826000171604a0002fb2090000649c118000de94290001e4b05000040a409c0008e3613000128ec250002803058000596e08c000bc280d8001aae4140003d7181c00089700240012756028002a07c0200067a98000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c10416347 := Machine.checkedFixedChild fixedCellPi d10416347 10416347

private theorem h10416347_0 : allOK c10416347 451 0 = true := by decide +kernel

theorem ranked_10416347 : prime 690410 = 10416347 :=
  rank_from_fixed_cells d10416347 451 10416347 690410 (by norm_num1) (by decide +kernel)
    h10416347_0 (by decide +kernel)


private def d13806887 (j : ℕ) : ℕ :=
  (0xd40002d001a00005aac330000b9f06400017a40c40002fba180000612c2f0000cd585c0001b3a0b4000372e160000714c2b0000e5f85e0001e780b80003de616800080e02c00010d205600022b50c0000489217800098342e000136e85a0002a1b0b00005634158000b6282a00017b9060000360c0bc0007168170000e9cc2d0001ebe8580003f810ac00085fa150001285031000284786000055e60bc000bcdc1700018a702d0003516858000769808c000f96a0d800235a014000516a81c000b61902400187700280037b340200089640000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c13806887 := Machine.checkedFixedChild fixedCellPi d13806887 13806887

private theorem h13806887_0 : allOK c13806887 512 0 = true := by decide +kernel
private theorem h13806887_1 : allOK c13806887 1 512 = true := by decide +kernel

theorem ranked_13806887 : prime 898363 = 13806887 :=
  rank_from_fixed_cells d13806887 513 13806887 898363 (by norm_num1) (by decide +kernel)
    (joinOK 512 1 0 h13806887_0 h13806887_1) (by decide +kernel)


private def d14310557 (j : ℕ) : ℕ :=
  (0xd40002e801a00005dc4330000bfe86400018680c4000314e18000064902f0000d4c05c0001c390c800039361880007540300000ee385e0001f8d0b8000403016800085b82c000116e06200023f80c00004b3c1780009dd02e000142a85a0002baa0b00005964158000bce82a000189c060000380f0bc00075a2170000f2702d0001fe585800041de0ac0008ae6150001332c3100029c4860000590d0bc000c3d417000198d83600037088580007aea08c00102880d80024a5414000546181c000bcc502400195aa0280039bac020008e660000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c14310557 := Machine.checkedFixedChild fixedCellPi d14310557 14310557

private theorem h14310557_0 : allOK c14310557 512 0 = true := by decide +kernel
private theorem h14310557_1 : allOK c14310557 9 512 = true := by decide +kernel

theorem ranked_14310557 : prime 928935 = 14310557 :=
  rank_from_fixed_cells d14310557 521 14310557 928935 (by norm_num1) (by decide +kernel)
    (joinOK 512 9 0 h14310557_0 h14310557_1) (by decide +kernel)


private def d17534729 (j : ℕ) : ℕ :=
  (0x1c000066fc370000d2a86c0001ae50e8000380a1c80007118380000e8606e0001d9a0d80003bda1a80007a24340001030072000226d0e000045d01b80008f6036000123506a00026b30d00004eb8198000a3ec3200015630620002c210c00005c78178000c1e03500018c486800035ae0cc0006de4190000e840310001e4886000044fe0bc00090a41700012a3835000273086800050e60cc000aaa2190001792831000334c0720006d520e0000f02a1b8001f56436000436f058000969e08c0013ca40d8002ce3814000676081c000e738024001f1060280046bc402000ae7b8000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c17534729 := Machine.checkedFixedChild fixedCellPi d17534729 17534729

private theorem h17534729_0 : allOK c17534729 512 0 = true := by decide +kernel
private theorem h17534729_1 : allOK c17534729 57 512 = true := by decide +kernel

theorem ranked_17534729 : prime 1123470 = 17534729 :=
  rank_from_fixed_cells d17534729 569 17534729 1123470 (by norm_num1) (by decide +kernel)
    (joinOK 512 57 0 h17534729_0 h17534729_1) (by decide +kernel)


private def d18554747 (j : ℕ) : ℕ :=
  (0x1c00006c64370000dde0760001c630e80003b141c8000776c380000f5386e0001f440d80003f441a800081183a000111a072000246b0e000049f01b800097d836000134786a00028f20d0000534c198000ad883200016a50620002ebe0dc00061e21b0000cd7c350001a4006800038d80cc000746a190000f62831000200f060000490a0dc000992a1b00013bc035000298306800055b50cc000b4b01900018f703a000364e87200073be108000fe3620800212943600047600580009f5908c0014f140d8002f810140006d5e01c000f4ab0240020df0028004ad9402000b8a20000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c18554747 := Machine.checkedFixedChild fixedCellPi d18554747 18554747

private theorem h18554747_0 : allOK c18554747 512 0 = true := by decide +kernel
private theorem h18554747_1 : allOK c18554747 73 512 = true := by decide +kernel

theorem ranked_18554747 : prime 1184422 = 18554747 :=
  rank_from_fixed_cells d18554747 585 18554747 1184422 (by norm_num1) (by decide +kernel)
    (joinOK 512 73 0 h18554747_0 h18554747_1) (by decide +kernel)


private def d18671537 (j : ℕ) : ℕ :=
  (0xe400035661c00006d0c3c0000df28760001c8f0e80003b6e1c8000781c380000f6986e0001f740d80003fac1a800081f43a000113007200024a40e00004a661b800098cc36000136606a00029320d000053ca198000ae9c3200016c98620002f080dc00062841b0000cec0350001a6b06800039300cc000752c190000f7b4310002044860000497e0dc0009a261b00013dc83500029c586800056400cc000b5d619000192083a00036a20720007476108000ffda20800215e83600047d4858000a05b08c001512c0d8002fcc0140006e0f01c000f6370240021136028004b52002000b9ca0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c18671537 := Machine.checkedFixedChild fixedCellPi d18671537 18671537

private theorem h18671537_0 : allOK c18671537 512 0 = true := by decide +kernel
private theorem h18671537_1 : allOK c18671537 73 512 = true := by decide +kernel

theorem ranked_18671537 : prime 1191474 = 18671537 :=
  rank_from_fixed_cells d18671537 585 18671537 1191474 (by norm_num1) (by decide +kernel)
    (joinOK 512 73 0 h18671537_0 h18671537_1) (by decide +kernel)


theorem completed_37 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*37) + 2 = prime (i*37) * prime (j*37) := by
  refine ⟨32202, 1, 303, by decide, by decide, by decide, ?_⟩
  change prime 1191474 + 2 = prime 37 * prime 11211
  rw [ranked_18671537, ranked_157, ranked_118927]

theorem completed_38 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*38) + 2 = prime (i*38) * prime (j*38) := by
  refine ⟨31169, 11, 22, by decide, by decide, by decide, ?_⟩
  change prime 1184422 + 2 = prime 418 * prime 836
  rw [ranked_18554747, ranked_2887, ranked_6427]

theorem completed_49 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*49) + 2 = prime (i*49) * prime (j*49) := by
  refine ⟨14090, 1, 97, by decide, by decide, by decide, ?_⟩
  change prime 690410 + 2 = prime 49 * prime 4753
  rw [ranked_10416347, ranked_227, ranked_45887]

theorem completed_63 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*63) + 2 = prime (i*63) * prime (j*63) := by
  refine ⟨14745, 5, 14, by decide, by decide, by decide, ?_⟩
  change prime 928935 + 2 = prime 315 * prime 882
  rw [ranked_14310557, ranked_2087, ranked_6857]

theorem completed_71 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*71) + 2 = prime (i*71) * prime (j*71) := by
  refine ⟨12653, 1, 58, by decide, by decide, by decide, ?_⟩
  change prime 898363 + 2 = prime 71 * prime 4118
  rw [ranked_13806887, ranked_353, ranked_39113]

theorem completed_81 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*81) + 2 = prime (i*81) * prime (j*81) := by
  refine ⟨13870, 1, 54, by decide, by decide, by decide, ?_⟩
  change prime 1123470 + 2 = prime 81 * prime 4374
  rw [ranked_17534729, ranked_419, ranked_41849]

end A257926Finite.Legendre.CaseProgress
