import CasesThrough150000000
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

theorem ranked_2011 : prime 305 = 2011 := at_small 305 2011 (by decide +kernel)


theorem ranked_76243 : prime 7503 = 76243 := at_small 7503 76243 (by decide +kernel)


private def d153324671 (j : ℕ) : ℕ :=
  (0xa10002315940000468727c0008e144f00011f049d000240d13800048a926c000928651800127f8a200025761420004bb328000099784f800136449e000271993a0004ea22700009ffc4d800140c89a000286c932000517f260000a3ee4b800148c49600029b492a00054ea250000aa624e800156e89c0002b3e1360005745268000af1c4c80016160980002c9392e0005a8f258000b6f44a80016f3c940002e5a1260005d97248000be4c488001808c90000319311e0006381238000cb644680019bb08c00033e69160006971228000d4cc4a0001b11493000378f9240007033244000e1ac480001c7d08f0003a0c91c00075d8234000ee3a460001e40c8b0003ce69140007cdb224000fb744a000204149300041f41240008597244001117c4800022d2c8f000469091c0008fcf23400125484c800259bc980004ccc92e0009be42580013aae4a80028a84940005317126000ae6924800162ba488002cd14900005b3a13a000c03227000190044d800329709a0006726932000d3f5260001ad264b800372d496000718a92a000e9df28c001ea14510003e190a1000802a940001066427c00214864f000442a09d000911315800135e22ac00276065500050f1ca9000a4a39500015e1229c002c8c4530005cda8a5000c1d314800190152d800345225a8006da58b4000dff018e001e41a318003de2c6d000828b8d90010f981dc002683036c005096a63800a5b70b70015b9f94a002cbe6264005e1c247000cf5a481001c1d80f4003bd011b8008330830001118ac560024c4f89600521860f400acab61a00187c8c2400386d782a007e4be02c010f8d4028026a8f402005f5ca0000000000000000000000000000000000000000000000000 >>> (39*j)) % 549755813888
private def c153324671 := Machine.checkedFixedChild fixedCellPi d153324671 153324671

private theorem h153324671_0 : allOK c153324671 35 0 = true := by decide +kernel
private theorem h153324671_1 : allOK c153324671 26 35 = true := by decide +kernel
private theorem h153324671_2 : allOK c153324671 28 61 = true := by decide +kernel
private theorem h153324671_3 : allOK c153324671 27 89 = true := by decide +kernel
private theorem h153324671_4 : allOK c153324671 512 116 = true := by decide +kernel
private theorem h153324671_5 : allOK c153324671 512 628 = true := by decide +kernel
private theorem h153324671_6 : allOK c153324671 333 1140 = true := by decide +kernel

theorem ranked_153324671 : prime 8620703 = 153324671 :=
  rank_from_fixed_cells d153324671 1473 153324671 8620703 (by norm_num1) (by decide +kernel)
    (joinOK 89 1384 0 (joinOK 35 54 0 h153324671_0 (joinOK 26 28 35 h153324671_1 h153324671_2)) (joinOK 539 845 89 (joinOK 27 512 89 h153324671_3 h153324671_4) (joinOK 512 333 628 h153324671_5 h153324671_6))) (by decide +kernel)


theorem completed_61 : ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*61) + 2 = prime (i*61) * prime (j*61) := by
  refine ⟨141323, 5, 123, by decide, by decide, by decide, ?_⟩
  change prime 8620703 + 2 = prime 305 * prime 7503
  rw [ranked_153324671, ranked_2011, ranked_76243]

end A257926Finite.Legendre.CaseProgress
