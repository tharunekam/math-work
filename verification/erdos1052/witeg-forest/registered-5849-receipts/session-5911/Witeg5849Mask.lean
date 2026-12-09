import Mathlib.Data.Nat.Prime.Defs

/-! Evaluate the literal registered H3 bit at 5849 and bound its auxiliary exponent. -/

namespace Witeg5849Mask

set_option maxRecDepth 131072 in
set_option maxHeartbeats 10000000 in
theorem prime_rank :
    (List.range 5849).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime)) = 188 := by
  rw [Nat.decidablePrime_csimp]
  decide +kernel

theorem rejected_bit :
    Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032
      ((List.range 5849).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime))) = false := by
  rw [prime_rank]
  decide

theorem possible_levels {s : Nat} (hs : 1 ≤ s) (dvd : 2^(s+1) ∣ 5849-1) : s = 1 ∨ s = 2 := by
  by_contra other
  have small : 4 ≤ s+1 := by omega
  have multiple : (2:Nat)^4 ∣ 2^(s+1) := (Nat.pow_dvd_pow_iff_le_right (by decide)).2 small
  exact (by decide : ¬ ((2:Nat)^4 ∣ 5849-1)) (Nat.dvd_trans multiple dvd)

#print axioms prime_rank
#print axioms rejected_bit
#print axioms possible_levels

end Witeg5849Mask
