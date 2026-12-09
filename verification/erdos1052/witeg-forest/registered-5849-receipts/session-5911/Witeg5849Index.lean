prelude
import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow
import Init.Omega
import Init.Tactics

/-! The finite exponent range and bit value in the registered Erdős 1052 case at 5849. -/

namespace Witeg5849Index

theorem possible_levels {s : Nat} (hs : 1 ≤ s) (dvd : 2^(s+1) ∣ 5849-1) : s = 1 ∨ s = 2 := by
  by_cases bound : s ≤ 2
  · omega
  · have small : 4 ≤ s+1 := by omega
    have multiple : (2:Nat)^4 ∣ 2^(s+1) := (Nat.pow_dvd_pow_iff_le_right (by decide)).2 small
    exact ((by decide : ¬ ((2:Nat)^4 ∣ 5849-1)) (Nat.dvd_trans multiple dvd)).elim


theorem levels_iff (s : Nat) : 1 ≤ s ∧ 2^(s+1) ∣ 5849-1 ↔ s = 1 ∨ s = 2 := by
  constructor
  · intro h
    exact possible_levels h.1 h.2
  · intro h
    rcases h with rfl | rfl <;> decide

theorem bit_at_188 : Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 188 = false := by decide +kernel

#print axioms levels_iff
#print axioms bit_at_188

end Witeg5849Index
