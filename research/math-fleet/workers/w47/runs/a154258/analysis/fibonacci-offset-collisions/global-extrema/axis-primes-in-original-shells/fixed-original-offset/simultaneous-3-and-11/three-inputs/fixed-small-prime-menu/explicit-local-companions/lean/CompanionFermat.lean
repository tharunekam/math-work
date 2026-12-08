import CompanionData

set_option maxHeartbeats 0
set_option maxRecDepth 1200000
namespace A154258.LocalCompanion
open A154258.KernelPratt A154258.Pocklington

theorem alternate_composite : ¬ alternate.Prime := by
  have witness : ¬ ((2 : ZMod alternate)^(alternate-1) = 1) := by
    exact power_ne_one (lowBits 11577 (alternate-1)) (by decide +kernel) (by decide +kernel)
  intro prime
  letI : Fact alternate.Prime := ⟨prime⟩
  have nz : (2 : ZMod alternate) ≠ 0 := by decide +kernel
  exact witness (ZMod.pow_card_sub_one_eq_one nz)

#print axioms alternate_composite
end A154258.LocalCompanion
