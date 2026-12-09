import ResidualSixUniform4d7f
import ResidualSixLow7x4d7f
import ResidualSixBandCase7x4d7f

/-! The complete sorted-support classification at numerator 7. -/

namespace ResidualEffectiveBound

theorem six_prime_list_7_iff (a : Nat) (ps : List Nat) :
    sixPrimeListResidual4d7f 7 3 a ps ↔ a = 6 ∧ ps = [3,5,13] := by
  constructor
  · intro h
    have m := six_prime_list_mem_low_band (by decide) h bandSix7Value4d7f
    rw [six_first72_7, List.mem_singleton] at m
    exact ⟨congrArg Prod.fst m, congrArg Prod.snd m⟩
  · rintro ⟨rfl,rfl⟩
    exact six_list_witness_7

end ResidualEffectiveBound
