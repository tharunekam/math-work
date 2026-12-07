import LeftTierFourteen
import ImplicitTwelve

namespace Erdos142Interval90.LeftTierFourteen
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.TruthColumns

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem continuations : catalogue.all ImplicitTwelve.good = true := by decide +kernel

/-- The physical 22+19 configuration is impossible throughout the full fourteen-point tail tier. -/
theorem right_le_eighteen {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 22) (tail : count s 22 23 = 14) : count s 45 45 ≤ 18 := by
  have short : Free s 45 := by
    intro a d pos room p q r t
    exact free a d pos (by omega) p q r t
  have known : Known s (mask s 0 45) := by
    intro i hit
    by_cases early : i < 45
    · have same := mask_testBit s 0 45 i early
      rw [Nat.zero_add] at same
      exact ⟨by omega,same.symm.trans hit⟩
    · have small := mask_bounded s 0 45
      have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega)))
      exact False.elim (Bool.noConfusion (hit.symm.trans off))
  exact ImplicitTwelve.from_list continuations (covered short left tail) free known

theorem physical_upper {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 22) (tail : count s 22 23 = 14) : count s 0 90 ≤ 40 := by
  have bound := right_le_eighteen free left tail
  have joined := count_append s 0 45 45
  change count s 0 90 = count s 0 45 + count s 45 45 at joined
  omega

#print axioms physical_upper
end Erdos142Interval90.LeftTierFourteen
