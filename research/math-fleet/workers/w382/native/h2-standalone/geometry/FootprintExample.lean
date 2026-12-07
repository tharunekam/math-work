import RightFootprintOmission
import ForwardCap44
import PackedFree

namespace Erdos142Interval90.RightFootprint
open FourTermInterval FourTermInterval.Capped Erdos142Interval90.PhysicalDecision

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem last26 (s : Nat → Bool) (free : Free s 90) : count s 64 26 ≤ 15 := by
  exact bound_sound ForwardCap44.all free 64 26 (by decide)

private theorem cut19 : Covers 19 (intervalPossible 19 19 15) :=
  interval_covers 19 19 15 (by decide) last26

private def lowerPair : Certificate := .pair 36 8 7 15 .leaf .leaf
private def exampleTree : Certificate := .pair 35 7 4 11 lowerPair lowerPair

/-- Every physical board extending these fourteen left sites has at most eighteen right sites. -/
theorem fourteen_left_suffix_le18 {s : Nat → Bool} (free : Free s 90)
    (held : Known s 32538911315200) : count s 45 45 ≤ 18 := by
  have missing := accepts cut19 exampleTree 32538911315200 (initial 32538911315200) (by decide +kernel)
  exact Nat.le_of_lt_succ (bound free held missing)

private def sharpTree : Erdos142Interval90.PhysicalDecision.Certificate :=
  (.split 60 (.split 49 (.split 52 (.split 56 (.leaf [18,20,7]) (.split 82 (.split 88 (.leaf [19,4,20,2]) (.leaf [20,10,15])) (.leaf [20,5,20]))) (.split 56 (.split 63 (.leaf [20,5,20]) (.split 64 (.leaf [20,18,7]) (.leaf [18,14,13]))) (.split 63 (.split 64 (.leaf [20,9,16]) (.leaf [20,20,5])) (.split 85 (.split 84 (.leaf [18,20,7]) (.leaf [20,20,5])) (.leaf [20,10,15]))))) (.split 52 (.split 63 (.split 64 (.leaf [20,20,5]) (.leaf [20,20,5])) (.split 64 (.leaf [18,20,7]) (.split 65 (.leaf [19,20,6]) (.split 67 (.leaf [20,20,5]) (.split 71 (.leaf [20,20,5]) (.leaf [19,20,6])))))) (.split 63 (.split 64 (.leaf [20,5,20]) (.split 66 (.leaf [20,20,5]) (.leaf [20,5,20]))) (.split 85 (.split 68 (.split 64 (.leaf [20,20,5]) (.split 66 (.leaf [19,11,15]) (.leaf [19,16,10]))) (.leaf [19,20,6])) (.leaf [18,20,7]))))) (.split 49 (.leaf [11,14,20]) (.split 63 (.leaf [19,20,6]) (.split 64 (.leaf [18,20,7]) (.split 65 (.leaf [19,20,6]) (.split 67 (.leaf [19,20,6]) (.leaf [15,18,12])))))))

theorem fourteen_left_suffix_le17 {s : Nat → Bool} (free : Free s 90)
    (held : Known s 32538911315200) : count s 45 45 ≤ 17 :=
  Erdos142Interval90.PhysicalMaskedDecision.sound free sharpTree 17 32538911315200 0 held
    (by intro i bit; simp at bit) (by decide +kernel)

def witness : Nat := 1096877557922939405793760512

private theorem witness_held : Known witness.testBit 32538911315200 := by
  have sites : ∀ i : Fin 90, (32538911315200 : Nat).testBit i.val = true →
      witness.testBit i.val = true := by decide +kernel
  intro i hit
  by_cases inside : i < 90
  · exact ⟨inside, sites ⟨i,inside⟩ hit⟩
  · have below := Nat.lt_of_lt_of_le (by decide : 32538911315200 < 2^90)
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 90 ≤ i by omega))
    exact False.elim (Bool.noConfusion (hit.symm.trans (Nat.testBit_lt_two_pow below)))

theorem sharp_at_17 : ∃ s : Nat → Bool, Free s 90 ∧ Known s 32538911315200 ∧ count s 45 45 = 17 := by
  exact ⟨witness.testBit, PackedFree.sound 90 witness (by decide +kernel), witness_held, by decide +kernel⟩

#print axioms fourteen_left_suffix_le18
#print axioms fourteen_left_suffix_le17
#print axioms sharp_at_17
end Erdos142Interval90.RightFootprint
