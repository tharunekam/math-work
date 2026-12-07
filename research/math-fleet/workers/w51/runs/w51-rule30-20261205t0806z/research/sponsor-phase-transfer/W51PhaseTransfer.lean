module

public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeGReplay

@[expose] public section
namespace W51.PhaseTransfer

open Ruliology.CellularAutomata.Rule30MassCounterexamples (feed feedTable)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (period lanes_periodic)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpacedCutoffs (strip strip_bit advance mask)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (drive drive_strip drive_shift)

private theorem feed_bound (t : Nat) : feed t < 4 := by
  have h : ∀ j : Fin 28, feedTable[j.val]! < 4 := by decide +kernel
  exact h ⟨t%28, by omega⟩

private theorem high (q w t j : Nat) (hj : w+2≤j) : (strip q w t).testBit j=false := by
  have mz : (mask w).testBit j=false := by
    simp only [mask,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega : 2≤j),Bool.true_and,decide_eq_false (by omega : ¬j-2<w)]
  have fz (b : Nat) : (feed b).testBit j=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (feed_bound b) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤j)))
  cases t <;> simp only [strip,advance,Nat.testBit_or,Nat.testBit_and,mz,fz,
    Bool.and_false,Bool.false_or]

theorem strip_period (q w t : Nat) : strip q w (t+period w)=strip q w t := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<w+2
  · rw [strip_bit q w _ j h,strip_bit q w t j h,lanes_periodic q w j h t]
  · have hj : w+2≤j := by omega
    rw [high q w _ j hj,high q w t j hj]

/-- An auxiliary row reaching the target's initial strip at a common feed phase
has exactly the same subsequent readings. -/
theorem phase_transfer (q aux w delay age : Nat) (phase : delay%28=0)
    (matches : strip aux w delay=strip q w 0) :
    strip q w age=strip aux w (delay+age) := by
  have shift := drive_shift w (strip aux w delay) 0 age delay phase
  rw [Nat.add_zero] at shift
  calc
    strip q w age=drive w age 0 (strip q w 0) := by
      simpa only [Nat.zero_add] using (drive_strip w q 0 age).symm
    _ = drive w age delay (strip aux w delay) := by rw [←matches,shift]
    _ = strip aux w (delay+age) := drive_strip w aux delay age

/-- A short nonnegative evolution recovers a later positive physical sample. -/
theorem rotate_twice (q aux w delay age short : Nat) (phase : delay%28=0)
    (matches : strip aux w delay=strip q w 0)
    (eqn : delay+age=(short+period w)+period w) :
    strip q w age=strip aux w short := by
  rw [phase_transfer q aux w delay age phase matches,eqn,strip_period,strip_period]

#print axioms strip_period
#print axioms phase_transfer
#print axioms rotate_twice
end W51.PhaseTransfer
