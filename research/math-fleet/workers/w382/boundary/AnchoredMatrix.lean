import ImplicitMatrix

namespace Erdos142Interval90.CrossingMatrix
open FourTermInterval FourTermInterval.Extrema FourTermInterval.AvailabilityCatalogue
open Erdos142Interval90.TruthColumns

/-- Retain a collection of right-hand positions in their original physical coordinates. -/
def rightSeed (fixed : Nat) := append 0 fixed 45

theorem retained_seed {s : Nat → Bool} {fixed : Nat} (range : fixed < 2^45)
    (shared : mask s 45 45 &&& fixed = fixed) :
    ∀ i, (rightSeed fixed).testBit i = true → s i = true := by
  intro i hit
  simp only [rightSeed,append_get] at hit
  by_cases front : i < 45
  · simp [front] at hit
  · rw [if_neg front] at hit
    have inside : i-45 < 45 := by
      apply Nat.lt_of_not_ge
      intro far
      have large := Nat.pow_le_pow_right Nat.zero_lt_two far
      have value := Nat.ge_two_pow_of_testBit hit
      omega
    have actual := congrArg (fun w : Nat => w.testBit (i-45)) shared
    simp only [Nat.testBit_and,hit,Bool.and_true] at actual
    rw [mask_testBit s 45 45 (i-45) inside] at actual
    simpa only [show 45+(i-45)=i by omega] using actual

/-- Rows with a shared right-hand part can rule out unexamined left sites
before the score on the remainder is evaluated. Every rule still refers to
a progression in the original interval of length ninety. -/
theorem upper_of_fixed {s : Nat → Bool} (free : Free s 90)
    (score : Nat → Nat → Nat → Nat) (valid : ValidScore 45 score)
    (internal : Nat → List (ForwardCapped.Rule 90)) (initial : List (ForwardCapped.Rule 90))
    (e : Encoding) (rows : Nat → List (Cut e))
    (represented : Represents e.domain e.column s) (fixed target : Nat)
    (range : fixed < 2^45) (shared : mask s 45 45 &&& fixed = fixed)
    (checked : possible score internal e rows 45 (rightSeed fixed)
      (ForwardCapped.propagate (rightSeed fixed) initial 0) target e.domain = false) :
    count s 0 45 < target := by
  apply Nat.lt_of_not_ge
  intro enough
  obtain ⟨index,live,columns⟩ := represented
  have past := retained_seed range shared
  have empty := ForwardCapped.propagate_sound free past initial 0 (by simp)
  have found := possible_of_selection_in free free score valid internal e rows index columns
    45 (rightSeed fixed) (ForwardCapped.propagate (rightSeed fixed) initial 0) target e.domain
    (by decide) past empty enough live
  exact Bool.noConfusion (checked.symm.trans found)

end Erdos142Interval90.CrossingMatrix
