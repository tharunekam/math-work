import ReflectedExterior

namespace Erdos142Interval90.SharpExterior5359
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.SparseMidpoint (Known)
open Erdos142Interval90.InteriorCapacity (sum_blocks)
open Erdos142Interval90.ExteriorPartition (Excluded)
open Erdos142Interval90.ProtectedThinning (dominates)
open Erdos142Interval90.ReflectedExterior (reverseMask transport)

def required : Nat := 1063854721260873673741434933
def absent : Nat := 154742504910672534362390538
def otherRequired : Nat := 831740963894864872197849147
def otherAbsent : Nat := 386856262276681335905976324
def witness : Nat := 1066996438249579566853288629

set_option maxHeartbeats 0
set_option maxRecDepth 131072

private theorem flip {l r : Nat} (h : Excluded r l otherRequired otherAbsent) :
    Excluded l r required absent := by
  have positives : reverseMask required = otherRequired := by decide +kernel
  have negatives : reverseMask absent = otherAbsent := by decide +kernel
  apply transport
  simpa only [positives,negatives] using h

/-- Eight physical exclusions suffice for a sharp upper bound with no population assumptions. -/
theorem upper_of_cases
    (l24 : Excluded 24 5 required absent) (r24 : Excluded 24 4 otherRequired otherAbsent)
    (l23 : Excluded 23 18 required absent) (r23 : Excluded 23 18 otherRequired otherAbsent)
    (l22 : Excluded 22 19 required absent) (r22 : Excluded 22 19 otherRequired otherAbsent)
    (l21 : Excluded 21 20 required absent) (r21 : Excluded 21 20 otherRequired otherAbsent)
    {s : Nat → Bool} (free : Free s 90) (known : Known s 90 required)
    (off : ∀ i < 90, absent.testBit i = true → s i = false) : count s 0 90 ≤ 40 := by
  have leftFixed : count required.testBit 0 45 = 4 := by decide +kernel
  have rightFixed : count required.testBit 45 45 = 5 := by decide +kernel
  have subset (i : Nat) (h : required.testBit i = true) := (known i h).2
  have minLeft := count_monotone subset 0 45
  have minRight := count_monotone subset 45 45
  have forbid {l r : Nat} (h : Excluded l r required absent) (hl : 4 ≤ l) (hr : 5 ≤ r) :
      ¬(l ≤ count s 0 45 ∧ r ≤ count s 45 45) := by
    rintro ⟨enoughL,enoughR⟩
    exact dominates h (by omega) (by omega) free enoughL enoughR known off
  have a := forbid l24 (by decide) (by decide)
  have b := forbid (flip r24) (by decide) (by decide)
  have c := forbid l23 (by decide) (by decide)
  have d := forbid (flip r23) (by decide) (by decide)
  have e := forbid l22 (by decide) (by decide)
  have f := forbid (flip r22) (by decide) (by decide)
  have g := forbid l21 (by decide) (by decide)
  have h := forbid (flip r21) (by decide) (by decide)
  have split := sum_blocks s 0 45 45
  omega

private theorem witness_free : Free witness.testBit 90 := by
  have tested : (List.range 90).all (fun i => (List.range' 1 29).all (fun d =>
      decide (90 ≤ i+3*d) || !(witness.testBit i && witness.testBit (i+d) &&
        witness.testBit (i+2*d) && witness.testBit (i+3*d)))) = true := by decide +kernel
  intro i d pos within p q r t
  have atI := List.all_eq_true.mp tested i (List.mem_range.mpr (by omega))
  have atD := List.all_eq_true.mp atI d (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  simp [show ¬90≤i+3*d by omega,p,q,r,t] at atD

/-- The 40-site witness has populations 18 and 22 and the exact two exterior masks. -/
theorem attained : ∃ s : Nat → Bool, Free s 90 ∧ count s 0 90 = 40 ∧
    count s 0 45 = 18 ∧ count s 45 45 = 22 ∧ Known s 90 required ∧
    (∀ i < 90, absent.testBit i = true → s i = false) := by
  have checked : ∀ i : Fin 90,
      (required.testBit i.val = true → witness.testBit i.val = true) ∧
      (absent.testBit i.val = true → witness.testBit i.val = false) := by decide +kernel
  refine ⟨witness.testBit, witness_free, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro i bit
    have limit : required < 2^90 := by decide +kernel
    have hi : i < 90 := by
      by_cases h : i < 90
      · exact h
      · have below := Nat.lt_of_lt_of_le limit
          (Nat.pow_le_pow_right Nat.zero_lt_two (show 90 ≤ i by omega))
        exact False.elim (Bool.noConfusion ((Nat.testBit_lt_two_pow below).symm.trans bit))
    exact ⟨hi,(checked ⟨i,hi⟩).1 bit⟩
  · intro i hi bit
    exact (checked ⟨i,hi⟩).2 bit

theorem attained_swapped : ∃ s : Nat → Bool, Free s 90 ∧ count s 0 90 = 40 ∧
    Known s 90 otherRequired ∧ (∀ i < 90, otherAbsent.testBit i = true → s i = false) := by
  obtain ⟨s,free,total,_,_,known,off⟩ := attained
  have pos : reverseMask required = otherRequired := by decide +kernel
  have neg : reverseMask absent = otherAbsent := by decide +kernel
  refine ⟨ReflectedExterior.reverseBoard s, ReflectedExterior.reflected_free free,
    (ReflectedExterior.reflected_count s 0 90 (by decide)).trans total, ?_, ?_⟩
  · simpa only [pos] using ReflectedExterior.known_reverse known
  · simpa only [neg] using ReflectedExterior.missing_reverse off

end Erdos142Interval90.SharpExterior5359
