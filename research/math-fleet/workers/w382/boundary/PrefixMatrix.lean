import ImplicitMatrix
import TwoBlockCensus

namespace Erdos142Interval90.CrossingMatrix
open FourTermInterval FourTermInterval.Extrema FourTermInterval.AvailabilityCatalogue
open Erdos142Interval90.TruthColumns Erdos142Interval90.TwoBlockCensus

/-- Represented sites may be a subset of the actual right half. Removing
the other sites preserves the original left half and progression-freeness. -/
theorem upper_of_contained {s : Nat → Bool} (free : Free s 90)
    (score : Nat → Nat → Nat → Nat) (valid : ValidScore 45 score)
    (internal : Nat → List (ForwardCapped.Rule 45)) (e : Encoding) (rows : Nat → List (Cut e))
    (i : Nat) (live : e.universe.testBit i = true)
    (sub : ∀ j < 45, (e.column j).testBit i = true → s (45+j) = true) (target : Nat)
    (checked : possible score internal e rows 45 0 0 target e.universe = false) : count s 0 45 < target := by
  let t : Nat → Bool := fun j => if j < 45 then s j else decide (j < 90) && (e.column (j-45)).testBit i
  have included (j : Nat) (on : t j = true) : s j = true := by
    by_cases early : j < 45
    · simpa only [t,if_pos early] using on
    · have both : j < 90 ∧ (e.column (j-45)).testBit i = true := by
        simpa only [t,if_neg early,Bool.and_eq_true,decide_eq_true_eq] using on
      have selected := sub (j-45) (by omega) both.2
      simpa only [show 45+(j-45)=j by omega] using selected
  have legal : Free t 90 := by
    intro a d pos room p0 p1 p2 p3
    exact free a d pos room (included _ p0) (included _ p1) (included _ p2) (included _ p3)
  have represents : Represents e.universe e.column t := by
    refine ⟨i,live,?_⟩
    intro j hj
    simp [t,show ¬ 45+j < 45 by omega,show 45+j < 90 by omega]
  have result := upper_of_matrix legal score valid internal e rows represents target checked
  have same : count t 0 45 = count s 0 45 := by
    apply GroupedMask.count_agree
    intro j _ hj
    simp only [t,if_pos (show j < 45 by omega)]
  simpa only [same] using result

theorem prefix_membership {s : Nat → Bool} (free : Free s 90) {k : Nat} (counted : count s 45 23 = k)
    (ws : List Nat) (complete : validMasks 23 k = listed ws) : mask s 45 23 ∈ ws := by
  let t : Nat → Bool := fun i => s (45+i)
  have legal : Free t 23 := by
    intro a d pos room p0 p1 p2 p3
    exact free (45+a) d pos (by omega) p0
      (by simpa only [t,Nat.add_assoc] using p1)
      (by simpa only [t,Nat.add_assoc] using p2)
      (by simpa only [t,Nat.add_assoc] using p3)
  have size : count t 0 23 = k := by simpa only [t,count_translate,Nat.add_zero] using counted
  have hit := valid_member legal size
  rw [complete] at hit
  apply mem_of_listed ws
  simpa only [t,shift_mask,Nat.add_zero] using hit

theorem upper_of_prefix {s : Nat → Bool} (free : Free s 90)
    (score : Nat → Nat → Nat → Nat) (valid : ValidScore 45 score)
    (internal : Nat → List (ForwardCapped.Rule 45)) (e : Encoding) (rows : Nat → List (Cut e))
    (covered : e.Covers (mask s 45 23)) (target : Nat)
    (checked : possible score internal e rows 45 0 0 target e.universe = false) : count s 0 45 < target := by
  obtain ⟨index,_,live,cols⟩ := covered
  apply upper_of_contained free score valid internal e rows index live _ target checked
  intro j hj hit
  have selected := (cols j hj).symm.trans hit
  by_cases early : j < 23
  · rw [mask_testBit s 45 23 j early] at selected
    exact selected
  · have bound := mask_bounded s 45 23
    have high := Nat.ge_two_pow_of_testBit selected
    have pow := Nat.pow_le_pow_right Nat.zero_lt_two (show 23 ≤ j by omega)
    omega

end Erdos142Interval90.CrossingMatrix
