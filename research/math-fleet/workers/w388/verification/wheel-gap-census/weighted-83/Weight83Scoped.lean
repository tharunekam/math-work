prelude
import WeightPacked
import Init.Data.List.Nat.Range

namespace Wheel83
open WheelWeightedCover

def oddPrimes : List Nat :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]
def Covered (a : Nat → Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 108 → ∃ p ∈ oddPrimes, i%p=a p%p

def allowedBound (xs : Points) (p cap : Nat) (blocked : List Nat) : Bool :=
  (List.range p).all (fun r => decide (r ∈ blocked ∨ classMass p r xs ≤ cap))

theorem applyAllowed (xs : Points) (p cap : Nat) (blocked : List Nat) (a : Nat → Nat)
    (positive : 0<p) (check : allowedBound xs p cap blocked)
    (avoids : a p%p ∉ blocked) : classMass p (a p%p) xs ≤ cap := by
  have ok := List.all_eq_true.mp check (a p%p) (List.mem_range.mpr (Nat.mod_lt _ positive))
  exact (of_decide_eq_true ok).resolve_left avoids

theorem applyCommon (xs : Points) (p cap : Nat) (a : Nat → Nat)
    (check : commonBound xs (p,cap)) : classMass p (a p%p) xs ≤ cap := by
  simp only [commonBound,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at check
  exact check.2 _ (List.mem_range.mpr (Nat.mod_lt _ check.1))

theorem scopedExcludes (xs : Points) (bounds : List (Nat × Nat)) (a : Nat → Nat)
    (domain : xs.all (fun z => decide (1 ≤ z.1 ∧ z.1 ≤ 108)))
    (same : bounds.map Prod.fst = oddPrimes)
    (strict : sumBounds bounds < mass xs)
    (sound : ∀ z ∈ bounds, classMass z.1 (a z.1 % z.1) xs ≤ z.2) : ¬Covered a := by
  intro full
  have cover : ∀ z ∈ xs, ∃ p ∈ bounds.map Prod.fst, z.1%p = a p%p := by
    intro z hz
    have inside := of_decide_eq_true (List.all_eq_true.mp domain z hz)
    rw [same]
    exact full z.1 inside.1 inside.2
  have low := covered_mass_le xs (bounds.map Prod.fst) a cover
  apply (Nat.not_le_of_lt strict)
  apply Nat.le_trans low
  clear low cover same strict
  induction bounds with
  | nil => exact Nat.zero_le _
  | cons z bs ih =>
    change classMass z.1 (a z.1 % z.1) xs + _ ≤ z.2 + _
    exact Nat.add_le_add (sound z (by simp)) (ih fun y hy => sound y (by simp [hy]))

end Wheel83
#print axioms Wheel83.scopedExcludes
