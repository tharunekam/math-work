import ErasedProjection

namespace Erdos142Interval90.ErasedProjection

open FourTermInterval Erdos142Interval90.CrossingData

set_option maxRecDepth 524288
set_option maxHeartbeats 0

private abbrev Pair := Nat × Nat
private def key (b : Pair) := b.1 * 2^45 + b.2

private def trim (prior : Option Pair) : List Pair → List Pair
  | [] => []
  | x::xs => if some x = prior then trim prior xs else x :: trim (some x) xs

private theorem trim_mem {q : Pair} (xs : List Pair) (prior : Option Pair) (member : q ∈ xs) :
    some q = prior ∨ q ∈ trim prior xs := by
  induction xs generalizing prior with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons x xs ih =>
    rw [trim]
    split
    next eq =>
      rcases List.mem_cons.mp member with same | rest
      · exact Or.inl ((congrArg some same).trans eq)
      · exact ih prior rest
    next _ =>
      apply Or.inr
      rcases List.mem_cons.mp member with same | rest
      · exact List.mem_cons.mpr (Or.inl same)
      · rcases ih (some x) rest with same | there
        · exact List.mem_cons.mpr (Or.inl (Option.some.inj same))
        · exact List.mem_cons_of_mem x there

private theorem trim_subset (xs : List Pair) (prior : Option Pair) : trim prior xs ⊆ xs := by
  induction xs generalizing prior with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro q h
    rw [trim] at h
    split at h
    next _ => exact List.mem_cons_of_mem x (ih prior h)
    next _ =>
      rcases List.mem_cons.mp h with same | rest
      · exact List.mem_cons.mpr (Or.inl same)
      · exact List.mem_cons_of_mem x (ih (some x) rest)

private def sorted := projected.mergeSort (fun a b => decide (key a ≤ key b))

def distinctPairs : List (Nat × Nat) := trim none sorted

theorem projection_membership (q : Nat × Nat) : q ∈ distinctPairs ↔ q ∈ projected := by
  constructor
  · intro h
    exact List.mem_mergeSort.mp (trim_subset sorted none h)
  · intro h
    rcases trim_mem sorted none (List.mem_mergeSort.mpr h) with impossible | good
    · cases impossible
    · exact good

private def increasing (prior : Nat) : List Pair → Bool
  | [] => true
  | x::xs => decide (prior < key x) && increasing (key x) xs

private theorem increasing_info (xs : List Pair) (prior : Nat) (h : increasing prior xs = true) :
    (∀ y ∈ xs, prior < key y) ∧ xs.Nodup := by
  induction xs generalizing prior with
  | nil => exact ⟨fun _ mem => False.elim (List.not_mem_nil mem), List.nodup_nil⟩
  | cons x xs ih =>
    have check := Bool.and_eq_true_iff.mp h
    have head : prior < key x := of_decide_eq_true check.1
    obtain ⟨greater, unique⟩ := ih (key x) check.2
    constructor
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact head
      · exact Nat.lt_trans head (greater y tail)
    · exact List.nodup_cons.mpr ⟨fun mem => (Nat.lt_irrefl _ (greater x mem)), unique⟩

private theorem computed : distinctPairs.length = 177841 ∧ increasing 0 distinctPairs = true := by
  decide +kernel

theorem projected_count : distinctPairs.length = 177841 ∧ distinctPairs.Nodup :=
  ⟨computed.1, (increasing_info distinctPairs 0 computed.2).2⟩

theorem all_projected_ruled_out {b : Nat × Nat} (member : b ∈ distinctPairs) {s : Nat → Bool}
    (contains : ∀ i < 90, on b.1 b.2 i = true → s i = true) : ¬ Free s 90 :=
  after_erasure ((projection_membership b).mp member) contains

#print axioms projection_membership
#print axioms projected_count
#print axioms all_projected_ruled_out
end Erdos142Interval90.ErasedProjection
