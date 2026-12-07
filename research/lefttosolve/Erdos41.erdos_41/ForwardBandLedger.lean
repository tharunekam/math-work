module
prelude
public import FullForwardGapCount
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Erdos41.ForwardBandLedger
open FullForwardGapCount

private theorem block (T : Finset Nat) (w : Nat → Nat) (R M t : Nat) (positive : 0<t)
    (enough : t≤T.card) (high : ∀ a∈T,R≤M*t*w a) : R≤M*∑ a ∈ T,w a := by
  have bounds := Finset.sum_le_sum high
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at bounds
  have h := (Nat.mul_le_mul_right R enough).trans bounds
  rw [Nat.mul_comm M t,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h positive

/-- A common weighted budget on the union of disjoint bands yields an anchor
with a small normalized weight in one of those bands. -/
theorem of_budget (w : Nat → Nat) (R M k budget : Nat) (many : M*budget<k*R)
    (T : Nat → Finset Nat) (scale : Nat → Nat)
    (disj : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k, i ≠ j → Disjoint (T i) (T j))
    (positive : ∀ i<k,0<scale i) (enough : ∀ i<k,scale i≤(T i).card)
    (totalBudget : ∑ a ∈ (Finset.range k).biUnion T,w a ≤ budget) :
    ∃ i<k, ∃ a∈T i, M*scale i*w a<R := by
  classical
  by_contra! fail
  have one (i : Nat) (hi : i∈Finset.range k) : R≤M*∑ a ∈ T i, w a :=
    block _ _ R M _ (positive i (Finset.mem_range.mp hi)) (enough i (Finset.mem_range.mp hi))
      (fail i (Finset.mem_range.mp hi))
  have total := Finset.sum_le_sum one
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range,←Finset.mul_sum] at total
  rw [←Finset.sum_biUnion disj] at total
  exact (Nat.not_lt_of_ge (total.trans (Nat.mul_le_mul_left M totalBudget))) many

/-- More than twice M pairwise disjoint old-anchor bands cannot all have the indicated
lower derivative at every anchor, independently of their scales and the tested width. -/
theorem witness (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (R M k : Nat) (Rpos : 0<R) (many : 2*M<k)
    (T : Nat → Finset Nat) (scale : Nat → Nat)
    (disj : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k, i ≠ j → Disjoint (T i) (T j))
    (old : ∀ i<k, ∀ a∈T i,a∈A)
    (positive : ∀ i<k,0<scale i) (enough : ∀ i<k,scale i≤(T i).card) :
    ∃ i<k, ∃ a∈T i, M*scale i*(cumulative A (a+R)-cumulative A a)<R := by
  classical
  refine of_budget _ R M k (2*R) ?_ T scale disj positive enough ?_
  · have strict := Nat.mul_lt_mul_of_pos_right many Rpos
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using strict
  · apply FullForwardGapCount.sum A B
    intro a mem
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp mem
    exact old i (Finset.mem_range.mp hi) a hai


end Erdos41.ForwardBandLedger
#print axioms Erdos41.ForwardBandLedger.witness
#print axioms Erdos41.ForwardBandLedger.of_budget
