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
  by_contra! fail
  let w (a : Nat) := cumulative A (a+R)-cumulative A a
  have one (i : Nat) (hi : i∈Finset.range k) : R≤M*∑ a ∈ T i, w a :=
    block _ _ R M _ (positive i (Finset.mem_range.mp hi)) (enough i (Finset.mem_range.mp hi))
      (fail i (Finset.mem_range.mp hi))
  have total := Finset.sum_le_sum one
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range,←Finset.mul_sum] at total
  let U := (Finset.range k).biUnion T
  have realBudget := FullForwardGapCount.sum A B U (by
    intro a mem
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp mem
    exact old i (Finset.mem_range.mp hi) a hai) R
  have path : ∑ a ∈ U,w a = ∑ i ∈ Finset.range k,∑ a ∈ T i,w a := Finset.sum_biUnion disj
  rw [← path] at total
  have endBound := total.trans (Nat.mul_le_mul_left M realBudget)
  have impossible := Nat.mul_lt_mul_of_pos_right many Rpos
  have same : M*(2*R)=2*M*R := by ac_rfl
  rw [same] at endBound
  exact (Nat.not_lt_of_ge endBound) impossible

end Erdos41.ForwardBandLedger
#print axioms Erdos41.ForwardBandLedger.witness
