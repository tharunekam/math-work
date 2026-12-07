import RamseyWeightedWitness

namespace Erdos77SplitTrace

open Finset SimpleGraph

theorem witness_weighted_incidence_eq {V I : Type*} (O : Finset V) (F : Finset I)
    (U : I → Finset V) (w : I → ℕ) (sub : ∀ i∈F,U i ⊆ O) :
    (∑ v∈O,witnessCharge F U w v) = ∑ i∈F,(U i).card*w i := by
  classical
  unfold witnessCharge
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  have eq : O.filter (fun v => v∈U i) = U i := by
    ext x
    exact Finset.mem_filter.trans ⟨fun hx => hx.2,fun hx => ⟨sub i hi hx,hx⟩⟩
  rw [eq]
  simp

/-- Exact decomposition of the gap between the budget and the demand.
One term measures overlap beyond the required demand at each vertex.
The other measures unused capacity in every witness of positive weight. -/
theorem witness_cover_defect {V I : Type*} (O : Finset V) (F : Finset I)
    (U : I → Finset V) (w : I → ℕ) (cap d : ℕ) (sub : ∀ i∈F,U i ⊆ O)
    (bound : ∀ i∈F,(U i).card≤cap) (cover : ∀ v∈O,d≤witnessCharge F U w v) :
    cap*(∑ i∈F,w i) =
      O.card*d + (∑ v∈O,(witnessCharge F U w v-d)) +
      ∑ i∈F,(cap-(U i).card)*w i := by
  classical
  have cost : cap*(∑ i∈F,w i) =
      (∑ i∈F,(U i).card*w i)+(∑ i∈F,(cap-(U i).card)*w i) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Nat.add_mul,Nat.add_sub_of_le (bound i hi)]
  have excess : (∑ v∈O,witnessCharge F U w v) =
      O.card*d + ∑ v∈O,(witnessCharge F U w v-d) := by
    calc
      _ = ∑ v∈O,(d+(witnessCharge F U w v-d)) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact (Nat.add_sub_of_le (cover v hv)).symm
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [cost,← witness_weighted_incidence_eq O F U w sub,excess]

/-- At exact efficiency the cover is uniform and every positively
weighted witness attains its full vertex capacity. -/
theorem witness_cover_rigidity {V I : Type*} (O : Finset V) (F : Finset I)
    (U : I → Finset V) (w : I → ℕ) (cap d : ℕ) (sub : ∀ i∈F,U i ⊆ O)
    (bound : ∀ i∈F,(U i).card≤cap) (cover : ∀ v∈O,d≤witnessCharge F U w v)
    (tight : cap*(∑ i∈F,w i)=O.card*d) :
    (∀ v∈O,witnessCharge F U w v=d) ∧
    (∀ i∈F,0<w i → (U i).card=cap) := by
  classical
  have defect := witness_cover_defect O F U w cap d sub bound cover
  rw [tight] at defect
  constructor
  · intro v hv
    have le := Finset.single_le_sum (fun x (_ : x∈O) => Nat.zero_le (witnessCharge F U w x-d)) hv
    have lower := cover v hv
    omega
  · intro i hi positive
    have le := Finset.single_le_sum (fun x (_ : x∈F) => Nat.zero_le ((cap-(U x).card)*w x)) hi
    have zero : (cap-(U i).card)*w i=0 := by omega
    rcases Nat.mul_eq_zero.mp zero with h|h
    · have enough := bound i hi
      omega
    · omega

end Erdos77SplitTrace
#print axioms Erdos77SplitTrace.witness_weighted_incidence_eq
#print axioms Erdos77SplitTrace.witness_cover_defect
#print axioms Erdos77SplitTrace.witness_cover_rigidity
