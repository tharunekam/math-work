import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Interval

namespace Erdos77WeightedFinset

open Finset

variable {V : Type*} [DecidableEq V]

/-- The sum of the weights of all supersets of a trace J. Each outside
coordinate can be included with weight one, or omitted with weight a. -/
theorem superset_weights (I J : Finset V) (sub : J ⊆ I) (a : ℕ) :
    (∑ T ∈ I.powerset.filter (J ⊆ ·), a^(I.card-T.card)) =
      (a+1)^(I.card-J.card) := by
  classical
  rw [← Finset.Icc_eq_filter_powerset, Finset.Icc_eq_image_powerset sub]
  have disj (U : Finset V) (hU : U ∈ (I \ J).powerset) : Disjoint J U := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hu)).2 hx
  have inj : Set.InjOn (J ∪ ·) ((I \ J).powerset : Set (Finset V)) := by
    intro U hU W hW eq
    ext x
    by_cases hx : x ∈ J
    · exact iff_of_false (fun h => Finset.disjoint_left.mp (disj U hU) hx h)
        (fun h => Finset.disjoint_left.mp (disj W hW) hx h)
    · have same : x ∈ J ∪ U ↔ x ∈ J ∪ W := by rw [eq]
      simpa only [Finset.mem_union, hx, false_or] using same
  rw [Finset.sum_image inj]
  have total := Finset.sum_pow_mul_eq_add_pow (1:ℕ) a (I \ J)
  simp only [one_pow, one_mul, Finset.card_sdiff_of_subset sub] at total
  rw [Nat.add_comm 1 a] at total
  refine Eq.trans (Finset.sum_congr rfl ?_) total
  intro U hU
  rw [Finset.card_union_of_disjoint (disj U hU)]
  congr 1
  omega

/-- If a family assigns to each member x a trace J(x) inside I, then the
entire weighted sum of face populations counts x with its superset weight. -/
theorem weighted_face_count {X : Type*} (S : Finset X) (I : Finset V) (J : X → Finset V)
    (sub : ∀ x ∈ S, J x ⊆ I) (a : ℕ) :
    (∑ T ∈ I.powerset, a^(I.card-T.card) * (S.filter (fun x => J x ⊆ T)).card) =
      ∑ x ∈ S, (a+1)^(I.card-(J x).card) := by
  classical
  calc
    _ = ∑ T ∈ I.powerset, ∑ x ∈ S, if J x ⊆ T then a^(I.card-T.card) else 0 := by
      apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.sum_boole (fun x => J x ⊆ T) S, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : J x ⊆ T <;> simp only [h, if_true, if_false, mul_one, mul_zero]
    _ = ∑ x ∈ S, ∑ T ∈ I.powerset.filter (J x ⊆ ·), a^(I.card-T.card) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_filter]
    _ = _ := Finset.sum_congr rfl fun x hx => superset_weights I (J x) (sub x hx) a

end Erdos77WeightedFinset

#print axioms Erdos77WeightedFinset.superset_weights
#print axioms Erdos77WeightedFinset.weighted_face_count
