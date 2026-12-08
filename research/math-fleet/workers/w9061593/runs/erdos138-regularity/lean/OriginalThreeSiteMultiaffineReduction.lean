import MultiaffineGenuineOriginalAnchorPolynomial

namespace E138Regularity.PhysicalProbeSampling
open Finset MvPolynomial

/-- The remaining algebraic input to an all-dimensional original frequency
model consists solely of real three-site tests on the chosen marked fibers.
All corners and basepoints in those tests are genuine original sites.
Once supplied, a single fixed multiaffine polynomial agrees throughout T. -/
theorem global_model_from_genuine_anchor_rows {I K : Type*} [DecidableEq I] [Field K] {J : ℕ}
    (c : Fin J → K) (g : (I → Fin J) → K) (S T : Finset (I → Fin J))
    (labels : List (I × Fin J × Fin J)) (reference : I → Fin J)
    (covered : ∀ i, i∈labels.map Prod.fst) (separate : (labels.map Prod.fst).Nodup)
    (distinct : ∀ a∈labels, c a.2.1≠c a.2.2)
    (certified : ∀ w∈T, OriginalAnchorCube S labels w)
    (law : ∀ a∈labels, ∀ u∈S, Function.update u a.1 a.2.1∈S → Function.update u a.1 a.2.2∈S →
      (c a.2.2-c a.2.1)*g u=
        (c a.2.2-c (u a.1))*g (Function.update u a.1 a.2.1)+
        (c (u a.1)-c a.2.1)*g (Function.update u a.1 a.2.2)) :
    ∃ P : MvPolynomial I K, (∀ i, P.degreeOf i≤1) ∧ ∀ w∈T, MvPolynomial.eval (fun i => c (w i)) P=g w := by
  let P := genuineAnchorPolynomial c g labels reference
  refine ⟨P,?_,?_⟩
  · intro i
    simpa only [if_pos (covered i)] using genuine_anchor_polynomial_degree c g labels reference i separate
  · intro w hw
    have same : P=genuineAnchorPolynomial c g labels w := by
      apply genuine_anchor_polynomial_base_independent
      intro i absent
      obtain ⟨a,mem,eq⟩ := List.mem_map.mp (covered i)
      exact (absent a mem eq).elim
    rw [same]
    exact genuine_anchor_polynomial_exact c g S labels w separate distinct law (certified w hw)

end E138Regularity.PhysicalProbeSampling
