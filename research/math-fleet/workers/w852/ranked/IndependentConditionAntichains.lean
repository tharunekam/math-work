import JointIndependentTuples

namespace OrdinalRay

open Set SimpleGraph

/-- In any pairwise incompatible family of finite independent conditions of a fixed
cardinality, there are only finitely many conditions. -/
theorem finite_incompatible_conditions_of_card_eq {V J : Type} (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (p : J → Finset V) (indep : ∀ i, G.IsIndepSet (p i : Set V))
    (conflict : ∀ i j, i ≠ j → ∃ x ∈ p i, ∃ y ∈ p j, G.Adj x y)
    (n : ℕ) (size : ∀ i, (p i).card = n) : Finite J := by
  classical
  let enum (i : J) : (p i : Type) ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using size i)
  let q (i : J) (a : Fin n) : V := ((enum i).symm a).val
  apply finite_incompatible_independent_tuples G rayless q
  · intro i a b edge
    exact (isIndepSet_iff G).mp (indep i) ((enum i).symm a).property
      ((enum i).symm b).property edge.ne edge
  · intro i j ij
    obtain ⟨x,hx,y,hy,edge⟩ := conflict i j ij
    refine ⟨enum i ⟨x,hx⟩,enum j ⟨y,hy⟩,?_⟩
    simpa [q] using edge

/-- The partial order of finite independent sets ordered by extension is
sigma-finite-cc. Every antichain is countable, and its fixed-size layers are finite. -/
theorem countable_incompatible_independent_conditions {V J : Type} (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (p : J → Finset V) (indep : ∀ i, G.IsIndepSet (p i : Set V))
    (conflict : ∀ i j, i ≠ j → ∃ x ∈ p i, ∃ y ∈ p j, G.Adj x y) : Countable J := by
  classical
  let C (n : ℕ) := {i : J // (p i).card = n}
  have (n : ℕ) : Finite (C n) := finite_incompatible_conditions_of_card_eq G rayless
    (fun i : C n => p i.val) (fun i => indep i.val)
    (fun i j ne => conflict i.val j.val (fun eq => ne (Subtype.ext eq))) n (fun i => i.property)
  let code (i : J) : Σ n, C n := ⟨(p i).card,⟨i,rfl⟩⟩
  have injective : Function.Injective code := by
    intro i j eq
    exact congrArg (fun z : Σ n, C n => z.2.val) eq
  exact injective.countable

end OrdinalRay

#print axioms OrdinalRay.finite_incompatible_conditions_of_card_eq
#print axioms OrdinalRay.countable_incompatible_independent_conditions
