import IndependentConditionAntichains

namespace OrdinalRay

open SimpleGraph Set

/-- Finite independent sets from the permitted vertices, ordered by inclusion.
An upper bound is a common stronger condition. -/
def IndependentCondition {V : Type} (G : SimpleGraph V) (W : Set V) :=
  {p : Finset V // (p : Set V) ⊆ W ∧ G.IsIndepSet (p : Set V)}

instance {V : Type} (G : SimpleGraph V) (W : Set V) : PartialOrder (IndependentCondition G W) :=
  inferInstanceAs (PartialOrder {p : Finset V // (p : Set V) ⊆ W ∧ G.IsIndepSet (p : Set V)})

instance {V : Type} (G : SimpleGraph V) (W : Set V) : Nonempty (IndependentCondition G W) :=
  ⟨⟨∅,by simp,by simp⟩⟩

/-- Two finite independent conditions have a common extension exactly when no edge
joins a vertex of the first to a vertex of the second. -/
theorem independent_conditions_compatible_iff {V : Type} (G : SimpleGraph V) (W : Set V)
    (p q : IndependentCondition G W) :
    (∃ r : IndependentCondition G W, p ≤ r ∧ q ≤ r) ↔
      ∀ x ∈ p.val, ∀ y ∈ q.val, ¬ G.Adj x y := by
  classical
  constructor
  · rintro ⟨r,pr,qr⟩ x hx y hy edge
    exact (isIndepSet_iff G).mp r.property.2 (pr hx) (qr hy) edge.ne edge
  · intro no
    have sub : ((p.val ∪ q.val : Finset V) : Set V) ⊆ W := by
      intro x hx
      exact (Finset.mem_union.mp hx).elim (p.property.1 ·) (q.property.1 ·)
    have good : G.IsIndepSet ((p.val ∪ q.val : Finset V) : Set V) := by
      apply (isIndepSet_iff G).mpr
      intro x hx y hy ne
      rcases Finset.mem_union.mp hx with px|qx <;> rcases Finset.mem_union.mp hy with py|qy
      · exact (isIndepSet_iff G).mp p.property.2 px py ne
      · exact no x px y qy
      · exact fun edge => no y py x qx edge.symm
      · exact (isIndepSet_iff G).mp q.property.2 qx qy ne
    exact ⟨⟨_,sub,good⟩,Finset.subset_union_left,Finset.subset_union_right⟩

/-- Countable chain condition in the common-extension formulation. -/
def CommonExtensionCCC (P : Type) [Preorder P] : Prop :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ r : P, p ≤ r ∧ q ≤ r) → A.Countable

theorem independent_condition_ccc {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (W : Set V) : CommonExtensionCCC (IndependentCondition G W) := by
  classical
  intro A anti
  apply Set.countable_coe_iff.mp
  apply countable_incompatible_independent_conditions G rayless (fun i : A => i.val.val)
    (fun i => i.val.property.2)
  intro i j ne
  by_contra! no
  apply anti i.val i.property j.val j.property (fun eq => ne (Subtype.ext eq))
  exact (independent_conditions_compatible_iff G W i.val j.val).mpr no

/-- Martin's axiom for dense families indexed by I, expressed with larger conditions
stronger. The directed subset generates the usual downward-closed generic filter. -/
def MartinAxiomFor (I : Type) : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P], CommonExtensionCCC P →
    ∀ D : I → Set P, (∀ i p, ∃ q ∈ D i, p ≤ q) →
    ∃ F : Set P, F.Nonempty ∧ (∀ p ∈ F, ∀ q ∈ F, ∃ r ∈ F, p ≤ r ∧ q ≤ r) ∧
      ∀ i, (F ∩ D i).Nonempty

/-- The countable dense-family case is a theorem of ordinary set theory. -/
theorem martinAxiomFor_nat : MartinAxiomFor ℕ := by
  classical
  intro P _ _ _ D dense
  choose ext inside grows using dense
  let chain : ℕ → P := Nat.rec (Classical.arbitrary P) (fun n p => ext n p)
  have step (n : ℕ) : chain n ≤ chain (n+1) := grows n (chain n)
  have mono : Monotone chain := monotone_nat_of_le_succ step
  refine ⟨Set.range chain,⟨_,0,rfl⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨_,⟨max i j,rfl⟩,mono (le_max_left _ _),mono (le_max_right _ _)⟩
  · intro i
    exact ⟨chain (i+1),⟨i+1,rfl⟩,inside i (chain i)⟩

end OrdinalRay

#print axioms OrdinalRay.independent_conditions_compatible_iff
#print axioms OrdinalRay.independent_condition_ccc
#print axioms OrdinalRay.martinAxiomFor_nat
