import ReservoirChoice

namespace OrdinalRay

universe u v

/-- Positive requirements on one ambient graph. At a leaf, enough selected
vertices means infinitely many in its region. At an internal node it means
enough selected vertices in infinitely many strictly lower children. -/
structure RankedRequests (V : Type u) (I : Type v) where
  positive : I → Set V → Prop
  mono : ∀ i {A B : Set V}, A ⊆ B → positive i A → positive i B
  union : ∀ i A B, positive i (A ∪ B) ↔ positive i A ∨ positive i B
  infinite : ∀ i A, positive i A → A.Infinite
  leaf : I → Prop
  region : I → Set V
  child : I → ℕ → I
  injective_child : ∀ i, ¬ leaf i → Function.Injective (child i)
  terminal : ∀ i, leaf i → ∀ A, positive i A ↔ (A ∩ region i).Infinite
  branch : ∀ i, ¬ leaf i → ∀ A, positive i A ↔ {n : ℕ | positive (child i n) A}.Infinite
  below : I → I → Prop
  wf : WellFounded below
  descends : ∀ i, ¬ leaf i → ∀ n, below (child i n) i

namespace RankedRequests

variable {V : Type u} {I : Type v}

def asReservoir (D : RankedRequests V I) (i : I) (S : Set V) (hi : D.positive i S) :
    Reservoir V :=
  { carrier := S
    small := fun X => ¬ D.positive i X
    down := fun sub small pos => small (D.mono i sub pos)
    join := fun {A B} a b pos => ((D.union i A B).mp pos).elim a b
    fin := fun X fin pos => D.infinite i X pos fin
    positive := fun small => small hi }

/-- Service one terminal node while protecting every currently active requirement. -/
theorem pick_leaf (D : RankedRequests V I) (G : SimpleGraph V) (hr : ¬ HasRay G)
    (A : Set V) (F : Finset I) (live : ∀ i ∈ F, D.positive i A)
    (i : I) (hi : i ∈ F) (leaf : D.leaf i) :
    ∃ x ∈ A ∩ D.region i, ∀ j ∈ F, D.positive j (residualAfter G x A) := by
  classical
  let family (j : {j : I // j ∈ F}) := D.asReservoir j.val A (live _ j.property)
  obtain ⟨x,hx,keeps⟩ := choose_preserving G hr family (A ∩ D.region i)
    ((D.terminal i leaf A).mp (live i hi))
  refine ⟨x,hx,?_⟩
  intro j hj
  by_contra bad
  exact keeps ⟨j,hj⟩ bad

/-- Every positive branching requirement can open a new positive child outside
a given finite list, even after the earlier graph choices have removed neighbors. -/
theorem open_child (D : RankedRequests V I) (A : Set V) (F : Finset I)
    (i : I) (hi : D.positive i A) (internal : ¬ D.leaf i) :
    ∃ n, D.child i n ∉ F ∧ D.positive (D.child i n) A := by
  classical
  have rich := (D.branch i internal A).mp hi
  obtain ⟨n,pos,fresh⟩ := rich.exists_notMem_finite
    (F.finite_toSet.preimage (D.injective_child i internal).injOn)
  exact ⟨n,fresh,pos⟩

/-- If the limiting selected set meets every activated leaf infinitely and
infinitely many activated children exist beneath each activated internal node,
the limiting set is positive at every activated node. -/
theorem realize (D : RankedRequests V I) (A : Set V) (active : Set I)
    (leaves : ∀ i ∈ active, D.leaf i → (A ∩ D.region i).Infinite)
    (branches : ∀ i ∈ active, ¬ D.leaf i → {n : ℕ | D.child i n ∈ active}.Infinite) :
    ∀ i ∈ active, D.positive i A := by
  intro i
  apply D.wf.induction i
  intro j ih hj
  by_cases atom : D.leaf j
  · exact (D.terminal j atom A).2 (leaves j hj atom)
  · apply (D.branch j atom A).2
    apply (branches j hj atom).mono
    intro n hn
    exact ih _ (D.descends j atom n) hn

end RankedRequests
end OrdinalRay

#print axioms OrdinalRay.RankedRequests.pick_leaf
#print axioms OrdinalRay.RankedRequests.open_child
#print axioms OrdinalRay.RankedRequests.realize
