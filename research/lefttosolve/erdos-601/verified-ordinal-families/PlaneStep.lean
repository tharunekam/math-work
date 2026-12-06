import ReservoirChoice

namespace OrdinalRay

universe u

def columnPart {J : Type u} (A : Set (J × ℕ)) (j : J) : Set (J × ℕ) :=
  {x | x ∈ A ∧ x.1 = j}

theorem infinite_columnPart_iff {J : Type u} (A : Set (J × ℕ)) (j : J) :
    (columnPart A j).Infinite ↔ j ∈ liveColumns A := by
  have eq : columnPart A j = (fun n : ℕ => (j,n)) '' {n : ℕ | (j,n) ∈ A} := by
    ext x
    constructor
    · rintro ⟨ha, hj⟩
      rcases x with ⟨i,n⟩
      change i = j at hj
      subst i
      exact ⟨n,ha,rfl⟩
    · rintro ⟨n,hn,rfl⟩
      exact ⟨hn,rfl⟩
  rw [eq]
  apply Set.infinite_image_iff
  exact (show Function.Injective (fun n : ℕ => (j,n)) from
    fun _ _ h => congrArg Prod.snd h).injOn

theorem prune_column {J : Type u} (G : SimpleGraph (J × ℕ)) (v : J × ℕ)
    (A : Set (J × ℕ)) (j : J) :
    residualAfter G v (columnPart A j) = columnPart (residualAfter G v A) j := by
  ext x
  change ((x ∈ A ∧ x.1 = j) ∧ x ≠ v ∧ ¬ G.Adj v x) ↔
    ((x ∈ A ∧ x ≠ v ∧ ¬ G.Adj v x) ∧ x.1 = j)
  tauto

/-- Choose a vertex in a scheduled column while keeping that column, the other
finite collection of nominated columns, and infinitely many columns globally
infinite after removing its closed neighborhood. No degree hypotheses occur. -/
theorem choose_in_live_column {J : Type u} (G : SimpleGraph (J × ℕ)) (hr : ¬ HasRay G)
    (A : Set (J × ℕ)) (many : (liveColumns A).Infinite) (F : Finset J)
    (live : ∀ j ∈ F, j ∈ liveColumns A) (j : J) (hj : j ∈ F) :
    ∃ v : J × ℕ, v ∈ A ∧ v.1 = j ∧
      (liveColumns (residualAfter G v A)).Infinite ∧
      ∀ i ∈ F, i ∈ liveColumns (residualAfter G v A) := by
  classical
  let family : Option {i : J // i ∈ F} → Reservoir (J × ℕ) :=
    fun idx => match idx with
      | none => planeReservoir A many
      | some i => finiteIdealReservoir (columnPart A i.val)
          ((infinite_columnPart_iff A i.val).2 (live i.val i.property))
  obtain ⟨v,hv,safe⟩ := choose_preserving G hr family (columnPart A j)
    ((infinite_columnPart_iff A j).2 (live j hj))
  refine ⟨v,hv.1,hv.2,safe none,?_⟩
  intro i hi
  apply (infinite_columnPart_iff _ i).1
  rw [← prune_column]
  exact safe (some ⟨i,hi⟩)

end OrdinalRay

#print axioms OrdinalRay.infinite_columnPart_iff
#print axioms OrdinalRay.prune_column
#print axioms OrdinalRay.choose_in_live_column
