import SingularFreeReservoir

/-! Build disjoint free rows with all cross-row arrows running backwards. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- Select prescribed free rows at a singular or regular target cardinal.
Only the number of predecessors of an individual stage must be below the
target cofinality. Row sizes may vary without a common bound below the target. -/
theorem choose_rows_from_reservoirs {V I : Type} [LinearOrder I] [WellFoundedLT I]
    (κ : Cardinal.{0}) (infinite : ℵ₀ ≤ κ) (large : κ ≤ #V)
    (width : ∀ i : I, #({j : I // j < i}) < κ.ord.cof)
    (m : I → Cardinal.{0}) (short : ∀ i, m i < κ)
    (F : V → Set V)
    (deletion : ∀ i (f : (m i).ord.ToType ↪ V), #(⋃ x, insert (f x) (F (f x))) < κ)
    (reservoir : ∀ i (A : Set V), m i ≤ #A →
      ∃ f : (m i).ord.ToType ↪ V, (∀ x, f x ∈ A) ∧
        ∀ x y, x ≠ y → f y ∉ F (f x)) :
    ∃ put : (Σ i : I, (m i).ord.ToType) ↪ V,
      (∀ i (x y : (m i).ord.ToType), x ≠ y → put ⟨i,y⟩ ∉ F (put ⟨i,x⟩)) ∧
      ∀ i j, i < j → ∀ (x : (m i).ord.ToType) (y : (m j).ord.ToType),
        put ⟨j,y⟩ ∉ F (put ⟨i,x⟩) := by
  classical
  let R (i : I) := (m i).ord.ToType
  let blocked (i : I) (f : R i ↪ V) : Set V := ⋃ x, insert (f x) (F (f x))
  have cost (i : I) (f : R i ↪ V) : #(blocked i f) < κ :=
    deletion i f
  let Good (i : I) (prev : ∀ j : I, j < i → R j ↪ V) (f : R i ↪ V) :=
    (∀ x y, x ≠ y → f y ∉ F (f x)) ∧ ∀ j h x, f x ∉ blocked j (prev j h)
  have next (i : I) (prev : ∀ j : I, j < i → R j ↪ V) : ∃ f, Good i prev f := by
    let U : Set V := ⋃ j : {k : I // k < i}, blocked j.val (prev j.val j.property)
    have removed : #U < κ := union_below_cofinality κ infinite (width i)
      (fun j : {k : I // k < i} => blocked j.val (prev j.val j.property))
      (fun j => cost j.val (prev j.val j.property))
    have remain := large_after_deletion κ infinite Set.univ U (by simpa using large) removed
    obtain ⟨f, inside, apart⟩ := reservoir i (Set.univ \ U) ((short i).le.trans remain)
    refine ⟨f, apart, ?_⟩
    intro j h x hit
    exact (inside x).2 (Set.mem_iUnion.mpr ⟨⟨j,h⟩, hit⟩)
  let pick (i : I) (prev : ∀ j : I, j < i → R j ↪ V) := (next i prev).choose
  let rows : ∀ i, R i ↪ V := wellFounded_lt.fix pick
  have eqn (i : I) : rows i = pick i (fun j _ => rows j) := WellFounded.fix_eq _ _ _
  have spec (i : I) : Good i (fun j _ => rows j) (rows i) :=
    (congrArg (Good i (fun j _ => rows j)) (eqn i)).mpr (next i (fun j _ => rows j)).choose_spec
  have different (i j : I) (h : i < j) (x : R i) (y : R j) : rows i x ≠ rows j y := by
    intro eq
    apply (spec j).2 i h y
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_insert_iff.mpr (Or.inl eq.symm)⟩
  let put : (Σ i : I, R i) ↪ V :=
    { toFun := fun p => rows p.1 p.2
      inj' := by
        rintro ⟨i,x⟩ ⟨j,y⟩ eq
        rcases lt_trichotomy i j with lt | same | gt
        · exact (different i j lt x y eq).elim
        · subst j
          exact congrArg (Sigma.mk i) ((rows i).injective eq)
        · exact (different j i gt y x eq.symm).elim }
  refine ⟨put, fun i => (spec i).1, ?_⟩
  intro i j h x y edge
  apply (spec j).2 i h y
  exact Set.mem_iUnion.mpr ⟨x, Set.mem_insert_of_mem _ edge⟩

/-- The countable-valued specialization of reservoir row selection. -/
theorem choose_free_rows {V I : Type} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder I] [WellFoundedLT I]
    (κ : Cardinal.{0}) (unc : ℵ₀ < κ) (large : κ ≤ #V)
    (width : ∀ i : I, #({j : I // j < i}) < κ.ord.cof)
    (m : I → Cardinal.{0}) (short : ∀ i, m i < κ)
    (rowCof : ∀ i, ℵ₁ < (m i).ord.cof)
    (F : V → Set V) (small : ∀ x, (F x).Countable) :
    ∃ put : (Σ i : I, (m i).ord.ToType) ↪ V,
      (∀ i (x y : (m i).ord.ToType), x ≠ y → put ⟨i,y⟩ ∉ F (put ⟨i,x⟩)) ∧
      ∀ i j, i < j → ∀ (x : (m i).ord.ToType) (y : (m j).ord.ToType),
        put ⟨j,y⟩ ∉ F (put ⟨i,x⟩) :=
  choose_rows_from_reservoirs κ unc.le large width m short F
    (fun i f => countable_row_deletion_small κ unc (by simpa using short i) f F small)
    (fun i A h => free_row_in_reservoir (m i) (rowCof i) A h F small)

end OrdinalRay

#print axioms OrdinalRay.choose_rows_from_reservoirs
#print axioms OrdinalRay.choose_free_rows
