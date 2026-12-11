import MultipleReservoirWitnesses

namespace OrdinalRay

open Set SimpleGraph

/-- Countably many vertex-disjoint infinite stars. A row index and an optional
natural number distinguish the center from the leaves. -/
def reservoirStarGraph : SimpleGraph (ℕ × Option ℕ) where
  Adj x y := x.1 = y.1 ∧ ((x.2 = none ∧ y.2 ≠ none) ∨ (x.2 ≠ none ∧ y.2 = none))
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩⟩
  loopless := ⟨fun _ e => e.2.elim (fun h => h.2 h.1) (fun h => h.1 h.2)⟩

theorem reservoirStarGraph_rayless : ¬ HasRay reservoirStarGraph := by
  rintro ⟨f,inj,edges⟩
  have e01 := edges 0
  have e12 := edges 1
  have e23 := edges 2
  have same {x y : ℕ × Option ℕ} (h : x.1 = y.1) (hx : x.2 = none) (hy : y.2 = none) :
      x = y := Prod.ext h (hx.trans hy.symm)
  rcases e12.2 with center|leaf
  · have last : (f 3).2 = none := e23.2.elim (fun h => (center.2 h.1).elim) And.right
    exact (by decide : (1 : ℕ) ≠ 3) (inj (same (e12.1.trans e23.1) center.1 last))
  · have first : (f 0).2 = none := e01.2.elim And.left (fun h => (leaf.1 h.2).elim)
    exact (by decide : (0 : ℕ) ≠ 2) (inj (same (e01.1.trans e12.1) first leaf.2))

/-- The first reservoir consists of all centers. Each remaining reservoir consists
of the leaves of one star. -/
def starReservoirs : ℕ → Set (ℕ × Option ℕ)
  | 0 => {x | x.2 = none}
  | n+1 => {x | x.1 = n ∧ x.2 ≠ none}

theorem starReservoirs_infinite (n : ℕ) : (starReservoirs n).Infinite := by
  cases n with
  | zero =>
    let f (k : ℕ) : ℕ × Option ℕ := (k,none)
    have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    intro finite
    apply Set.infinite_range_of_injective inj
    exact finite.subset (by rintro _ ⟨k,rfl⟩; rfl)
  | succ n =>
    let f (k : ℕ) : ℕ × Option ℕ := (n,some k)
    have inj : Function.Injective f := fun _ _ h => Option.some.inj (congrArg Prod.snd h)
    intro finite
    apply Set.infinite_range_of_injective inj
    exact finite.subset (by rintro _ ⟨k,rfl⟩; exact ⟨rfl,Option.some_ne_none _⟩)

theorem starReservoirs_no_independent_hitting_set :
    ¬ ∃ S : Set (ℕ × Option ℕ), reservoirStarGraph.IsIndepSet S ∧
      ∀ i, (S ∩ starReservoirs i).Nonempty := by
  rintro ⟨S,ind,all⟩
  obtain ⟨x,hx,center⟩ := all 0
  obtain ⟨y,hy,leaf⟩ := all (x.1+1)
  have edge : reservoirStarGraph.Adj x y := ⟨leaf.1.symm,Or.inl ⟨center,leaf.2⟩⟩
  exact (isIndepSet_iff _).mp ind hx hy edge.ne edge

/-- The cardinal threshold for a countable family of arbitrary reservoirs is sharp:
uncountable reservoirs can all be met infinitely often, while there is a countable
family of infinite reservoirs which no independent set meets even once. -/
theorem sharp_countable_reservoir_threshold :
    (∀ (V : Type) (G : SimpleGraph V), ¬ HasRay G → ∀ A : ℕ → Set V,
      (∀ i, ¬ (A i).Countable) → ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Infinite) ∧
    (∃ G : SimpleGraph (ℕ × Option ℕ), ¬ HasRay G ∧ ∃ A : ℕ → Set (ℕ × Option ℕ),
      (∀ i, (A i).Infinite) ∧ ¬ ∃ S : Set (ℕ × Option ℕ), G.IsIndepSet S ∧
        ∀ i, (S ∩ A i).Nonempty) :=
  ⟨fun _ G rayless A large => independently_hit_uncountable_sets_infinitely G rayless A large,
    reservoirStarGraph,reservoirStarGraph_rayless,starReservoirs,starReservoirs_infinite,
      starReservoirs_no_independent_hitting_set⟩

end OrdinalRay

#print axioms OrdinalRay.reservoirStarGraph_rayless
#print axioms OrdinalRay.starReservoirs_infinite
#print axioms OrdinalRay.starReservoirs_no_independent_hitting_set
#print axioms OrdinalRay.sharp_countable_reservoir_threshold
