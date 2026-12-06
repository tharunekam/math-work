import FiniteNeighbors

namespace OrdinalRay

universe u v

/-- Earlier finite sets cannot exhaust the available vertices at any stage. -/
def CanAvoidFiniteBlocks (I : Type u) [LT I] (V : Type v) : Prop :=
  ∀ i : I, ∀ blocks : {j : I // j < i} → Finset V, ∃ x : V, ∀ j, x ∉ blocks j

private structure Removed (V : Type v) where
  center : V
  block : Finset V

/-- Removing a finite closed residual neighbourhood at each stage selects
a family of distinct pairwise non-adjacent vertices. -/
theorem independent_family_of_avoidance {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {V : Type v} (G : SimpleGraph V) (hr : ¬ HasRay G)
    (available : CanAvoidFiniteBlocks I V) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i j, i < j → ¬ G.Adj (f i) (f j) := by
  classical
  let residual (i : I) (prev : ∀ j, j < i → Removed V) : Set V :=
    {x | ∀ j hj, x ∉ (prev j hj).block}
  have chooseBlock (i : I) (prev : ∀ j, j < i → Removed V) :
      ∃ d : Removed V, d.center ∈ residual i prev ∧ d.center ∈ d.block ∧
        ∀ x ∈ residual i prev, G.Adj d.center x → x ∈ d.block := by
    obtain ⟨x, hx⟩ := available i (fun j => (prev j.val j.property).block)
    have hne : (residual i prev).Nonempty := ⟨x, fun j hj => hx ⟨j, hj⟩⟩
    obtain ⟨v, hv, hfin⟩ := finite_neighbors_in_every_part G hr (residual i prev) hne
    refine ⟨⟨v, insert v hfin.toFinset⟩, hv, Finset.mem_insert_self _ _, ?_⟩
    intro y hy hadj
    exact Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ⟨hy, hadj⟩)
  let pick (i : I) (prev : ∀ j, j < i → Removed V) := (chooseBlock i prev).choose
  let stage : I → Removed V := wellFounded_lt.fix pick
  have eqn (i : I) : stage i = pick i (fun j _ => stage j) :=
    WellFounded.fix_eq _ _ _
  have spec (i : I) : (stage i).center ∈ residual i (fun j _ => stage j) ∧
      (stage i).center ∈ (stage i).block ∧ ∀ x ∈ residual i (fun j _ => stage j),
      G.Adj (stage i).center x → x ∈ (stage i).block := by
    let P (d : Removed V) := d.center ∈ residual i (fun j _ => stage j) ∧
      d.center ∈ d.block ∧ ∀ x ∈ residual i (fun j _ => stage j),
        G.Adj d.center x → x ∈ d.block
    change P (stage i)
    exact (congrArg P (eqn i)).mpr (chooseBlock i (fun j _ => stage j)).choose_spec
  have distinct (i j : I) (hij : i < j) : (stage i).center ≠ (stage j).center := by
    intro he
    apply (spec j).1 i hij
    rw [← he]
    exact (spec i).2.1
  refine ⟨fun i => (stage i).center, ?_, ?_⟩
  · intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct i j h he).elim
    · exact h
    · exact (distinct j i h he.symm).elim
  · intro i j hij hadj
    have hj : (stage j).center ∈ residual i (fun k _ => stage k) :=
      fun k hk => (spec j).1 k (hk.trans hij)
    exact (spec j).1 i hij ((spec i).2.2 _ hj hadj)

end OrdinalRay

#print axioms OrdinalRay.independent_family_of_avoidance
