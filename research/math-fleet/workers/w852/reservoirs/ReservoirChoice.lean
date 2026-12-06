import RayReservoir
import Mathlib.Data.Set.Finite.Lattice

namespace OrdinalRay

universe u v

/-- A live set that is positive with respect to a hereditary ideal containing
the finite sets. Different live sets may use different ideals. -/
structure Reservoir (V : Type u) where
  carrier : Set V
  small : Set V → Prop
  down : ∀ {A B : Set V}, A ⊆ B → small B → small A
  join : ∀ {A B : Set V}, small A → small B → small (A ∪ B)
  fin : ∀ A : Set V, A.Finite → small A
  positive : ¬ small carrier

def residualAfter {V : Type u} (G : SimpleGraph V) (v : V) (T : Set V) : Set V :=
  {x | x ∈ T ∧ x ≠ v ∧ ¬ G.Adj v x}

theorem finite_bad_after_closed_neighborhood {V : Type u} (G : SimpleGraph V)
    (hr : ¬ HasRay G) (b : Reservoir V) :
    {v : V | b.small (residualAfter G v b.carrier)}.Finite := by
  apply (finite_exceptional_reservoir G hr b.small b.down b.join b.fin b.carrier b.positive).subset
  intro v hv
  change b.small (b.carrier \ G.neighborSet v)
  apply b.down (B := residualAfter G v b.carrier ∪ {v})
  · intro x hx
    by_cases eq : x = v
    · exact Or.inr (Set.mem_singleton_iff.mpr eq)
    · exact Or.inl ⟨hx.1,eq,hx.2⟩
  · exact b.join hv (b.fin _ (Set.finite_singleton v))

/-- A choice in any specified infinite set can preserve every member of a
finite family of positive reservoirs through deletion of its closed neighborhood. -/
theorem choose_preserving {V : Type u} {I : Type v} [Finite I] (G : SimpleGraph V)
    (hr : ¬ HasRay G) (protect : I → Reservoir V) (A : Set V) (hA : A.Infinite) :
    ∃ v ∈ A, ∀ i : I, ¬ (protect i).small (residualAfter G v (protect i).carrier) := by
  classical
  have bad := Set.finite_iUnion (fun i : I => finite_bad_after_closed_neighborhood G hr (protect i))
  obtain ⟨v,hv,safe⟩ := hA.exists_notMem_finite bad
  refine ⟨v,hv,fun i h => safe (Set.mem_iUnion.mpr ⟨i,h⟩)⟩

def finiteIdealReservoir {V : Type u} (A : Set V) (h : A.Infinite) : Reservoir V :=
  { carrier := A
    small := Set.Finite
    down := fun sub fin => fin.subset sub
    join := fun a b => a.union b
    fin := fun _ hfin => hfin
    positive := h }

def liveColumns {J : Type u} (S : Set (J × ℕ)) : Set J :=
  {j | {n : ℕ | (j,n) ∈ S}.Infinite}

theorem liveColumns_mono {J : Type u} {A B : Set (J × ℕ)} (h : A ⊆ B) :
    liveColumns A ⊆ liveColumns B := by
  intro j hj
  exact hj.mono (fun _ mem => h mem)

theorem liveColumns_union {J : Type u} (A B : Set (J × ℕ)) :
    liveColumns (A ∪ B) = liveColumns A ∪ liveColumns B := by
  ext j
  change ({n : ℕ | (j,n) ∈ A} ∪ {n : ℕ | (j,n) ∈ B}).Infinite ↔ _
  exact Set.infinite_union

theorem finite_liveColumns_of_finite {J : Type u} {A : Set (J × ℕ)} (h : A.Finite) :
    (liveColumns A).Finite := by
  apply (h.image Prod.fst).subset
  intro j hj
  obtain ⟨n,hn⟩ := hj.nonempty
  exact ⟨(j,n),hn,rfl⟩

/-- The Fubini square of the finite-set ideal. A positive set has infinitely
many infinite columns. This definition also applies to uncountably many labels. -/
def planeReservoir {J : Type u} (A : Set (J × ℕ)) (large : (liveColumns A).Infinite) :
    Reservoir (J × ℕ) :=
  { carrier := A
    small := fun T => (liveColumns T).Finite
    down := fun sub small => small.subset (liveColumns_mono sub)
    join := fun {T U} ht hu => by rw [liveColumns_union]; exact ht.union hu
    fin := fun _ hf => finite_liveColumns_of_finite hf
    positive := large }

end OrdinalRay

#print axioms OrdinalRay.finite_bad_after_closed_neighborhood
#print axioms OrdinalRay.choose_preserving
#print axioms OrdinalRay.liveColumns_mono
#print axioms OrdinalRay.liveColumns_union
#print axioms OrdinalRay.finite_liveColumns_of_finite
#print axioms OrdinalRay.planeReservoir
