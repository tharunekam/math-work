import IndependentTupleSlices
import SingularCliqueSelection

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- In ZFC a single independent set of a rayless graph meets every member of
any finite family in at least κ vertices, for every infinite κ, including singular κ.
The input reservoirs may overlap arbitrarily. -/
theorem independently_hit_finite_reservoirs_in_full_cardinality {V I : Type} [Finite I]
    {κ : Cardinal} (inf : ℵ₀ ≤ κ) (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (A : I → Set V) (large : ∀ i, κ ≤ #(A i)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, κ ≤ #(S ∩ A i : Set V) := by
  classical
  obtain ⟨p,inside,distinct,within⟩ := independent_tuple_slices inf G rayless A large
  let K := κ.ord.ToType
  have size : #K = κ := by simp [K]
  obtain ⟨f,inj,apart⟩ := cardinal_independent_or_clique (tupleConflicts G p) κ inf size.ge
    (tupleConflicts_no_infinite_clique G rayless p within)
  let S : Set V := Set.range (fun z : K × I => p (f z.1) z.2)
  refine ⟨S,(isIndepSet_iff G).mpr ?_,?_⟩
  · rintro _ ⟨⟨k,i⟩,rfl⟩ _ ⟨⟨l,j⟩,rfl⟩ _ edge
    rcases lt_trichotomy k l with h|rfl|h
    · exact apart k l h ⟨inj.ne h.ne,i,j,edge⟩
    · exact within _ i j edge
    · exact apart l k h ⟨inj.ne h.ne,j,i,edge.symm⟩
  · intro i
    let g (k : K) : (S ∩ A i : Set V) := ⟨p (f k) i,⟨(k,i),rfl⟩,inside _ _⟩
    have gi : Function.Injective g := fun _ _ eq => inj (distinct i (congrArg Subtype.val eq))
    exact size ▸ Cardinal.mk_le_of_injective gi

end OrdinalRay

#print axioms OrdinalRay.independently_hit_finite_reservoirs_in_full_cardinality
